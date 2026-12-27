import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s24929 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954873077803057192) (lf 155653) (lf 155653)) (node (lf 34638307581975) (lf 109958277021768) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 1103512765085892696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375425) (lf 7674737351848366751806) (lf 3375425) (lf 3375425))) (node (node (lf 1204243) (lf 1026915279752052780) (lf 1204243) (lf 1204243)) (node (lf 12953575613) (lf 137999045009434) (lf 12953575613) (lf 12953575613)) (node (lf 109412288167125515646877738) (lf 972885277557686280) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3482023)) (node (node (lf 121506572230805) (lf 126458065109076) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027399367) (lf 138001058529300) (lf 14027399367) (lf 14027399367)) (node (lf 7986798679) (lf 6494001592850987663380) (lf 7986798679) (lf 7986798679)) (lf 13422362648)) (node (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 1130534359494672422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 882806693040783396) (lf 3260681) (lf 3260681)) (lf 10469687324))) (node (node (node (lf 106663500726404) (lf 7114276904) (lf 106663500726404) (lf 106663500726404)) (node (lf 9076653868811560468630) (lf 1008922871206690900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 972858889278226440) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 10182728842672787832836) (lf 1144008871808679980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14161600707) (lf 134701314785288) (lf 14161600707) (lf 14161600707)) (node (lf 1648386740300070990) (lf 7010429357724455305228) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3375485)) (node (node (lf 6375858207) (lf 17046683738) (lf 6375858207) (lf 6375858207)) (node (lf 5436383245) (lf 137998776221718) (lf 5436383245) (lf 5436383245)) (node (lf 16712130745) (lf 7969876226739257507860) (lf 16712130745) (lf 16712130745)) (lf 102260353220632)) (node (node (lf 11068532857727317475340) (lf 954865381355978810) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972287513) (lf 1130512369932877872) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227927) (lf 828759099599880230) (lf 3227927) (lf 3227927)) (lf 900805693153017884))) (node (node (node (lf 188423) (lf 123156845821996) (lf 188423) (lf 188423)) (node (lf 9224227824150619963546) (lf 7114276950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 61029808365607) (lf 891802890870751240) (lf 61029808365607) (lf 61029808365607)) (lf 3359067)) (node (node (lf 12215050386) (lf 116560715481146) (lf 12215050386) (lf 12215050386)) (node (lf 1026937276495052932) (lf 134704670638088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007715) (lf 693631313395269644) (lf 1007715) (lf 1007715)) (lf 11543085067)) (node (node (lf 15235063971) (lf 7379535399074901999670) (lf 15235063971) (lf 15235063971)) (node (lf 6510223433) (lf 137999044821018) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 7969759134248457289750) (lf 2007277) (lf 2007277)) (lf 1117002666804314136)) (node (node (lf 1450151) (lf 1116994970223198266) (lf 1450151) (lf 1450151)) (node (lf 1117015867454554312) (lf 138002669437008) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162407) (lf 882798990419591210) (lf 3162407) (lf 3162407)) (lf 11543085096))) (node (node (node (lf 3020136461) (lf 8486340038001930223660) (lf 3020136461) (lf 3020136461)) (node (lf 11732417495893935570974) (lf 126450951569498) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16711999717) (lf 936845484885409800) (lf 16711999717) (lf 16711999717)) (lf 3457381)) (node (node (lf 85232590957989897477251082) (lf 12885770304) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 44535120453701) (lf 134702523580428) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 7969885229540465754124) (lf 1728691) (lf 1728691)) (lf 139646433181703)) (node (node (lf 56628540153895) (lf 9371846809433940754486) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311307530437) (lf 1130496976098770982) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204511772862) (lf 972859989193064470) (lf 140204511772862) (lf 140204511772862)) (lf 1117015860944044056)) (node (node (lf 1369129474381414416) (lf 1008911876090445888) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 6241869853) (lf 1130534361507938372) (lf 6241869853) (lf 6241869853)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801)) (lf 704552)))) (node (node (node (node (lf 286731) (lf 1117002666804314152) (lf 286731) (lf 286731)) (node (lf 11437512784544503578646) (lf 1117002666804461640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12986944728738600517712) (lf 738667307118723080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3547567) (lf 8781623061066245931070) (lf 3547567) (lf 3547567))) (node (node (lf 3422773267) (lf 1008900880974168108) (lf 3422773267) (lf 3422773267)) (node (lf 106115557171377) (lf 16845283402) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742765) (lf 114354578604040) (lf 7315742765) (lf 7315742765)) (lf 3506547)) (node (node (lf 12684861589) (lf 737366) (lf 12684861589) (lf 12684861589)) (node (lf 14564270277) (lf 137998642167828) (lf 14564270277) (lf 14564270277)) (node (lf 16712130791) (lf 7969759133148945661972) (lf 16712130791) (lf 16712130791)) (lf 15033171992)) (node (node (lf 10994736881380184383498) (lf 7379562422871689527354) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 66526426882133) (lf 1103489672254357546) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 972878685588357156) (lf 3195149) (lf 3195149)) (lf 126454307012636))) (node (node (node (lf 2483101701) (lf 1144039658134208552) (lf 2483101701) (lf 2483101701)) (node (lf 136352328261814) (lf 1008922871206723668) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426180) (lf 765694402843820040) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375445)) (node (node (lf 85771907383428) (lf 109963377180726) (lf 85771907383428) (lf 85771907383428)) (node (lf 6778593349) (lf 138000520839176) (lf 6778593349) (lf 6778593349)) (node (lf 1958125) (lf 7674512144379207122956) (lf 1958125) (lf 1958125)) (lf 3473789)) (node (node (lf 15033958556) (lf 136354475212896) (lf 15033958556) (lf 15033958556)) (node (lf 12249124504285802430476) (lf 134700241502230) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1040507) (lf 972858889681436692) (lf 1040507) (lf 1040507)) (lf 1144016568389681176)) (node (node (lf 130303739125901) (lf 1008908577555562554) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769369) (lf 1103500667773452336) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424537) (lf 891813892429758502) (lf 3424537) (lf 3424537)) (lf 9371846795140289593372))) (node (node (node (lf 22541666230281) (lf 136350985551916) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107373) (lf 1117015860944044118) (lf 12685107373) (lf 12685107373)) (node (lf 13208400242012121219142) (lf 1071946878649925640) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 48929945346069) (lf 125356808634426) (lf 48929945346069) (lf 48929945346069)) (node (lf 56630687899719) (lf 138004682096648) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 828753600296828940) (lf 2023669) (lf 2023669)) (lf 14227767307)) (node (node (lf 15235113123) (lf 837769593363054646) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 1130496975964553252) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 936849887629803542) (lf 1941693) (lf 1941693)) (lf 116555346771992)) (node (node (lf 1564843) (lf 900825484362317888) (lf 1564843) (lf 1564843)) (node (lf 52232909905995) (lf 134706147819630) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309863) (lf 1071957878195994672) (lf 3309863) (lf 3309863)) (lf 94563771711528))) (node (node (node (lf 11543879812) (lf 8486367059599694495788) (lf 11543879812) (lf 11543879812)) (node (lf 140200686117051) (lf 1144050653250650202) (lf 140200686117051) (lf 140200686117051)) (node (lf 2040037) (lf 108863999754248) (lf 2040037) (lf 2040037)) (lf 3408231)) (node (node (lf 10470252690) (lf 13422477384) (lf 10470252690) (lf 10470252690)) (node (lf 44535120453641) (lf 1103496267310956556) (lf 44535120453641) (lf 44535120453641)) (node (lf 958549) (lf 7010438369321756573716) (lf 958549) (lf 958549)) (lf 85767678558232)) (node (node (lf 10847144912192639614982) (lf 9150539923744552026166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311307415701) (lf 138001058676774) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139)) (lf 1144050653250650136)) (node (node (lf 1581233) (lf 9150593972437638709312) (lf 1581233) (lf 1581233)) (node (lf 761941) (lf 134703462727750) (lf 761941) (lf 761941)) (node (lf 3359031) (lf 936857586492899398) (lf 3359031) (lf 3359031)) (lf 15435874344)))) (node (node (node (node (lf 548899) (lf 1035944469373550632) (lf 548899) (lf 548899)) (node (lf 105015777091751) (lf 9150611991234194735176) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305041) (lf 76970780098568) (lf 15101305041) (lf 15101305041)) (node (lf 3260743) (lf 8781623064364780814404) (lf 3260743) (lf 3260743))) (node (node (lf 12013707411) (lf 1008900881645305900) (lf 12013707411) (lf 12013707411)) (node (lf 869299194305118384) (lf 137998104625160) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941733) (lf 1071975465952673800) (lf 1941733) (lf 1941733)) (lf 3408249)) (node (node (lf 103914386137229) (lf 868438) (lf 103914386137229) (lf 103914386137229)) (node (lf 99740291233317385788735498) (lf 1130494776001740822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 882806691967041556) (lf 16577781943) (lf 16577781943)) (lf 16643981336)) (node (node (lf 1417261) (lf 864793390150582330) (lf 1417261) (lf 1417261)) (node (lf 53332287348761) (lf 1130517867088445482) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 891802892481642532) (lf 3211535) (lf 3211535)) (lf 7379535384781250838556))) (node (node (node (lf 10000375941) (lf 1144050653250650152) (lf 10000375941) (lf 10000375941)) (node (lf 34638576050203) (lf 9150593983432754987092) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076771388835266596) (lf 882787994900283400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133)) (node (node (lf 954848892909928580) (lf 123157516910646) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571876035) (lf 134703328296968) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941713) (lf 6051207673089068548108) (lf 1941713) (lf 1941713)) (lf 3383707)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 1130494776270176282) (lf 7449747535) (lf 7449747535)) (node (lf 2089211) (lf 6493992586751244533782) (lf 2089211) (lf 2089211)) (lf 1008911876090232856)) (node (node (lf 130303739076749) (lf 1116994970223067194) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930389) (lf 1130534360165761072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244315) (lf 101166210596902) (lf 3244315) (lf 3244315)) (lf 1035913683048022044))) (node (node (node (lf 79791760533807327459983364) (lf 819749695953223724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12684992669) (lf 1144040757645852758) (lf 12684992669) (lf 12684992669)) (node (lf 15504007367) (lf 936839987327189000) (lf 15504007367) (lf 15504007367)) (lf 3375457)) (node (node (lf 10330573011789929414664) (lf 139650460008506) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217821735768226848774) (lf 1130484879725854732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651)) (lf 15435874315)) (node (node (lf 125905692565667) (lf 864791190053584950) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295916739) (lf 101166076616740) (lf 14295916739) (lf 14295916739)) (node (lf 69826975227967) (lf 7969849206241004863510) (lf 69826975227967) (lf 69826975227967)) (lf 125351037157400)) (node (node (lf 1958079) (lf 954868679890862144) (lf 1958079) (lf 1958079)) (node (lf 104576584825608357357961290) (lf 138001460576318) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457321) (lf 7969930285327948841008) (lf 3457321) (lf 3457321)) (lf 94565113888808))) (node (node (node (lf 647185) (lf 900814490588217388) (lf 647185) (lf 647185)) (node (lf 140200551866551) (lf 1144037459111002208) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030211084331) (lf 12348801032) (lf 61030211084331) (lf 61030211084331)) (lf 3391851)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 1103472078591655956) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 6493992585651732906004) (lf 2023543) (lf 2023543)) (lf 136347495235608)) (node (node (lf 126456052375714) (lf 1144014369366655030) (lf 126456052375714) (lf 126456052375714)) (node (lf 9003002017000365523092) (lf 1130512369261789222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163)) (lf 94568469331996)) (node (node (lf 12550856883) (lf 9371981922920320254016) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 7852507210) (lf 15101304989) (lf 15101304989)) (node (lf 3391803) (lf 114361557975114) (lf 3391803) (lf 3391803)) (lf 837769590141796392)))) (node (node (node (node (lf 1597573) (lf 125351037157416) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925158) (lf 1117002666804592712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 765693303332175880) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 8781623065464292442182) (lf 3457353) (lf 3457353))) (node (node (lf 14161207443) (lf 9371972904725949218860) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 134700509380616) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324327) (lf 6124985642184786214924) (lf 69826438324327) (lf 69826438324327)) (lf 3506553)) (node (node (lf 4228112411) (lf 15301640282) (lf 4228112411) (lf 4228112411)) (node (lf 5033730061) (lf 138001058545686) (lf 5033730061) (lf 5033730061)) (node (lf 206716307161204) (lf 101165002637332) (lf 206716307161204) (lf 206716307161204)) (lf 100061598367768)) (node (node (lf 24741897609229) (lf 8265042167208377647162) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 138001058758704) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 8781623046772594769956) (lf 3326223) (lf 3326223)) (lf 8486367050803601473564))) (node (node (node (lf 13221666949) (lf 109962706092076) (lf 13221666949) (lf 13221666949)) (node (lf 11585104749883086422042) (lf 1117009263874359380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15906676901) (lf 972862187813158920) (lf 15906676901) (lf 15906676901)) (lf 3424599)) (node (node (lf 84023517438318590189256710) (lf 136351656640566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1026937276696404162) (lf 16442277896) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1007735) (lf 7231799293808627335180) (lf 1007735) (lf 1007735)) (lf 3506559)) (node (node (lf 6644129827) (lf 139653412798566) (lf 6644129827) (lf 6644129827)) (node (lf 6375989319) (lf 1130507970409906202) (lf 6375989319) (lf 6375989319)) (node (lf 1711434936395595868) (lf 7231871356900223533078) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 954873077803057176)) (node (node (lf 8707709976289488486540) (lf 9150593969139103825978) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159866671304) (lf 134703463465030) (lf 123159866671304) (lf 123159866671304)) (node (lf 3375389) (lf 7969930279830390702118) (lf 3375389) (lf 3375389)) (lf 1008892085552283676))) (node (node (node (lf 221195) (lf 7822257251347178405932) (lf 221195) (lf 221195)) (node (lf 69823350956091) (lf 1117015860944044122) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781959) (lf 972870983906312200) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 50031738724379) (lf 12885639232) (lf 50031738724379) (lf 50031738724379)) (node (lf 126457260597442) (lf 1130494775330652172) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056403) (lf 101164465602572) (lf 2056403) (lf 2056403)) (lf 109957203165195)) (node (node (lf 1026915284114751620) (lf 900819987072614454) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400632900) (lf 1103496268921569316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902529086) (lf 7969885235038023893014) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 123151745499160)) (node (node (lf 26941055115281) (lf 1008911876090413120) (lf 26941055115281) (lf 26941055115281)) (node (lf 1810525) (lf 1130534361105285182) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 972881985465417790) (lf 3326251) (lf 3326251)) (lf 12482723880))) (node (node (node (lf 3288473613) (lf 954857685043019820) (lf 3288473613) (lf 3288473613)) (node (lf 1581121) (lf 1144040757645885542) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 972881979022753800) (lf 61030076604459) (lf 61030076604459)) (lf 3244399)) (node (node (lf 10537361557) (lf 14227783764) (lf 10537361557) (lf 10537361557)) (node (lf 12101460473106039095304) (lf 1130496974890811412) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121147447) (lf 738671707715567636) (lf 8121147447) (lf 8121147447)) (lf 1035922479140667416)) (node (node (lf 26940786647049) (lf 8412724203990356328502) (lf 26940786647049) (lf 26940786647049)) (node (lf 48934106488855) (lf 1103500667102363686) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707)) (lf 102265050841116)) (node (node (lf 837769598262853778) (lf 954873079279550536) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 69825498701911) (lf 134704133816400) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 114361558089808) (lf 3244351) (lf 3244351)) (lf 864793387331960872))))) (node (node (node (node (node (lf 286725) (lf 109957203165224) (lf 286725) (lf 286725)) (node (lf 65425170161703) (lf 1117002666804428872) (lf 65425170161703) (lf 65425170161703)) (node (lf 105785658223678075989245982) (lf 1130534362850115672) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408193) (lf 7969885257028256448574) (lf 3408193) (lf 3408193))) (node (node (lf 1543675923) (lf 1035922479141011500) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389105) (lf 137999716098084) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941613) (lf 936857579513495560) (lf 1941613) (lf 1941613)) (lf 3359091)) (node (node (lf 103914386186381) (lf 14227947604) (lf 103914386186381) (lf 103914386186381)) (node (lf 14564270279) (lf 1130507970007253012) (lf 14564270279) (lf 14564270279)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647)) (lf 14227767320)) (node (node (lf 58827831877675) (lf 1035927976967716918) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777753) (lf 1130500274902138922) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449)) (lf 10469720092))) (node (node (node (lf 1089541) (lf 136347495645224) (lf 1089541) (lf 1089541)) (node (lf 136902151184567) (lf 116555346788436) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 693636807732150280) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 83418980732527781374738436) (lf 9372062976718496792620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15235342531) (lf 137999849668616) (lf 15235342531) (lf 15235342531)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439)) (lf 3391869)) (node (node (lf 15101075613) (lf 125359358771296) (lf 15101075613) (lf 15101075613)) (node (lf 6241689613) (lf 1103496267982045206) (lf 6241689613) (lf 6241689613)) (node (lf 16711884985) (lf 7969885233938512265236) (lf 16711884985) (lf 16711884985)) (lf 102260621656088)) (node (node (lf 11068532859376786243596) (lf 8265096210403906191418) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426865689) (lf 138000521052208) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277079) (lf 7305703377987562766374) (lf 3277079) (lf 3277079)) (lf 900805693421453340))) (node (node (node (lf 319495) (lf 125355869110316) (lf 319495) (lf 319495)) (node (lf 9224218816401005428890) (lf 136347495645270) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 56631493189671) (lf 936838887815544840) (lf 56631493189671) (lf 56631493189671)) (lf 3391835)) (node (node (lf 1491095) (lf 12482953274) (lf 1491095) (lf 1491095)) (node (lf 1026937276696404100) (lf 138003205521416) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007699) (lf 828752500785184780) (lf 1007699) (lf 1007699)) (lf 94564040146955)) (node (node (lf 12013854883) (lf 837769592020877366) (lf 12013854883) (lf 12013854883)) (node (lf 12396644407632502259728) (lf 1130534358689366042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 7969786155846221561878) (lf 2007261) (lf 2007261)) (lf 116554004594712)) (node (node (lf 1564849) (lf 1144016568390074426) (lf 1564849) (lf 1564849)) (node (lf 52233044189259) (lf 134704671424600) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211559) (lf 891813893100847152) (lf 3211559) (lf 3211559)) (lf 837764092583575592))) (node (node (node (lf 80999653353768227677749252) (lf 837764095804915756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11732696719620923899934) (lf 1117019159478976602) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15504023753) (lf 972874282441244680) (lf 15504023753) (lf 15504023753)) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 136352327729216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 1130507969470382092) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056518695862450) (lf 76972122783756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10469212184)) (node (node (lf 10846928731713944436742) (lf 954863182601158710) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311307530389) (lf 1103478676869480486) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204511707326) (lf 828753601236353050) (lf 140204511707326) (lf 140204511707326)) (lf 1144037459110920216)) (node (node (lf 1369129474381381648) (lf 1026926274868363328) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6510321749) (lf 138001997447238) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 972885284000301124) (lf 3211569) (lf 3211569)) (lf 737320)))) (node (node (node (node (lf 548875) (lf 116554004594728) (lf 548875) (lf 548875)) (node (lf 11437512780695877238806) (lf 1144024264971337800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457348696) (lf 765688905285599240) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439))) (node (node (lf 5570256915) (lf 1026915279752085548) (lf 5570256915) (lf 5570256915)) (node (lf 12953559225) (lf 16845283422) (lf 12953559225) (lf 12953559225)) (node (lf 893029) (lf 972891874627551240) (lf 893029) (lf 893029)) (lf 3539315)) (node (node (lf 14832345237) (lf 15033172054) (lf 14832345237) (lf 14832345237)) (node (lf 14564335817) (lf 1130534358286712852) (lf 14564335817) (lf 14564335817)) (node (lf 16712130743) (lf 828759098391920660) (lf 16712130743) (lf 16712130743)) (lf 15301640216)) (node (node (lf 10994736881380117200906) (lf 864793388808405050) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106603545) (lf 1130511270018580522) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 1071957877390688292) (lf 3244301) (lf 3244301)) (lf 10469851164))) (node (node (node (lf 4630585349) (lf 1144040757645852712) (lf 4630585349) (lf 4630585349)) (node (lf 16644513974) (lf 116555346821204) (lf 16644513974) (lf 16644513974)) (node (lf 13134604257418382426148) (lf 792716001010696200) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391829)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 16443179016) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958097) (lf 7969660049559096819724) (lf 1958097) (lf 1958097)) (lf 3506557)) (node (node (lf 1835200) (lf 139653010145376) (lf 1835200) (lf 1835200)) (node (lf 5436465227) (lf 137998776385558) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 7969687076654419230742) (lf 1007723) (lf 1007723)) (lf 900825483422728216)) (node (node (lf 97318390243469) (lf 1026922976333479994) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426767385) (lf 1130522265537675312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 101166210433062) (lf 3490073) (lf 3490073)) (lf 85767947468828))) (node (node (node (lf 40134926016521) (lf 139649520484396) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107357) (lf 1144037459110920278) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012121219110) (lf 101166210138120) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 48929945346057) (lf 126456320278586) (lf 48929945346057) (lf 48929945346057)) (node (lf 56630687883331) (lf 666609718516678668) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056437) (lf 828755799320117260) (lf 2056437) (lf 2056437)) (lf 704523)) (node (node (lf 1351717) (lf 9371783759039157452854) (lf 1351717) (lf 1351717)) (node (lf 5839167571) (lf 1103478676735262756) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 972878684648833046) (lf 1810621) (lf 1810621)) (lf 1117009263874179096)) (node (node (lf 1958059) (lf 8265042170506912530496) (lf 1958059) (lf 1958059)) (node (lf 52232909905947) (lf 138004682702958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 7674728336952530599984) (lf 3326247) (lf 3326247)) (lf 94564040146984))) (node (node (node (lf 11544002701) (lf 864785693569187884) (lf 11544002701) (lf 11544002701)) (node (lf 12953575607) (lf 9371972933313251541088) (lf 12953575607) (lf 12953575607)) (node (lf 1876169) (lf 12348637192) (lf 1876169) (lf 1876169)) (lf 3424615)) (node (node (lf 12483526811) (lf 13422510152) (lf 12483526811) (lf 12483526811)) (node (lf 48933166964745) (lf 1130534357749841932) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 7969669061156398088212) (lf 2040053) (lf 2040053)) (lf 85767946993688)) (node (node (lf 15503515811) (lf 100061598629942) (lf 15503515811) (lf 15503515811)) (node (lf 9003002018649834406084) (lf 1130507971215212582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 936849887898239002) (lf 3219847) (lf 3219847)) (lf 10469310492)) (node (node (lf 12953460909) (lf 8486529200181396406336) (lf 12953460909) (lf 12953460909)) (node (lf 6241820701) (lf 138001997611078) (lf 6241820701) (lf 6241820701)) (node (lf 3408183) (lf 972886383511928902) (lf 3408183) (lf 3408183)) (lf 868392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009263874179112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091735) (lf 9371972920119112007752) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272273) (lf 936825693675814920) (lf 15101272273) (lf 15101272273)) (node (lf 3293511) (lf 7969930297422576746566) (lf 3293511) (lf 3293511))) (node (node (lf 14161191059) (lf 9150593961442522431532) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 137998641561608) (lf 1597507) (lf 1597507)) (node (lf 1941677) (lf 5534689831825006821388) (lf 1941677) (lf 1941677)) (lf 3424633)) (node (node (lf 121506572181645) (lf 16643981398) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432453) (lf 1130496975025029142) (lf 5436432453) (lf 5436432453)) (node (lf 1144050661371723958) (lf 891813891221798932) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 17046683672)) (node (node (lf 26941055131685) (lf 7822320309438543102010) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882121) (lf 1130522265135022122) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 8781541981979301953572) (lf 3244303) (lf 3244303)) (lf 7379562406379015110684))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (node (lf 11585104751532957909034) (lf 9371954912317672259668) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13134604257418382180388) (lf 891795194289242120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539285)) (node (node (lf 116558702747780) (lf 125356540198966) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377182403) (lf 138001863180296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941681) (lf 6124994649384040972300) (lf 1941681) (lf 1941681)) (lf 3408255)) (node (node (lf 2885984291) (lf 139653278580836) (lf 2885984291) (lf 2885984291)) (node (lf 5302214727) (lf 1130496975293464602) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 7969732112650693017622) (lf 2056379) (lf 2056379)) (lf 105560230330392)) (node (node (lf 6936768500368374268044) (lf 1144016568389943354) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136903762026697) (lf 138001461477438) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 7674728331454972461094) (lf 3277083) (lf 3277083)) (lf 85769021243420))) (node (node (node (lf 79791760605864921497911300) (lf 8412535047308448284716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 864795044787617948) (lf 136347495776342) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577847527) (lf 972868784883023880) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 1261056275853262856) (lf 109964048269376) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 98531217821735768159698950) (lf 1130488178260787212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 7969786150348663422988) (lf 2023635) (lf 2023635)) (lf 868363)) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916691) (lf 138001058660388) (lf 14295916691) (lf 14295916691)) (node (lf 69826975096895) (lf 882787995303313430) (lf 69826975096895) (lf 69826975096895)) (lf 7114244120)) (node (node (lf 1071961176731369638) (lf 8265096213702441074752) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 104576584825608357357961242) (lf 1130517868430622782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 972874282844225584) (lf 3195179) (lf 3195179)) (lf 1116987273641295912))) (node (node (node (lf 253963) (lf 9150485875051465343020) (lf 253963) (lf 253963)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 59930564976683) (lf 130854232637448) (lf 59930564976683) (lf 59930564976683)) (lf 3441003)) (node (node (lf 15944730714125) (lf 13422641224) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852041) (lf 1130493676355878932) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523817079) (lf 828752501322055700) (lf 8523817079) (lf 8523817079)) (lf 11543085080)) (node (node (lf 26940786663461) (lf 1026920777310224438) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002018649834291348) (lf 137999849963558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251)) (lf 774704903854850076)) (node (node (lf 12282388627) (lf 1144019866924957760) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 16845094986) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 118759604551754) (lf 3440955) (lf 3440955)) (lf 864791188308672552)))) (node (node (node (node (lf 1335443) (lf 7114244136) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651925142) (lf 1144024264971468872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 792714901499052040) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 972891875030270032) (lf 3490121) (lf 3490121))) (node (node (lf 14161240211) (lf 9150620983040286703660) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 137999044263944) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324303) (lf 6272559594774731063308) (lf 69826438324303) (lf 69826438324303)) (lf 3539321)) (node (node (lf 6375596059) (lf 15435874394) (lf 6375596059) (lf 6375596059)) (node (lf 6241738765) (lf 1103486372377247766) (lf 6241738765) (lf 6241738765)) (node (lf 1693419988264583256) (lf 7969849205141493235732) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1144014369366392856)) (node (node (lf 26941055082509) (lf 900822187169611834) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 1130507971886301232) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157)) (lf 864776897476165660))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (node (lf 105015911276715) (lf 1144030862041235540) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 765702099425329160) (lf 15369543845) (lf 15369543845)) (lf 3490135)) (node (node (lf 84023517546408279781031942) (lf 139650191573046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 954873085387358340) (lf 16844931080) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 675616914885754892) (lf 974947) (lf 974947)) (lf 3539327)) (node (node (lf 11208532131) (lf 16643981418) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 1130512368456482842) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 7674593214670058078230) (lf 2056429) (lf 2056429)) (lf 109956934729752)) (node (node (lf 8707709974640019669132) (lf 9371954898024021098554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007636) (lf 138001998348358) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440925) (lf 828759099868315690) (lf 3440925) (lf 3440925)) (lf 9150593952646429409308))) (node (node (node (lf 352267) (lf 837764094462738476) (lf 352267) (lf 352267)) (node (lf 69823350956087) (lf 1144037459110920282) (lf 69823350956087) (lf 69823350956087)) (node (lf 15503777959) (lf 101166881308680) (lf 15503777959) (lf 15503777959)) (lf 3375461)) (node (node (lf 50031738740763) (lf 123158187999296) (lf 50031738740763) (lf 50031738740763)) (node (lf 15436677319) (lf 1130496974353940492) (lf 15436677319) (lf 15436677319)) (node (lf 2056371) (lf 936849886958714892) (lf 2056371) (lf 2056371)) (lf 116554273030155)) (node (node (lf 125355399856260) (lf 8265042165009354391606) (lf 125355399856260) (lf 125355399856260)) (node (lf 102762974726248130400632852) (lf 1103500666968145956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902398014) (lf 936831191234461718) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 7114276888)) (node (node (lf 35737416572945) (lf 1026926274868330560) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321755) (lf 1103490773510832196) (lf 6510321755) (lf 6510321755)) (node (lf 3391789) (lf 1071961177267748926) (lf 3391789) (lf 3391789)) (lf 12885426216))) (node (node (node (lf 3288473609) (lf 954857686116761644) (lf 3288473609) (lf 3288473609)) (node (lf 175926223028272) (lf 9372063008604333998182) (lf 175926223028272) (lf 175926223028272)) (node (lf 58830516477995) (lf 891820483057057800) (lf 58830516477995) (lf 58830516477995)) (lf 3285391)) (node (node (lf 10537361549) (lf 14227816532) (lf 10537361549) (lf 10537361549)) (node (lf 114912455614661) (lf 1103478675661520916) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679)) (lf 12214255640)) (node (node (lf 1333088032240467976) (lf 8486511180285328752694) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 65427317907527) (lf 1130522264866586662) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761)) (lf 105563585773596)) (node (node (lf 1499191) (lf 9150539933640156676168) (lf 1499191) (lf 1499191)) (node (lf 53332690001951) (lf 138002668699728) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 118759604600920) (lf 3277119) (lf 3277119)) (lf 102260621656104))))) (node (node (node (node (node (lf 548869) (lf 1026930672914726952) (lf 548869) (lf 548869)) (node (lf 65425170161687) (lf 1144024264971305032) (lf 65425170161687) (lf 65425170161687)) (node (lf 1843297) (lf 138004682096734) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 7969930293024530235454) (lf 3440961) (lf 3440961))) (node (node (lf 1812111379) (lf 1116987273641639980) (lf 1812111379) (lf 1812111379)) (node (lf 12953575609) (lf 138000521404464) (lf 12953575609) (lf 12953575609)) (node (lf 7315742821) (lf 972886377069330440) (lf 7315742821) (lf 7315742821)) (lf 3391859)) (node (node (lf 121506572230797) (lf 136353669906516) (lf 121506572230797) (lf 121506572230797)) (node (lf 119311039013061) (lf 1130512368053829652) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986667575) (lf 7969741118750436147220) (lf 7986667575) (lf 7986667575)) (lf 704536)) (node (node (lf 10994520700901422022666) (lf 9371981917422762115126) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53332287348821) (lf 138001058709546) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 101166076215332) (lf 3326217) (lf 3326217)) (lf 123155772080156))) (node (node (node (lf 872488965) (lf 139646433181736) (lf 872488965) (lf 872488965)) (node (lf 12886417590) (lf 1117009263874195540) (lf 12886417590) (lf 12886417590)) (node (lf 15504007331) (lf 738672804676943880) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 117108525670547) (lf 102266795671606) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 138000118136840) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 7305577262904345001996) (lf 1958119) (lf 1958119)) (lf 3416479)) (node (node (lf 1573020) (lf 126458870415456) (lf 1573020) (lf 1573020)) (node (lf 12249124504285802479684) (lf 1103500666028621846) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1121531563521802424) (lf 936830091722833940) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035930175722176536)) (node (node (lf 97318390292645) (lf 9150539925943575281722) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769417) (lf 1103496269726875696) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 7969786164642314584102) (lf 3293463) (lf 3293463)) (lf 8265042150715703230492))) (node (node (node (lf 581639) (lf 126455380754476) (lf 581639) (lf 581639)) (node (lf 9224227823600260169882) (lf 139646433181782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 65428391780391) (lf 972867685371379720) (lf 65428391780391) (lf 65428391780391)) (lf 3440987)) (node (node (lf 12215050386) (lf 12482986042) (lf 12215050386) (lf 12215050386)) (node (lf 1630279) (lf 16442441736) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 7969732107153134878732) (lf 811091) (lf 811091)) (lf 12482723851)) (node (node (lf 15235080355) (lf 837769592289312822) (lf 15235080355) (lf 15235080355)) (node (lf 15101206729) (lf 1103473179177041956) (lf 15101206729) (lf 15101206729)) (node (lf 2007229) (lf 855785094336987158) (lf 2007229) (lf 2007229)) (lf 116554273030168)) (node (node (lf 1958065) (lf 9372062984415078187066) (lf 1958065) (lf 1958065)) (node (lf 52233044189211) (lf 138003206307928) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227943) (lf 101166881521712) (lf 3227943) (lf 3227943)) (lf 864785690750451752))) (node (node (node (lf 94568470126724) (lf 864785692495446060) (lf 94568470126724) (lf 94568470126724)) (node (lf 11732696719070832541726) (lf 1144040757645852762) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 2040039) (lf 104465953177608) (lf 2040039) (lf 2040039)) (lf 3539301)) (node (node (lf 102814874558611) (lf 139650862661696) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 1103489670241091596) (lf 40136939708425) (lf 40136939708425)) (node (lf 991349) (lf 6124994653782087483412) (lf 991349) (lf 991349)) (lf 900805692213133336)) (node (node (lf 10847144904496058220550) (lf 8265096208204882935862) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 765696604014723098) (lf 3162371) (lf 3162371)) (lf 136347495776280)) (node (node (lf 12953460909) (lf 105560230543424) (lf 12953460909) (lf 12953460909)) (node (lf 794717) (lf 1103496271203270726) (lf 794717) (lf 794717)) (node (lf 3244337) (lf 107764488323140) (lf 3244337) (lf 3244337)) (lf 15033172008)))) (node (node (node (node (lf 286739) (lf 116554273030184) (lf 286739) (lf 286739)) (node (lf 105015777091763) (lf 9150593976835685220424) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585320401323098192) (lf 792710503452475400) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591))) (node (node (lf 10134659219) (lf 1035922479141044268) (lf 10134659219) (lf 10134659219)) (node (lf 12953559217) (lf 138004682154094) (lf 12953559217) (lf 12953559217)) (node (lf 7315693613) (lf 114355518177288) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 12684861581) (lf 15301640278) (lf 12684861581) (lf 12684861581)) (node (lf 972891882211819716) (lf 1130488178931875862) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114783975) (lf 7969786154746709934100) (lf 17114783975) (lf 17114783975)) (lf 15435874328)) (node (node (lf 12550774955) (lf 864793389076840506) (lf 12550774955) (lf 12550774955)) (node (lf 53332287348809) (lf 1130512369530224682) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453)) (lf 136349911810076))) (node (node (node (lf 1409392645) (lf 136347495776296) (lf 1409392645) (lf 1409392645)) (node (lf 136352328261814) (lf 1117009263874228308) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134568224772871192612) (lf 101165136265224) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597)) (node (node (lf 116558702747794) (lf 12214517814) (lf 116558702747794) (lf 116558702747794)) (node (lf 6778691653) (lf 16845832200) (lf 6778691653) (lf 6778691653)) (node (lf 1958065) (lf 666609716973174796) (lf 1958065) (lf 1958065)) (lf 3539325)) (node (node (lf 15033958556) (lf 126459138850916) (lf 15033958556) (lf 15033958556)) (node (lf 5436465223) (lf 1130534358420930582) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 6125057705276382412822) (lf 1007707) (lf 1007707)) (lf 954868679756480536)) (node (node (lf 130304007577741) (lf 1035930175722438714) (lf 130304007577741) (lf 130304007577741)) (node (lf 103971162662587912732344344) (lf 134701986332720) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3522841) (lf 936849888703545382) (lf 3522841) (lf 3522841)) (lf 1008892084881113116))) (node (node (node (lf 40134926082057) (lf 7379517379178834346028) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953559213) (lf 125351439925334) (lf 12953559213) (lf 12953559213)) (node (lf 13208400238163494748198) (lf 882796790993436680) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3318163)) (node (node (lf 48929945329673) (lf 12483117114) (lf 48929945329673) (lf 48929945329673)) (node (lf 98530627489893313900199942) (lf 1103463281961631756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007267) (lf 765688907433328652) (lf 2007267) (lf 2007267)) (lf 737291)) (node (node (lf 55528357437477) (lf 7379562420672666271798) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 1130500274499485732) (lf 6107603027) (lf 6107603027)) (node (lf 1126034063100707004) (lf 101165136855062) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 6040502296)) (node (node (lf 1564839) (lf 9150485886046581620800) (lf 1564839) (lf 1564839)) (node (lf 52232909840411) (lf 1130511271360757822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 7969876242132420296752) (lf 3408169) (lf 3408169)) (lf 1008900880973791272))) (node (node (node (lf 94568470126724) (lf 7822320301741961707564) (lf 94568470126724) (lf 94568470126724)) (node (lf 140200686117047) (lf 9150621011627589025888) (lf 140200686117047) (lf 140200686117047)) (node (lf 2040009) (lf 114361557975048) (lf 2040009) (lf 2040009)) (lf 3457383)) (node (node (lf 102265051635858) (lf 123158724870216) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933703852101) (lf 1130485979774369812) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 6125057704176870785044) (lf 2007269) (lf 2007269)) (lf 1144000075715018776)) (node (node (lf 127005875298467) (lf 1026920777310191670) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002018649834406036) (lf 1130511269750145062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619)) (lf 1008892084880736284)) (node (node (lf 1466419) (lf 1026926275271098432) (lf 1466419) (lf 1466419)) (node (lf 761885) (lf 1130534361642156102) (lf 761885) (lf 761885)) (node (lf 3424567) (lf 108863999950918) (lf 3424567) (lf 3424567)) (lf 16643981352)))) (node (node (node (node (lf 1204357) (lf 1144030862041055272) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 9150620998433449492552) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709823844560) (lf 738671705165299720) (lf 123709823844560) (lf 123709823844560)) (node (lf 3342663) (lf 936857580453101638) (lf 3342663) (lf 3342663))) (node (node (lf 10403111059) (lf 1026915280154820652) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 134700240912392) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 5682263784414951669772) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 17046683734) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5436432397) (lf 1130500273559961622) (lf 5436432397) (lf 5436432397)) (node (lf 2039929) (lf 936849887495585812) (lf 2039929) (lf 2039929)) (lf 837769590141796376)) (node (node (lf 26941055131661) (lf 900822185827434554) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106505241) (lf 138000118562858) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 7969930278730879074340) (lf 3260687) (lf 3260687)) (lf 864776896133988380))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (node (lf 11585104751532957909018) (lf 9150611997831264501844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789637) (lf 972859988789870600) (lf 15369789637) (lf 15369789637)) (lf 3359063)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (node (lf 125908377215173) (lf 134703462531080) (lf 125908377215173) (lf 125908377215173)) (node (lf 1712305) (lf 6272568601973985820684) (lf 1712305) (lf 1712305)) (lf 3441023)) (node (node (lf 2886000675) (lf 15435907174) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1130500273828397082) (lf 6375989323) (lf 6375989323)) (node (lf 1007725) (lf 6494001593950499291158) (lf 1007725) (lf 1007725)) (lf 1116998268757737496)) (node (node (lf 8707709976289488486564) (lf 8486511182484352008250) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136904298930377) (lf 134703329247300) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293467) (lf 7969876236634862157862) (lf 3293467) (lf 3293467)) (lf 1144000075715526684))) (node (node (node (lf 79791760605869320014209030) (lf 9371765739143089799212) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1564735) (lf 1144050653250650198) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 792726996127137800) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 1261056275853246472) (lf 116561118134336) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13423403202) (lf 1103472078054785036) (lf 13423403202) (lf 13423403202)) (node (lf 2023603) (lf 882806691430170636) (lf 2023603) (lf 2023603)) (lf 16643981323)) (node (node (lf 94569074278532) (lf 864791191127326774) (lf 94569074278532) (lf 94569074278532)) (node (lf 116562394103954) (lf 1130507971080994852) (lf 116562394103954) (lf 116562394103954)) (node (lf 69826438225983) (lf 7674728322658879438870) (lf 69826438225983) (lf 69826438225983)) (lf 136347495612440)) (node (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357895706) (lf 1103500668712976446) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260715) (lf 882809992917844030) (lf 3260715) (lf 3260715)) (lf 1144008871808172072))) (node (node (node (lf 9961593097067841011718) (lf 9371846803936382615596) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 17114325175) (lf 1117018059967381604) (lf 17114325175) (lf 17114325175)) (node (lf 61030076801099) (lf 891817184522125320) (lf 61030076801099) (lf 61030076801099)) (lf 3457387)) (node (node (lf 1279072873654468620) (lf 136352864600136) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12101460473106039095364) (lf 1103473178103300116) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495)) (lf 900814488306286616)) (node (node (lf 22542605918217) (lf 1116992771199811638) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775721031) (lf 1103496269055787046) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795)) (lf 9150359765465805717532)) (node (node (lf 12550824099) (lf 954873077937373256) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 138004682096714) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 130854232637514) (lf 3506491) (lf 3506491)) (lf 100061329932328)))) (node (node (node (node (lf 1597587) (lf 136347495612456) (lf 1597587) (lf 1597587)) (node (lf 9076626847213796245654) (lf 9372062992111659581512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 101165002031112) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 1220629) (lf 9371981911925203976236) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 134701180551176) (lf 14161584323) (lf 14161584323)) (node (lf 1648378493627318350) (lf 6493920523659648335884) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3187075)) (node (node (lf 4228112407) (lf 868442) (lf 4228112407) (lf 4228112407)) (node (lf 7315480589) (lf 1130507970141470742) (lf 7315480589) (lf 7315480589)) (node (lf 206716307144792) (lf 882786895791685652) (lf 206716307144792) (lf 206716307144792)) (lf 864793387331960856)) (node (node (lf 59926672416805) (lf 9150485882748046737466) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332287332377) (lf 1103489672657010736) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7231889380094826070054) (lf 3162391) (lf 3162391)) (lf 9371810766343270563868))) (node (node (node (lf 882795696851353733) (lf 11543429164) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 9224227824150620029098) (lf 9372062998708729348180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074083391570215076) (lf 792723697592205320) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277145)) (node (node (lf 12215050386) (lf 105565599039546) (lf 12215050386) (lf 12215050386)) (node (lf 1026930679425286276) (lf 134704133701640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931)) (lf 10469212171)) (node (node (lf 11476967587) (lf 17046683754) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 137999044657178) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 7969741119849947774998) (lf 2056413) (lf 2056413)) (lf 109957203165208)) (node (node (lf 8707709976289488437388) (lf 9150620990736868098106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136354006204616) (lf 16845832266) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 7969786166841337839658) (lf 3522845) (lf 3522845)) (lf 9371954881531346681884))) (node (node (node (lf 614411) (lf 837764094731173932) (lf 614411) (lf 614411)) (node (lf 69823350956063) (lf 1035953265466703962) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076870067985174806694) (lf 882802288551657480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 125357211287616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15436669122) (lf 792710508083281932) (lf 15436669122) (lf 15436669122)) (node (lf 1859795) (lf 972878683977744396) (lf 1859795) (lf 1859795)) (lf 126450683002891)) (node (node (lf 125355869642884) (lf 8412616117599299239990) (lf 125355869642884) (lf 125355869642884)) (node (lf 102762974726246480931749908) (lf 137999715909668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204511772910) (lf 972859988790296598) (lf 140204511772910) (lf 140204511772910)) (lf 139646433181720)) (node (node (lf 11215908654132547092496) (lf 1116998268757917760) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6241869909) (lf 1103496271069052996) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325)) (lf 13422362664))) (node (node (node (lf 5435957257) (lf 9371900847131911159852) (lf 5435957257) (lf 5435957257)) (node (lf 21475369022) (lf 1144050653250650218) (lf 21475369022) (lf 21475369022)) (node (lf 109412288176133265261609034) (lf 107757106135048) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3309935)) (node (node (lf 14832345243) (lf 123159530176596) (lf 14832345243) (lf 14832345243)) (node (lf 119310502125765) (lf 1130500273425743892) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523800663) (lf 7969732111551181389844) (lf 8523800663) (lf 8523800663)) (lf 12482723864)) (node (node (lf 1333091880732508168) (lf 9150593966940080570422) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 52232641372183) (lf 134701315244070) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529)) (lf 109961632350236)) (node (node (lf 34638307680295) (lf 9371900862525073948744) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825364451415) (lf 1130534362313244752) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 1071975470918910040) (lf 3309887) (lf 3309887)) (lf 1035930175722176552))))) (node (node (node (node (node (lf 155659) (lf 109958276907048) (lf 155659) (lf 155659)) (node (lf 11437512784544503578662) (lf 109958277054536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 666609712007053320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 972881979425620030) (lf 3522881) (lf 3522881))) (node (node (lf 1812127763) (lf 1144008871808516140) (lf 1812127763) (lf 1812127763)) (node (lf 12953575601) (lf 138001863581764) (lf 12953575601) (lf 12953575601)) (node (lf 893035) (lf 108857959956488) (lf 893035) (lf 893035)) (lf 3424627)) (node (node (lf 10537312397) (lf 139652204838996) (lf 10537312397) (lf 10537312397)) (node (lf 14027399365) (lf 137998642003988) (lf 14027399365) (lf 14027399365)) (node (lf 17114800375) (lf 6494019607249497178132) (lf 17114800375) (lf 17114800375)) (lf 737304)) (node (node (lf 10994736873683535806474) (lf 1144014369366818870) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48934106603593) (lf 1130507971483648042) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 936849888569327652) (lf 3178765) (lf 3178765)) (lf 125354795368476))) (node (node (node (lf 1409359877) (lf 1117015860944044072) (lf 1409359877) (lf 1409359877)) (node (lf 136352328261814) (lf 1144030862041071700) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 747680004065902600) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (node (lf 5704851525) (lf 134701985955848) (lf 5704851525) (lf 5704851525)) (node (lf 2089199) (lf 666609715630997516) (lf 2089199) (lf 2089199)) (lf 3441021)) (node (node (lf 1835164) (lf 15033253984) (lf 1835164) (lf 1835164)) (node (lf 12249124504285399777292) (lf 1130522263792844822) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2056315) (lf 7969930269934786052116) (lf 2056315) (lf 2056315)) (lf 102261695397912)) (node (node (lf 95119232770189) (lf 1144016568389910586) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287234073) (lf 1130517867491098672) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231)) (lf 9150485866255372320796))) (node (node (node (lf 22541666164741) (lf 11543593004) (lf 22541666164741) (lf 22541666164741)) (node (lf 12953559227) (lf 1026943867054456918) (lf 12953559227) (lf 12953559227)) (node (lf 61029808136231) (lf 90166262005768) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (node (lf 56629748359235) (lf 16845094920) (lf 56629748359235) (lf 56629748359235)) (node (lf 111830139851395718072385586) (lf 8781388846397831544844) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12885426187)) (node (node (lf 12013887651) (lf 8486340043499488362550) (lf 12013887651) (lf 12013887651)) (node (lf 15034097864) (lf 1130494776941264932) (lf 15034097864) (lf 15034097864)) (node (lf 1941725) (lf 101165136691222) (lf 1941725) (lf 1941725)) (lf 1008922871206674456)) (node (node (lf 1400999) (lf 7822320312737077985344) (lf 1400999) (lf 1400999)) (node (lf 51133398212635) (lf 16443179102) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711)) (lf 900814488306286632))) (node (node (node (lf 10470137988) (lf 8265006130714777223212) (lf 10470137988) (lf 10470137988)) (node (lf 106115691405495) (lf 136347495776346) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892553) (lf 107764488110088) (lf 1892553) (lf 1892553)) (lf 3359079)) (node (node (lf 102265051635858) (lf 116561655005256) (lf 102265051635858) (lf 102265051635858)) (node (lf 48933703852103) (lf 137998105133068) (lf 48933703852103) (lf 48933703852103)) (node (lf 958565) (lf 828744804740546580) (lf 958565) (lf 958565)) (lf 954848888546885656)) (node (node (lf 10847144912192706764806) (lf 8486457137089800208438) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 121510599237829) (lf 134702523793446) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 882806692369694746) (lf 3187075) (lf 3187075)) (lf 139646433312792)) (node (node (lf 1450157) (lf 1144019866924826688) (lf 1450157) (lf 1450157)) (node (lf 6510321693) (lf 1103500669249847366) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 108863999787078) (lf 3309873) (lf 3309873)) (lf 15301640232)))) (node (node (node (node (lf 548883) (lf 1026937269984591912) (lf 548883) (lf 548883)) (node (lf 101717107957927) (lf 9371954905720602493000) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305049) (lf 882782497342062600) (lf 15101305049) (lf 15101305049)) (node (lf 3227975) (lf 7969930296323065118788) (lf 3227975) (lf 3227975))) (node (node (lf 10403094675) (lf 94565114265644) (lf 10403094675) (lf 10403094675)) (node (lf 12953526449) (lf 134699569741832) (lf 12953526449) (lf 12953526449)) (node (lf 892973) (lf 118753564753928) (lf 892973) (lf 892973)) (lf 3375481)) (node (node (lf 14832345229) (lf 15435874390) (lf 14832345229) (lf 14832345229)) (node (lf 7181393995) (lf 1130493676490096662) (lf 7181393995) (lf 7181393995)) (node (lf 17114783927) (lf 855785094202769428) (lf 17114783927) (lf 17114783927)) (lf 868376)) (node (node (lf 102266125508770) (lf 8486367067296275890234) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526963769431) (lf 138000118399018) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 7969885242734605287460) (lf 3162383) (lf 3162383)) (lf 139648446742556))) (node (node (node (lf 2483200005) (lf 139646433312808) (lf 2483200005) (lf 2483200005)) (node (lf 16644571321) (lf 1144030862041104468) (lf 16644571321) (lf 16644571321)) (node (lf 13134604253569890156580) (lf 855766396733407240) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473749)) (node (node (lf 116558232961156) (lf 12214550582) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111478853827) (lf 138001460477960) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040730801) (lf 8781316788803793485836) (lf 16040730801) (lf 16040730801)) (lf 3359103)) (node (node (lf 1335331) (lf 15301689444) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 1130493676758532122) (lf 6376005711) (lf 6376005711)) (node (lf 1007675) (lf 6272631657866327261206) (lf 1007675) (lf 1007675)) (lf 105558888153112)) (node (node (lf 103915460010125) (lf 102261695660090) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709622493385) (lf 138000521216048) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195163) (lf 972878685722574886) (lf 3195163) (lf 3195163)) (lf 1144000075715493916))) (node (node (node (lf 79790579942186610048679940) (lf 7822239236948668891180) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12953559197) (lf 1144039658134208598) (lf 12953559197) (lf 12953559197)) (node (lf 16040911075) (lf 891803990382395400) (lf 16040911075) (lf 16040911075)) (lf 3342687)) (node (node (lf 1261056275853262868) (lf 136351925076026) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 98531217785703672605851654) (lf 666609718919331852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 7969759128750899150860) (lf 2056439) (lf 2056439)) (lf 15301640203)) (node (node (lf 10773096719422698307588) (lf 864791189785149494) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107619411) (lf 134702523777060) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 1071957876451164182) (lf 2089087) (lf 2089087)) (lf 123151745466392)) (node (node (lf 1958055) (lf 9371846814931498893376) (lf 1958055) (lf 1958055)) (node (lf 50033349713947) (lf 1130512370872401982) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424553) (lf 7969885249331675054128) (lf 3424553) (lf 3424553)) (lf 1035922479140667432))) (node (node (node (lf 253969) (lf 900814489246040108) (lf 253969) (lf 253969)) (node (lf 17114341567) (lf 1117015860944126048) (lf 17114341567) (lf 17114341567)) (node (lf 136354878750920) (lf 118759604551688) (lf 136354878750920) (lf 136354878750920)) (lf 3359083)) (node (node (lf 12483518610) (lf 125357748158536) (lf 12483518610) (lf 12483518610)) (node (lf 44535120437257) (lf 1130488178797658132) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 6272631656766815633428) (lf 2007253) (lf 2007253)) (lf 327704)) (node (node (lf 15503646887) (lf 1116992771199778870) (lf 15503646887) (lf 15503646887)) (node (lf 9002984002601856041108) (lf 1103490771497566246) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443)) (lf 1144000075715117084)) (node (node (lf 3959873587) (lf 9371972915721065496640) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 138002668585034) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 1071965575314260038) (lf 3522871) (lf 3522871)) (lf 17046683688)))) (node (node (node (node (lf 1335429) (lf 6040502312) (lf 1335429) (lf 1335429)) (node (lf 7010591510958326464662) (lf 9371981927318366765128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 747678904554258440) (lf 6913040483) (lf 6913040483)) (node (lf 3408201) (lf 972886377472131142) (lf 3408201) (lf 3408201))) (node (node (lf 12013723795) (lf 9150611975841031946284) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 137998775795720) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (lf 3473785)) (node (node (lf 2080595991) (lf 15033172058) (lf 2080595991) (lf 2080595991)) (node (lf 6241738821) (lf 134702523662358) (lf 6241738821) (lf 6241738821)) (node (lf 1693419988264583256) (lf 972878684514615316) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 864791188308672536)) (node (node (lf 59926672416811) (lf 900822186095870010) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426882073) (lf 1130534359763107882) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 972867685774458916) (lf 3293455) (lf 3293455)) (lf 8265006121918684200988))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957843482) (lf 9150621005030519259220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906676933) (lf 101165404733448) (lf 15906676933) (lf 15906676933)) (lf 3408215)) (node (node (lf 84022336846697872777953286) (lf 12214681654) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182341) (lf 138001997414408) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857723101360) (lf 6493929530858903093260) (lf 130857723101360) (lf 130857723101360)) (lf 3473791)) (node (node (lf 3422904355) (lf 136354877866086) (lf 3422904355) (lf 3422904355)) (node (lf 7449731147) (lf 138001058578458) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 828753600967917590) (lf 893021) (lf 893021)) (lf 1144019866924613656)) (node (node (lf 8707655931444491223180) (lf 1008908578226700346) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1117015867454554312) (lf 138001864130628) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326235) (lf 7969885243834116915238) (lf 3326235) (lf 3326235)) (lf 8486511165991677591580))) (node (node (node (lf 106507) (lf 7379535393577343860780) (lf 106507) (lf 106507)) (node (lf 35738356244535) (lf 1026943867054456922) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 101166478606344) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 1269787) (lf 12885606464) (lf 1269787) (lf 1269787)) (node (lf 126457260597442) (lf 1130493675819008012) (lf 126457260597442) (lf 126457260597442)) (node (lf 2056419) (lf 891813890684928012) (lf 2056419) (lf 2056419)) (lf 17046683659)) (node (node (lf 125355869642914) (lf 7822320307239519846454) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 1103489671851704356) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 7969876227838769135638) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 139646433148952)) (node (node (lf 35737416605737) (lf 105559156768832) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 138001460740158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309867) (lf 891817192172601406) (lf 3309867) (lf 3309867)) (lf 12214255656))) (node (node (node (lf 1140957193) (lf 954857684774584364) (lf 1140957193) (lf 1140957193)) (node (lf 1144019871287689398) (lf 1144039658134257764) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 61030076801067) (lf 936853181466918920) (lf 61030076801067) (lf 61030076801067)) (lf 3162479)) (node (node (lf 1279072873654419468) (lf 139651399532616) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12101460469257547055112) (lf 1130494775867523092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479)) (lf 94563771711512)) (node (node (lf 26940786663433) (lf 1144014369366687798) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232775720983) (lf 1130517866820010022) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 828755800930730020) (lf 3547567) (lf 3547567)) (lf 100066027552796)) (node (node (lf 12550824083) (lf 8265096218100487585864) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 1103500669920936016) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211583) (lf 972891881070067792) (lf 3211583) (lf 3211583)) (lf 1035927976698888232)))) (node (node (node (node (lf 1597603) (lf 139646433148968) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651826838) (lf 116554273046612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 855765297221763080) (lf 15369789635) (lf 15369789635)) (lf 3375437)) (node (node (lf 46731190542357) (lf 1116987273641803820) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 137999715434504) (lf 15235326147) (lf 15235326147)) (node (lf 1648386740300103758) (lf 828743704692031500) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3219847)) (node (node (lf 6375596055) (lf 16643981402) (lf 6375596055) (lf 6375596055)) (node (lf 7315529797) (lf 1130512368188047382) (lf 7315529797) (lf 7315529797)) (node (lf 16712130777) (lf 7674728321559367811092) (lf 16712130777) (lf 16712130777)) (lf 954865381221548056)) (node (node (lf 11068532859376786292772) (lf 9371846811632964010042) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426865737) (lf 1103490772168654896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 7969759143044550311974) (lf 3211543) (lf 3211543)) (lf 7822320292945868685340))) (node (node (node (lf 73735) (lf 11543461932) (lf 73735) (lf 73735)) (node (lf 9224227824150620029082) (lf 125351037190230) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 101166075904008) (lf 1892455) (lf 1892455)) (lf 3342681)) (node (node (lf 1237138) (lf 109963645616186) (lf 1237138) (lf 1237138)) (node (lf 8412670170696942895236) (lf 138002668584968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 7969669056758351577100) (lf 974899) (lf 974899)) (lf 327691)) (node (node (lf 12013838499) (lf 139654620758136) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1130522264061280282) (lf 1712209) (lf 1712209)) (node (lf 2056381) (lf 6494019608349008805910) (lf 2056381) (lf 2056381)) (lf 1008916274136809496)) (node (node (lf 1450155) (lf 9371981919621785370682) (lf 1450155) (lf 1450155)) (node (lf 136354476007624) (lf 134704134553680) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195173) (lf 972878685991010346) (lf 3195173) (lf 3195173)) (lf 9371981903129110954012))) (node (node (node (lf 1155085) (lf 8264979109117012951084) (lf 1155085) (lf 1155085)) (node (lf 69823216705591) (lf 1144039658134208602) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 891809487940616200) (lf 1892581) (lf 1892581)) (lf 3424613)) (node (node (lf 85232590831888008332066826) (lf 126456722931776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1646665) (lf 1130500272888872972) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 1071957875780075532) (lf 1859763) (lf 1859763)) (lf 123151745499147)) (node (node (lf 1368103) (lf 9150485880549023481910) (lf 1368103) (lf 1368103)) (node (lf 102762974726248130400518164) (lf 1130534359360454692) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1148555360443678910) (lf 7969930271034297679894) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 123152416636952)) (node (node (lf 1369121227708629008) (lf 1144019866924793920) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 761947) (lf 1103500669115629636) (lf 761947) (lf 761947)) (node (lf 3522861) (lf 107764488159300) (lf 3522861) (lf 3522861)) (lf 14227767336))) (node (node (node (lf 5436219409) (lf 94564040491052) (lf 5436219409) (lf 5436219409)) (node (lf 21475369008) (lf 16845283336) (lf 21475369008) (lf 21475369008)) (node (lf 109412288176133265261609002) (lf 936856480001851400) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3342703)) (node (node (lf 86322065875085) (lf 125358553464916) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490512069) (lf 134702523645972) (lf 13490512069) (lf 13490512069)) (node (lf 8523800631) (lf 738671709057744916) (lf 8523800631) (lf 8523800631)) (lf 12885426200)) (node (node (lf 1333091880732491784) (lf 1026920777712959542) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 103367511432038939215151174) (lf 137999850127398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7969786163542802956324) (lf 3227913) (lf 3227913)) (lf 116558702215196)) (node (node (lf 34638307680279) (lf 1008916274136924232) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451359) (lf 134704670687320) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 130854232637534) (lf 3350935) (lf 3350935)) (lf 102261695397928))))))
set_option maxRecDepth 524288 in
private def p24929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1413b81fb03923bb4021805d1dfa3af476784791dba3b9677c8177152e2a6c043856a9dbb01ec54d8e4710420764447456b808601d477c859102ee15ac54d85af1c8e037a767cb131d9e3b747724efd80ba03c4021807900ea16442c9856b0ada174c2d085c51dfe2c4c7678ee501f23bf277fc05d008604d4751847902ee061c0ca8a909dfb2c4c57c8aa51df7031c05b407980f601e45484ef99d82010c03a85930ada17147518b131d9e3b945c74ef182e605dc54f4b49833606545a44eed8426030a2bfc68d0afd3b8602181771dc13b9e75381cd1df23bb45888ef11dcd3be602d81c916c13b9e0e68b111dce118c779853b0a6614c4142827703f63bbc0958b7f06ee2dec20984b69def11e45b94ef583f609dc13c81e29de70cf45bf4ef1823e2dfa777c04100ea3b1c05d4eed80f62a8a773c081010e3b9a775c37d16fd3ba6209812a9dcf2a345984ee580ba3ae459980750b2215ac2d780df1dc70f345ca4edd83923b72765c1c9151a023c57c8ea501e23af456d802d00c6162476581de95af064c56b4ee1804e013a76fcb73088e2f8a74ece9d03bd38ee26385391c761a0a350c6a10ab53b6e02e8edd00862e54299853102363b6c03a8e9f0b2609e42b682770b8a07ec0b34edb972a0f3408d805d00863b6c03a8edd80f62a9276dc19100ba010c2c885930ad615b42d785c502ca003406f80f100c201ac56d4ed98d3e174a762cec50b893b0e0218ed29cbb2dcc55d8ed300f639722e0c33706762f8a2b8c5c10b92159c2b8857b0c263b0a76bc59300e93b0e76180529dab1a343074ed3826a0592768c33717453b3e0408087151a2cca766c04f000202da765c69f0bc53b2634685a09d8f1684762c68d0b25179e2b885e69d8700141674ec180b2016c5994ebf8932211275ccb33022e2c4a3e7c1071139167634e859c8af32e640bc8aac8ae714c43e887d509321f3a231c46303862ec2231c57308c614fc29d81d5039206d22b9c57903f63ae423181ab17622b2403d803f034e2e5c2b98125039a041c5c08b0b02ee3a8c01385c10ace15ec0278bcb018e084c5964ebd81f63a9275dc69d0b813ae62318eb783863aca75ac69f0b5d3ace29f853b1d6307240dc460b8d3a182a757c69f0b21118e2318bca9d4b14cc07544638a6614c42318ea49d5b023405e446383922e5c23181c31762064c5af819515d600cc03281cd170207ec1098b2d0066055400d8a8d020e3ab22e3c5a30cf6171a756cb43010e045c0218b0b1592031c013817700f61f2605b804f0b3a1a742bd459b8d3e166a231c7c908c607340e18b81176205cc0ab8b5e8f9715c42e447c98a621f543e587c918093aae35986718d4a19c2754c5c900ea15c42cb415d8a663a820abc157002e0572753c5330a62084c752c28504ed3a8e09a81629d4302540774e9f83ba3a7603a85e10d3a163a44ec03100c9226e19a8bf48f930ff43e4446388c615e6299853104ee15ce1428bca88c715cc2318523179515ce23585790a62228c44f852704aa21cc56487d308be226c20d84fb113a19ac2b986b50ab122762248e9d089515e623183830a62149c12a8e990af213dc443457984aa149c23183831d3214c423588751142145c34785790cce117c3ea889d083611242258ac91d3b0ba40bb8bfd096a2ec274cc4f30ab238b6716851688c7118c2348e99113d3a6e00c801f02a93a66231846b180614c443988a308be226c27d841b1d321ad42b9866b08920bac5644e998a62228c29382550ab13a5e2ac86a18d5e15e42f7c6a10a71118e2f78462951b14cc077446384aa2cb46018a8d0a62149c71788a11d2e21d4231889d083613d428c868f0af2199c2248379110d3a5e2988c030726221a717c4f31c5d17be1098bca8aef128c2af45758aee17ba0a2c143028a138a28dc35b0c62146c2ba869887cf0f9c2054e9589ea145a749c4f31d093a4634985730c0a09ea747c50b09d6088c2924e539ca60082746c13d00660562745c4ff0ab517a635885e89d131024743c62b0d4a194a742c5290ab53a0e2b986048d0f02d410446418d0e131a2ddc5bb0c5b1a5431645b98c821ac42dc4e818a62141c2af4c5798ca315c1188c368b5715d42d54e7f809a0e5461a45f58c9219642fa4e7d8c5239ee35886409cf302d46ac45ed8ae617b41044e778c5218d63588634895312a42a64e758a0a0e44739c0b5070139c6127854c9cdf145c2048e6d8d261a5432a4e6b89d20e1c1a583589cd3005400e82ba9ccf00e41614e65847e07241214e6384d208fa730c08d0151397e054801b02b539760ef85c10d3a1782121c5330485396e2988e59849a153272bc67b0b45116616b845188a211642714e558a72197c34a86a69ca704fc0a084e29ca302340554e4f89d6141c2924e4d8a6214cc4e14e4b8c161a743124e4988221532723cabb079a2b1a722c2fb1c870a6c16b4e4189f20ea428d4e3f87be14b4187848707a238f629c86411c771ac43504e3989ca14642158e378d221976352865c9c6b067c719c5390bba1a043544e318a5a0f7c18783d69c5f14642ac8e2d8d1e38ae35886ae9c53139427b83970a35026e04d80e89c4f13941d2851c9c4b139427c851a86a30d441a980209c4714bc0f78257046538861ed852d07ea0d3c1e84e1f871a0d0470e451789ca145a70ec2c905e9) (q (ReplayFast.packedGroup 6 0x2d4a587c5230451264635289558d0a131a3f8c2590fe116c629885330b62095c12d89b292a314c4299895113ce097c4c64261846209822f2c57f0bc9252623c8bf281db00940138ad901da2bda3e4c03f113619342e48163001a000c3e4489b807e160c2d28ecc8d5f0cf444d41679d8a059a2d8c5310a6625dc12c89448a7b2e6c1008b1483cb021c08b805b0462080406e86af1d9216c2023c4db099e14cc0268049008e14f40bb817512922d4c5cc8749170a070c0e28bb304322f2c5878b191c9a02f4118801b002a2ef40aa847903ca25544c84b0f826a00fc10080c701962c045e28b0f166e03e47524b0f823a016c299808704622504184830b06062edc5e08bbb052a0cb400980751d5e15a24a4c53d0a2a2522569cad316851d2609e8748929305d40bb8047009201343af894895a708c45cb4949969a25245cd8285045d252601f8ad315fa03340638bab162a057459a808504aa14cc117822b04f207ec4a48adf130e1d4c29f80f1013e049c45f83af1181252608c808500b2095429980f30a7e1d4c09e818f0322072c0318bb10b123b444a4453f8232016429f4ad384aa2b4a579c1bf16c114f65b4853d03860744773453d8a7a2da428a8ad395a62bbe04680be8c2b17fc30a4ad389b6133c110822a93cb0c241de45fd820e019a2dac1071cc114f65b485150a7914fe13080dd0bfa19342da453d95ee031c588815d166203345bd804d0a7e14f44f28ad9022a03cc56c877d06120c2c5b6832116ed279657b80c7162205745988ea716d6046402c80cd16f60124026803f0a661d7c5b28179168e08bc115827903f6261c5b08231117e098418583030bfa2ddc5b8864d065a3b2a4c3c033034e04f40aa49498d3e1d9e2c880748ebf0a3c1174753970608c45cd47498a6606940c74727807e01dc03180510b1715fc2c546af810e02da349c231030918161ed834f07ea0f4a2f8c3f514d503fe357821101fe057429f84db099e14ec75e8eb70442071c0e081b88af3139477e40ff8422057407f8579161e14cc07580f915e6031c3874579842215e44f281548b9f075c13f45798a66005407744bf9d06173a07fc531127a1fac25f84e51dfa1a4c34a860502f2052c108815d0d5e15e475e85f1151a1c9c13f88e101fe0a3c5c147278422052c75e85f1108d12fe3f581790422057435784bf0af117c629f853b0ab706f40df81ba897f1abc29385310a6624f449d88cd1dea088c470827f04b2180c30386a50c1217c435d8235097e156a2bcc4db099e086c0e1857889971a942f84211953624443f58949166a2cdc10885230d5e05dc5988215161a132c1df8b4106060df459d44cb8fd6132c0268949166a2cdc7838aef02f22cbc291822f006e14c409180b316820ebc50d83fd140d132e29887670eb60ff45a0421192922cd43f58179165e3c1c577803702ee2cc409d8b3702b610ec3578215161a084459c853d0996136459f836b019602cc3a487270ea6048c1c2875e92932a6c4a4898712921abc26d84cf15a60a3c10d4ad392921abc26d84cf1e160a3c10c49498d5e2b4c0e189491e16136c26782190a4608ba785c6af042a2cda4a4c1c303822522393c5310a661c9a569c1c315a53c2614d82d495a73c1c57787eb0a7a132c26c81c1166225240ba808d165e00dc05780a906d603c421d815702b606440d581a5025e2b4c5998ec100ee00940c380630baf175c326858c9e0b0c0416d42118422070c78247339d9e1812393c7670e4e09643994f079e0e1abc2988533119a24f4470870f166e09641178b3904262c340648523167d3c1e54d86af166e1fac38780c7161a08541478f05966205dc59a456f8bae004c326856e9e072cac2aa8b2c9e03146477fc5390d221a9435145d18d021742357c6af1dfe14c445b825f1279146e272834d07460f7428d46af8d5e3bfe29988cc8d5f1abc45b4efd89e61462773cee716c93b9635986438d4a190a357cee50a4e3bd474586af0d653bd648e83fd12211abe35285f10d5d3b96298893c9d9f1a543494ecb8b2e01d275ccb3902ba2c72726cb1902ba2cda31dc63b0cb21ae2315c6a50c55255613c853312aa3ae4726494996622ce426d84cf0a662c34110820112aa25224c3c283166d2556298895504ae097c4f949558a62261c12c89549d73096c4a44e479d46096c0f14b4989fa0fe42ad4ad797a20cdc5ec4a8d8a66063c4f2c01b151903fe0c0828f1d7a15b456f8199169903b6299808f01fe03b2357c1ef04be08d22b9c6b10d5e3a4a039c0730f8115ae5998479167901ce0e6807316d205dc55643ff9c8e2a6a06dc0db07fe2d02039c1d500e60744773415f82f22d1a039c1d10ad614c4039888f0fa222840bb83ff158d01ce2b5807300de118c0e48ea702be3ae455281771d95057e0af804308f22aec0bb8573087e39722b5c1d50ad515b65a48ad715b5159e02180750b2615b42e2858f0ace17844f2456b9dce15ac23149e58a6614c477a8ea28ad73bb42998531050a072413b812503f603c477e8ecf1d663af42b58ee500f62a9454d8e4708f227940ed88209dcb3b04772456b9d822cf45908abb010e01ec2b54efd866e0cf45f94ef980863a8c0b3844717193b3e2998531050a09dc0fd81c900863b3c55d8b8f00f605dc02d80751d8a3a8a76ec68d0b893b3e07885330a62) (ReplayFast.packedGroup 6 0x19bc50586b108da1a3c28b8a6881bb070406e45518aa2154e2988533046215544d945518a662e546028231165e2fca222c11902362f5a149c5930d1a183c2c8869f0b5e3a9c757844517a103760e180dc82cf059c03a40dd8526037425a8bd281bb037425684778d5e301419b8bf281bb036c2988533095a159c14984ad01b614c429980dd08ee08c44d78551136511de0df8b3a81bb046402c803f00ea164434f85d30b5e036c06e8231026a03840c2806101e206440358aea880715542018a6506ea0b245bd830b14150b2e4d980e101c611cc23d855307da022c0448e3a8527036c02c803f059617e423b8bd716d62f3c08d8bd1095a0f1403a858f0b221a7434f857b0c3a2cdc1498bab151117e6197832b17e511de16580db0a6214cc2568b5d08ee159e5bf8b810aaa26cc1188af288ef016408c803f00ea164434f861d01b614c429984770ace17e411889b3105e046402c80db0b221a7c2d7823101c6020405f85988bf3165433d864b0232036c2fc80dc8acf0b7c14982d488ef164434f861d0b5e046406d80590a6214cc3a48567046226cc07080f108ee20be09c882e88ef11dc5e545678b2a19ec325811901b614c406e85670aaa10045058407037e2e3c5c982fd06262e2a3a4c5910d3e16bc2c7869d0af6046406d8059007e0014007805301c6037c0ba823101e211dc3a44b5d8a6214cc5f58bed0aaa26cc11881bf17192cfe01f80750b1e1a742bd805300062c6259bc139151706fc5c34a8997a200fc1498005052e014c5e6817516aa0bfc21d803b057920be2aa8bf28bf3159c2aa83410801159e0df8b94880715542014477851e0492165c0db00b200fc26b84cf0a620b1419682e9095a11741658bd716d60f1408d844700ea29942c785930d3a1a34312860f06860fe423b42cb895a0ba41968059007e046403a85930d1a183c23b85930d1a183c2c8869f0c3a133c16284d708ba0cb406d805905963abc2b38edf088e04e4579456781b60ba42998c0517ea03741ba823118060c4c4cb830917c10b2e298829905962fcc5fa855514c911de16282cd05a20a6476f8bf488e300fc2c885930d3e1a342d7860f059a111608c80db00b2003c14c80e304622f02220c0751d8e02e20ffce4b068506760df8b90826f00fc21f8b1902ee2cfa06ec1bf172d036e0ff80db00f62ebc03e84b517f5036e5b681ff180a2fcc19b80dd17ae07245ca847901b607345bf40db83fe07245ca805901ae14c429981c3175e05dc417856701b61ffa06ecb6d03fe301419b8059007e046403a85910d3e16bc2e9819d038e2e5423c8231026e062c00680dc833b2db40ff8c05066e016408c803f00ea164434f85d316fe06745ca8479046204d40c5419d83fe2dfc5b68c05066e016408c803f078e0f3c0df8baf02ee01d42c9868d0b8a2a2c29385331d3a06440c7812f027a2c640b18b5d088a11040fe819d1c750f2e7738b68878b118c5ec42658a7612da101c03f17022fb45d88be102ee00ac172805283ff0f345b686af0236016459b8b8f03fe2f440e681c31c9a3ada0ffc3cd166e2e3c5b68bf515120f141e586af0236016401f85270a6214cc1188555138611c423b820303822e8c03d80750b2a19ec2fd826503f607fc5db420396da0f345fa8555166e2e3c11886af0236016401f8b73026a080c03a85f903f608045dbc0c3176d17e601f85310a6609942fc868d0e521714024816284070f345b985310aaa14cc11889c308ee11c454483c50796046c29385950cf617ec1018264966f2db43578059023600fc1e681bf174601ec0e38bf503922f442aa8b371cc210fc7828ede9cc301d42cb864d0cfa1282726c07b1cc12cde5b683cd0d5e046c02c803f17de01f403a85950cf617ec7268b8f166e2f440e681c31d6f2dcc5d181770acd2cde29d8b37038212da59bc3cd166e2fd2726c53b037e12da59bc11b166d2db62558e4d17e60f1c1e78a8b16da016401f852717f601f419581c5039e07440e58baf16fe2f5c5ca8177026a046403a85910b261a7c34685d30b8a3a740c58ea3032e11ec1014ea7865600fc14c8ea69d5f00fc753c2e9059d39362558e4c95bf01ec03b8ade9c9b07441e68bd1039e07141e283cb079a046c5b680591d4e39325decbbd00e93aa60bb8b189d4f00fc2938a8917de2e8c5b9807d065e04d40bb80751632163c2c885930d3a1a7c34685e10ba617140ef818b02c6122420d82029cc3070c5d14b6d96da07447308bd69d07064c0394b6d96da0f340e88bd09cc308c40e58b9496db08c40e58b6c9c9b0f345e0c1cb171d2ef62c9857f00a52eee22d82da948b30141be8b2c929314c45c38b13172a2e5c1be8555148916665968bd9010e08c407145518aaa25220c4c59900e904de1f082310a4e14c42998479079a0f3c4e1818903162a2c2a88136976f2cac1e68b2097570b7c16a4b99971e0cdc5cb4b6d9dc62e3a569cec10a6214cc56989b301c6021c7814ad395a608c45898b950aaa0df42014b53818e02e22b5c0ff040b15ac5a1413988f20c4209bc139026e123c71d41ff840a07fc71d45c18b822fb41998bf4969b163c03a4b47866a2cf259fc45517412cee25a8b90966f149c29885330aaa08c44d9826513860f341e583c508ee11c45b98a890407080c0fe8e3a965f11e44d74b199d5205923a4cb850e92))) (q (q (ReplayFast.packedGroup 6 0x111c5b040898a622e5c5b08b130aaa08044c2404b86fa2d4a023c60b0af5003608e8121165605745a0400181b6000403d807d001a011c5d38e4d03a2118c2168ba103922e0c23c804b1041011e0e1800d800201ec06d800d008e02242388bae8097012c1808a06808f036c000807b00fa0034023853101122e6c5d88b83175e071c2aa860f1742209400080db0a62012c1808a0a8113036c000807b00fa003425a8047974e2f4c5fe819d0aa62fea006c089095e000403d853301b600340238b9a8113000403e807b01b614cc5d38bd3033a011e11887fb0002036c29980490e45000606d80dd0002022c0238463039a022477981c9173205dc07041d397460cd45d7408b8002036c29885330116011c35781d3046226bc4d9849b1809074e0008ad7008f12ac000804717de0cd45fd41398b622542045c001062211da044ced1176100360e58b828003037406d82930002003423181cd01160224070c03f0a6214cc3fd8825104212640c184791cb9022e000800d039a118c14980db0a6207245b08177104a208424c8edb171d00360e880018526036c02c803f088a00040e380750b221a7c2d785d30c3a022c0e9800d078a2f4423c8139001e004406f818701e206440ca806b15c5003622280590462038c070800d010a03c40c28191032a064c2a88b0b15d62d7c01b806483a7011c00081c717222e140e98b8d04070c045dd41d38002071c5c3808b088a016401f80750b2a19ec32585910d3e16bc06d80d703a6030c56941d3838e08544a4408b839e000602384450526036c02c803f011601d42c785910b261a7434f868d0bc216bc30e85c5040600040e98bd3179e2dac1e2817717a23b4c09c843f052e39145e641d381b614cc11889af03a63bdc5c041d3888a016406d823101c602042998531136600fc0bb8ea31da607ec3ad80bd0b3100061018047088a016401f80750b1e1a742bd829300022f4c5e78b6b170e05dc0e98e45179a00ac3a941d38a6610fc34240018406011c2228059007e022c03a85970c9a19f40008b8116e22ddc1e58b7e8003080c2228059007e022c03a858f0d3a178414980db0a6205dc0e98265087e0004412875b8a6612644d7825903c50006149817700b200fc03a858f0d3a15ec5f680010ea7014c3a4c2df05b5074e04580dd03a5099603a858f0d3a17842998167163207ec09785b1031e06440ee4203888a016401f808b00ea164c34685c50b221a7c2e985af0b1e1a742bd8293058a0994101823116d60f140bb84471da5080e26784d708ba037406d80590a6214cc4d789b301c603844d6800d010a03c424c81851616080c0c88195007201945754265811611141498059007e14cc1328b6b170e0f140bb84470d0b2c64201c12f031e064474e426581b603740458265099e135c162845d088a016401f80750b2a19ec32585310d0a2e042018b7e8d0b036c04584cf09ae0b1422e844500b200fc03a85930d1a17142c7869d0bc20a4c29981770d0a3a740f181910b62063c0fd812f02c51a1616285310a662e5c77c8447135a097c53245f9807e01d42c9868d0b8a163c34e85e102ee391a045c31109560a4c02380db0a662ddc0458bd2862312ac02381cb17210a4e02380dd01b62e9c1498311176210b45d08ba303922e0c23c88210602281c026875a885b07345b28bb109ae133c162844708ba29842168479174510b60e48b828527011c06e8ba700b200fc5cd8119062201d42cb864d0cfa0a4c5d08b9b17622ebc1e5c55509420c041bdc43f05b50a4e06e8b9b02320c4406d860f038e0a4a188c0dd008e12ac5d3429386f62e0a023c5f9008d065e11882011289022e0bb8310808f0cfc06e853b008e12da044c1770795000602c803f00ea164434f85af01b6008c0008003004a037c0448aeb01e20644036408980b200fc03a85930d1a171406d81771d3e058c0fd85b0808f07440e7844505261d4c02c803f008e2dac0e58177170e3a740c8819503262b8c5aa803300d1011e1498753092e037406d8059007e149c298853300ea163c2c8869d0d3e15ec2d785d30e9208c44d789b3008e038c177800d011602240c28197032620bc4d6841b09f6112433386690d621a9432d8685085a131c4d58a8308762a1a417c455026e2dc23a4c2930ea6072c5c6874908aa0b7c17782d705362e2a3a9c49701ba036c02c803f0a4e14c42998b9b150a04640e58ba3039e2e0c3a98b65026a26bc4d9813700ea11ec4d6859109f61a7c22485af0cd2038c352808b01122552149c33f01ba14ec14984b68c1f0b1426784d708ba14c45cd8b6517622ebc2aa844714c90a4e0e881cf088a0ba402c803f052601d42c785910b261a7434f868d0af616bc30785c506f6011c1188b6b02ee3a8c029805503f6001416680b501862c72023c0db00b200fc299899701c60004029805108da011c4d8437b80b200fc06e80750b221a7c2d7818101b61d4c0718081010e0dea149c29305d2072c3a4c059007e01d42c9868d0b8a164434f85af0b1e1a742f0857b01b62d845c3817700a6000400180e302c6095c0f1429381ba2e6c1498bae8acf2ebc1be8b1488e32e6c2a98bb086f702fc58a431184621fea149c49705d2036c02c803f0a4e14c45e080750532163c2c8829308e21a7434f837b06ea189430e83110836121c1a1847f07f2) (ReplayFast.packedGroup 6 0x475e84b501c1038e0008aac81bb00041878aba809704dc02580fe817b085405e404b8096071c07180dc823300041ff40e3839e012e09b804b01fd022e1e783c71c75012e0008abb0096038c04580010272065c563833702320f342aa805900020614092812b01e2041c2028a930802021432780df0bfe16da0c2c5310dc201e403a812b0b2a101433d864b0801037609c8001154a0ffc2a98ac68097000455d808b01c600040258aa30272065c13c804301ba00041ff8ac70aaa14c441289871de1037619b8197023201640008ac700f2155403a85950cf617ec13181fb0186037209cc0011591038e0e5804a81b7000455d404b80022aec045800d032e08c408c8059000214cc55180db07fe2b1c0218135066a012c34f85910b8617dc03a80e3027226340fd81db1d45038e118811900b214cc13c826103f602f404080e30b6619ec2ea818503b21fea0cbc0011551057e02181e481bb00042988aa3152e2b241ff8ac70402037209bc001153503fe0008aae811706fc04540e181c22aea076c34f1c7d03860008abf062a2a4206ec55512ed036e26d84cf044200042998aa3152e2abc1ff819681170034256808b040a0842045c0010a662abc55d8ac9046211e41ff89ae8097174c2d783cd0002149c298853315462abc53f813504620b2c0c5400d954a000600681c90a66022c07780150036012c006800101fe036c14b8ebd1d6601cc0aa856c81b70744006408b801a07240e8808a8097070c006c00d17a2000400680ff00962dac0e38b8708f2073c1e2404b8002003475c804b023e2f5a025c293001a2e6c0008eb9167214cc077808f1606031c1e58ee10af61a742c7805d007e01d419a8bd6801b000407f8137001a071c045815d033a04dc00681c7011614cc077808f003a0a4c1e5815d009600fc06d8be316422c1c5c78027018e016c06e80750d5e2fca06ec03f0b1e1a742bd80dc81b704dc00681c7011614cc077808f003a0a4c1e5815d009600fc02e80db01da01d206dc00101fe071c070803f0b1e1a742bd80db08f22e3457c8027018e03765d5805081b7163c34e857b007e2c2c5f68027018e014416f845b05b10036000800d052604dc162853301de023c1e5815d08ee04dc14982c501b60374076c335066e301206eca8d0322017429980ef011e020475280f10796057401f80750b1e164c34e868d0b0e15ec2d080dd04ca03b45888af700c6031c56c804f034e057a132c05d0791037601f8b1515fa03745b240db84ca036a162c0011686022c59a8b3d1662017419b800d02ee01ec000803f0a6601d42c785930d3a1a342f085c5058a2c34100840302c50b160bb807b0a6602fc00d818f011306440ef404b826e0a4c00080ff0112071c045815d07960674045853301de023c040815d058a170400080ff007e0c4402e80750b261a342d080e1009611e45228b531615012e01f8af900962e52070c0e116590c4601f8b8f16422c1c5f9805b018e0df4220429797462e0c23c8bb081130004006813705260c440ae83cb0a6603bc040808f058a170401f844500ea164c34685a1085a04dc149831102ba111429980ef0102136c267822107960b142e08089052e2a341e4c1910791111626782c509ae117402e8bf516422fcc76f837d0db90f260bb803f1d390a5e5d1853d162a159c02e8eee81130c440ae83cb058a170401f82970112036c5d1805b026a3b7c7544311858a133c26b845d00022d0c598844700022cd40bb8531168215544154137839e111409b41fd8f8a1f0c12c87d4826f0a4c18881fd0a6603bc00e813716e2074e22a82dc826f0a4c18881fd02ba0f2c29980ef011e072c00e81d302ee0f2423982dd026e2c842388b0688e72c7c2388b04826f04d402d803f087e04dc76983350b922cac584864d0402031c44d41d385262e8c5d0805d03a60b721e4caf908e22c4a0e9cb8303a604d409b41fd80022cf4598800103962ccc09a80ff08e611ec02e8b3502ee01ec540803f0a4e14c4299800d16822d1c58c80750bf2164c34685c51d3a3a8c0c1850303fa26cc1e483c31c750c460e7831102ba111414983cb0a6603bc04781cb052e11de5d18b7316422c1c0bb84718402031c3e44445800200321e5cebd15bd0a5e14c833300ba14cc077808f0102057401f80750b1e16442c9869d0d3e1a342bd85690b42171414b83cb085b2c4457b8eeb16a50f2e29980ef011e02040ae803f026a004c0138afd15da05dc1008ea2852f14cc077808f02ba2e0c57c8b13052e2d82188c001167a073c1498001166a0004598817703962ccc09a833300ba01ec07f803f0a6214cc00680750b1e164c34e868d0bc217140ef81e302c6060c12d830f13650a5e0638ee08527000407f84ad05260f1414b847917a10a5e5458293838212b426d84cf0526057411081bf0a66057400080ff0a62003406d8265171e2fcc5b98b210aaa08044a5818303ce2152132c53301de023c040815d000203fc01f805d066e11e45b08af91626031c10080b70b4619ec2ca807500ee3af456d40db8002003429980ef011e02040ae803f172e3014132805b0d5e168c33d859500ea01dc06d4293837e022e000856a8113133c26b82c508ba2e54045808884cb00fc5968b0b01ba2e020cec11d165a2c84070c479162503761008efa81b73af4575408b972e)) (q (ReplayFast.packedGroup 6 0x172e2e584af09392916522849c95a70adc01b82c49593199c28e4ac78aa2191a561c0bf04411aae12386aa8b731c2c3c3809f11fd03d62dc80f48b7701842dd4abf8a66091c2a64abb894614341b54aad89162ab255bc2ab156710642144aaf8a1e09b41884aad855210a2554c417091610a41928aa58aba198a194c4010a720ca2551c3db07ee0f422ddc0f70b760d7254fc48d029a075c0d14a9b806a01b254bcc4b1b4e0b946d44a938626369a548c507062126be1f5809f135d2a2e12a83718a1a0dc2544c19b19952a1e0a68432950b2a1465e831319712a1618a83191aa92a0e256836a95031d4c2054a7f8d22145a1e5c3cb14cb157c1ac4a61875e0992522c4731d95282e20c842a940f0c3c23e49b3861e0f42343c5050d0d26be1a5838b06b526b61f58505016a0e2c04f83811cee0d6a4c6c3e507fd25de1878480889f113c27149558802149421449518aa211fa330c66108fd17b62f686b4841308242bac5750d35252e34c8e24901f0fdc1e948018d2a0d620a4c80f055220020a3c1470292138a4a4c05b1d952516034825100cd004e02181310025226e27d855890ff34541778d108ae715cc34748559c6e1462417c419086120ae18a83131945209627288219dfe38923eaccab0196324a3e4cee507a51f1611282608f870bcc1778d568eb700dc057458b8b16018a3a9c56308591c9e23c849e8e47124c034444180821102370c03b0876056a36ec51109c5061e0998193030d1ac623f8255030208f2357c4bb0aad1ab60d680688d57099c0f8823c8d5338ac2ab46a7882e10aa352c34b070a0d6a351c4c70cb502ce1f7854c815b02cc00a80ac8d431624339469f8922153234ec4eb05870944249854c85730ae400c82c28d2b157c21646938a720c9a346c3f70d170f6c2054689890a193a342c62b0cba10a42628358846f096411b4683856a0a5a340c4010aa2120233fc255047d19f631583f90ca7194c204467b9cda145a1eac3f707a919de2af86990a2d19d602c805d0c820d34322862d06b519be27985168cdb09242a6466b894e0dba320c3dd0c81199e399827c8cc31544200465f84aa09f232cc1eb096d195e273852b0bdd193e02e805b0c91193676786728c973bfc28b464988321202320c34d07ad002602186131daa1f2c76b800902c918fe00a81548c7b00d40334639806e056a318c2cf008e014a313c57b00a5188e01a80688c430fcc2a6461d8a1e0daa151c2a30542138a30dc28d0a9918662ca864507a1183e00d80a88c1307ec061460785e601442c2847706850f3e1e785750411181601880668bff0a5416645d5804a01dc2ea40a1810a02822fec30105a917ee08785f9896215320d8c1110a9906be0d881af0a99044e08980668bef11a40ab45df803e0af22eec4eb0a9902ee1be80ba8bb70a6c16e41b7887e0b720d9c1b70a9206ca2ebc033035e01960868064857f0a6c15f45d580c6175c0c345d38ad609f22e4c10d021e153214ec29f053a138a2e0c0330b81171601980668b8306c403445bf8aba10b210fc0310bf9085e10b84d5043d16f60218b1882cf010c0b345b78a521a822b8c0450ae116ce02d86928b63015c39345af8a5238ba2d6c0371cbd16a62998e648b470cb475745a18a523a622ccc5291d15165e2998e6280a700fc029404f807e013a028c03f00a1015601f8054890314ac240447f8a5611fa23ec52b08f90f5629683d487a314b41e8442f89ce10ba218c4e70861058e0218162830f016c0c340df80b2037a167c045059d018e02b8062859b011416642d3808a0b4a168c04505a105a6021816882cb010c0b240bb808202ea05cc041017102de02080b686bf13a41af435d89d20d721adc4e906b5062e02d818a8a33139428c45578a52155a119c52f04650f5e29683d687a714b41e942398a5e08e211bc52f046d08d629782348a3b139428e435989d20d622acc5290ab110ce27384328853139c214442b89ce10aa2cac6950c81164e34a866a8b231a5431c458f8d2a16a22c4c6950cbd100e35284028b0f1a942ed45778d3a2d32009c69d002515b634e86768ad7182430345698c12177a2b3c6090b79159630485ac8ac7196432b45618cb219222afc6590c61157632c86228aa7196430d45518d0219d229ec6810cd914e634086208a4f1a0430c45258d0219821e4c6b10791136e358866e898f1ac433344af8bfe19fa24dc5ff0c7d11de2ff862688e7193433e44718cf618f2222c69f0b7d10f63568538885b1aac29c44038d4614e2200c6a90a710ffe3538538879f1a2c26343cb8d12131a1e4c683098d004e2b28012878f010c75143c58a5a18121b9c52916910dc6298857686df14c42b1436d8a62157a11fc533047d0dae298855c862314c42b042cb89de0db2162c4ed08790a5e2778372852713bc1b7426589de0daa131c4ef06e109862758524848b14cc12242418a66090211ec533047900060008ac6840b000456141e580022afa0edc001156d07660008ab2833b0004551418580022a7a0aec001152d04e60008a90826f1a042ee40e1849a06d203cc523077d01d61fc887e8097070c016c0e10096000455d8aaf00ba3a9407c80f11d7a05740008aa9152e01e45488a9300820474016813700c6162434f859100e904de0008191032a2a34552407580ea0cd456340e18096) (ReplayFast.packedGroup 6 0x38ac1e1855687ab0f6c29585ef1cf610042a883f707aa2a8c06b84c5097a12042db81811e2135361a78d4c9e63142c0f88ac384962b0a797c1f104e208fa771c52d1dc52b0e11f823d01ca071c5614f2d87f20f9a795c6450b2239d2794c48b08593c9e249866c997b0fdc65e4f2587ee166278bc4ff1e2d3c8e1fe83f714913c861f28f1f87be245a78ec4e50a56121c7804f1b838e08f278cc92507b6246a78bc25b0b6d26062728821130125e61f28f1692e725e41ed89729e2f0f7c52d49e187ca0f7c4f04f1589ea13dc5284f1389ca192a788c25504813c3e2b1840a9cfb00e415e4bef97de39f2786c14d0fc91eee1f683e50f751e5e1f283ed0f2d1db61f6876c8f7b0f941f687bc9e170f941f687849e0f0fb43c34e93807600dc131467f9d26035c33f4eab893239f4755889a9e0b23ec483883b11fa240424483f71df9196624986589d233a4428c4855890a21545594f03869e289277ece7d1d56155a77dc48d080529861558a6114cb29943314ef98696290a77bc1230f153bd62458ef3855a2002775c39905560d6271ec4e91c793a9e1a68ea69dcf12242164ee581ae06041214557893213ec2ab4ee3869a2002342c2ad0d09291e1fe8a469dc3053471c4edf9c422452753c2ad1d4e18bc1ac4edb87ba0f8c52d4ed3813e1c4a768c1ed04853b361be8cac9d9706043244ec783e21aac133850b0446071c10c4ec587f2155a326c64d08f93b0620b84f51c712f4620d849917a13afe2b585ce9d730e241cf89fe900313a440040cf8c6615940674eb7927e126449b4eaf9d7e212a754c49912492a96283836a88630c9c55284309d4f14945594ea39616244274cc4f50a313a2e24b84b69d070ab424384e9085a0ffc5cd855d0b120c9c0cc8ab69cff10042a88e7d8836126423e4e77883214ac4aa4e6d80c20c9a732c2ad16bd398e12381f104ce08fa44ac48b091e225272fc48f17313976216855d064d3936162846b0575392e1c4890a97631a145d84e478aaa09ea722c2711c83143c1884681890e1a0234ac69506bd38ee1568b0a9c5f0fe45404e2d8fd21fbc3f584991135332e12d8cca9c4714ac20c84851b4739542154d7383a212da6aac4ab06d52e9e5d386ce8cdb14cc3364d4d87fa0f42696c3f51501346627e8ccb87fa16da33dc67b081532f61fc8a3e997319cc2c48ab29913023c0544bcb89ca139c49845f584b62f2a11cc5f504712e1e27b8b86980b190c3294c03803a00640574649890a19225a7c22f169d2ff627f825b0ab12fee2af866297832f0435a4a0187120e7c5004bf5812a03a25f9cbcb116d2ede2948bb697df13cc5bf867297db1a4428e487f90fe30725f5c0b51cfd2f8e1fb83f9143d1a0620d868097c30e1c4854bd9869a190473e835897af1a14348451b813e146a5e9c01902b52f4616484488b2b16543398480979f19bc28b8bcd89ee24525e5c6671c492f067678578977713942748904976f100c34885788d0314ac3404bb18d2219ba5d7c4f31c712eae1fc8910974f139c5cd4ba387320e144744ba1871e1d0a4ddc9b5093226ea5cdc52b090a10643404b998a522e5e279864a972b3bfc28e4b939262121449d4b918a5e14ac4664b8f844e2f0a5c6c399073623d25c5c5290a5624f25c3c38f0c952d561cd839d0e2116ee1f585ba95d701f45754aa985522aa255bc48516a929862428ab6935b0d2c4d643d587b60f522d8c0250b6116be27285ae841f0fbc53041438286083a417c485105d2e1604a80be8b33096c2cc46a587c61a9233ac3dd0ce9165e1238596967b016402e8b3c9707139472041138062044a2b8c4470ae12e061d7841496ff3b3c28c46d38762098232bc5890855193e32783df0d99193e24886cf09061b4c32784db0cad2dee1368ada96ef053424686a682f70534246817b0d4e173632e85cc96e7006c00a815a841f083c0b84b71827605c2318c07b0ae318c42b84169826a05a25b6c03701612d56156882e94f70fbc16545018a0213dc27e8a7a809f009402747698ed201344184425884a00825a1c4f316a9162e22a82d6809f01dc2c5804e960f2c1c0bb8b4296d71dac3b8814d0f0d0b0e1f882c296cb0e2c1c8839714612d8672c812496bf122c2144165888e05925aec3dd069a0d625a9c69107ba0d345a94b559c5a155a3a9c753081905560aa82c496a718ac1ac4b4d81c615325a4c11f06fa02e25a3c2590ae52d0e0ba8d7c968313741314b2b8a2e2cac17b4079882601e2098c13102c52cee07d80669673060c7114b37966e31a41788ddc966f0bac1718c66966b0a2c2a64b33826a16f22b9c5730af1111622285e296633a0c0064b2f99120c64609461182ea361a003c6111daa395c76b800701712cb620c848508552cae2a986988c7310ec31c4b2185ca378258fc4ed0d3d2c762798556963309647494b15962631a2318c011000618c2543c48d150d2c4e17482ef1bb92c462bd860b05992c3624a854c96170d2c1ac4b0986f234b2583cd7302f2368a582c17302ea318a581c177019a33c257ecc2b0192306a57cc12b15ef093c09346a998e235340638d188ca31aa432846bb84f615ac35d4af384aa3a02576c17702ea35ea575c5810c220ba4166800500a115c62b8816495c70a5417182cc95bf0fcc1324adb8a1e0db256cc285051608f256bc0990189)))) (q (q (ReplayFast.packedGroup 6 0x249a3e4c255079d1c6629588168483022c1208f5f1256245c48584e7069e0ff471f465f9db628ca1e7c4fd069e0ff43e48e848483022c12582410cbe07c479882551e3e0f3c24284e7122e346448543cf890a14ac2738a5b149625e41a785ef061e39ec1e7465f8116139c242824111b624ac48b88b112163c7c12d8d18879f0f5c7728b9a8483090406b808b1e3e121429584e70bde3dec48b42419eda106429584e70116092c2d481ed0476090412a89171162242c384834f0a0a02d41e745a9849616a2316ca870fd5022e0458ec7155210743168933197a197c48c463787c60f6c517462d89ce022c7638aa909d6107412587190a523d4431683f3157e120c1f284030c6e25ac273852907ca100c35989830aae1946232891a8c5b14a42738ec704960f9444a840307fe18dc31686511eae260e27383d492d73d5c48e471989ce2aa448a893d12423d4407646af8aa6198a32fc90d125e22cc385834f1cea18dc321830f1545194648488fb070a38ea21ec6af08fd022e20e808b07ca22545548b8b087a24644998cbd0ca224bc1878bf08ca3092c20183d50d6629342cc865106e510f64f689ef13c60c3c65e8efd08ca27aa045c41d155210f41ed84e7112a2e2c12587190cbe0fdc1ea84030d66166448883db09ce17bc73d84030d66092c1b98e2104aa022c798841708ca260a32fc3db09ce2e2c2f78e7b127a0c3c76f408b87b617bc73d84030d6613f41b983c50cbe022a38cc4e713ce139c12583d511c1197e12a80d703da08fa21ec41d15522e2c46c892107ca139c44a84030c0610f478b87190cbe3cc240bc30f1d051c6638c8f9112d510f61fc8075087a205a4f3c9df13ce3d044f9497f818e350a328c2551e6225fa205c65108153e461c88a8080eb0fdc03a44ff89fa13fc4564f8f87ee0fe43a649d787ee275a7c6c49910d13e1620c847e9e7315a4332423b84763e124a8c40108322542602c16108952b1e563847c95533d7c20e8aa9125e2aa4236841d07ca23bc48c8341061e24341c68c0495530f945544ecb816a034a554c46d083a225455488f3123a139c29683411e721c3a554c46d083a22545548ecb11b12aa644a8aa91d9714ac27384030c06197c5484aa991a60d041878aa908ca237a5c6c30f055a2d745c6862f01ae154476582429f1724644848f89855a2f627a0c34f1e813e1e4978ee3855a3b8a44ac48711293cae1a783f51e560f12711c4e71c453dee73d84db1ef53e160e58e808d271a4c3234f8186960f2a5f0cf8113ea0e4439c49ff97c227fc1c5873e9dcf14ac773441d88d2107275fc1cb06dd2bce24b8af297df13945cc443d9d7e10f21e1c3c317dd3e0e73d83d29f030e341d387428cfb0e6433e8e6a8ca70e643294f7f802e006c0574e89854e0d041cc8e8916b93dae7b5803502293df61a783f51ce93dee1878e31098a11f47bcc49715493dde1538800864f06641934f6d84e23cc27b3c5290a5629f2782c2a71cd53b461f28bb692972e64490441d88d61072340c41b0d020f240c08ed08d3f0fa47b3441d9ede1a7c518841d1e0a0f944a588f5120a247c49d834d061e3db24a5c69f083a3c147b78a311eb62eec7bb894b115e0f94410494b87ca3dbc7ad8bbb12962084454494b869a0a9c7b68b5d061e157c4a588b68ca70d3415383411eda2d74187862b1756194a7bbc69f083a3c141f28f6f14623d6c5dd8f759dfe38944554f05946223b4458892911fa3c1448b4f73869a0c3c7b8c3991edb0a9c1a08359064a14e43174f05854e13e433bc67716b9203e247848710f51076722869f14623c147b68bbb07d23dbc7ad81f10a6610b420185610d22203c20e891e901f092c40780d70b5110761f488eb054e3a54400841d12353dbe243848f108d203e4078641061e24f27b6c3e911da245c44882a71dc53c1634f88fb12060c3c22f8f049ed701a408a4f69869a38c215dc017003e0aea20ec34908393d9e1f283df14511b7625e8800883b13b420e86dc9e6b121c79a480f869a203a448c487091e22427b2c3f710c93ae61cd8eb893fb14b42958a2a93a728cc1d289fc938f271c4e9427b83ae09ea70cc8f512520e6448249c7874a271a537ca0d14e629bc5248a6d0592126470c4bd9869620025c6c3dd17b128c65188b8d1e8e1d2c5b28a24946328c475c8f6494632884518839313ed3d9650683871491055600f8019083e05525d5cbab12793d8e1c788e89ec3247c1c789089ebf141c79f4f5792221c3c45b8f57069e39d27aecf4f1252244c1c887109eb714b4295891c9eb313e427b88ac9eaf24741fa89109eab0efc1324f539ea61c041c888e89ea70e9c1c687049ea33d4449083f512293d461fc83f712113d3e7a68709072e242a7a6c3a9071e1c127a5c4e517293d260fa823e9e8f0ea41c783a50e753c6e1258f2f01ca3c6a7a2cf45072e0eac4ff4f458e7e0e4c3a74f1b849602fc78d41f583ea07dc0104f438a5a14ac5334f4187ea38fa78dc1f104e2143c78d82209e7f09a41884f3d8bde39ec71843d5861e0f52450c487091e2282696c52d1a593cee1c783a5140930161fa8c051c413ce61d387528d63106c24c86b111353cde243848f113d1a7e1f9824b09da14cc34f4f35891e223a4ebc3f913ad3cce1878efc9e2312442ee46bb81ae08fa2dbc6bb0ab10f0e2bc8bb70d1e) (q (ReplayFast.packedGroup 6 0xe041cf838910dd0e0643b839310d90abe50089f90726288a11dca250e960e544fd41f58e820e1c3aa40ed864e0e0411d83c901da07c444a84ff01160fc427082650596029c15781f487930e040f880ed0476022c1d7889509fd0e0611d808b112a03b427383f104960e041e48bcf0d2219742d480f9052e0a9455983d487933d6c273808b04960ebc1e483d5179e1a4432e8598879323dc475864511d10e06277808b04960fc429983c90702022c1d784fe8b33106455644ff9eb23d6c27384ff079f3d6c1e7891c89ff3d6428b86910cba139c20c864b07be32e21e9c3df124103b607683d304750f565c5891d1222191449e404f8336013a1e9c4ef011614cc1f8824b070317e420a40ed870207c4125823b01160f4c1d8889f09ce0f54489891f127e0ff448980ed123d0e0611d808b07620f4c471891311721c4448f893f07fa0d3c1c043d59ece299c53e864514a50f4e139866a8797106423e424187fa0902193c123011508ee1e5832703e208ec48e852d07a6240a1e5c3d5064e07c40f6823b0a56106427383e9055a13fc41f8833069a13e41e544ff8e32296a23ac0b51a950f5619381f1047623ec1ef84850a56139c7ba4327864e240c1f488951f0e2472193c24b07aa0c9c5c6883e864f0f541258b8d04760c9c49084f30c750f56193823b11f61214273890707be2e621e7c3df0c950c9e11d83c9064e0f3c48e852d07a70f7442384e7091a27b21e7c3c904962e3441f88af09f20f143f14327864e0f26287827115850c9e47d83df047621ec4fe84e710420ffc7678e951576259a120c34f1ce508ee1e7823b10a627ac482423b8116048c045824b07e214cc2ee846d057208ec5c58483048224441e98902848311b415c823b171607c40f684e70832090423a83e9069a0c9c27f82ad07950c9e273891511760ab44f742418116092c1f885330bba11b415c823b090607c423a83df07a908ee0f881ed09ce022c11d8f5b0482244448188b7055a0fa41a585050796105c2328934848311b412583f10a66177424181f103da106419383e91d4e0fa42738909115e0ab412043278832139c47c88ab107623ec4738505061e0f7c1a782a90792370432d861f064d11ee0268c4487ab139c47c88d51156241c27f8cca864f0c9c41743cf8cfe22541e78f6704960f54429847b085a3d9c5c685f487ab3d9c273824b144a28f442983d514590f3e0458123112a139c1258b8b079e166442783dd1dc5213e51d8a230c8b0f7c1ea45999716290451583d3855a0fa45ec43cf8496225423a83cf171a23e21e7c5a91716035c273824b0c8a25b41e98f3104aa0f7c1e743d387fa0d3c27388d507be0f4c2b086b90b323b9c4274645869e16a406b824b171a191223acb8b112a23ec1f484748c8b21f455b8e310c8a162450545ef9f0617ba4b6c3dd07a9220679c81a28cff1d4433f485387be0fa4516475187be0fa447d46bb85522a1a340c273062119fe44a843d0a0e19fc21685071e86143427884e7049617d45c68a37061e10942f780d70d0119fe2838f4308f628b22facef3147111ee7c48a4288eb3e2c47d443d894e0daa216c34d1e0510761f982ca87ab0ff4216408b81161074491841d011624bc1f2841d0bea0f5424381f109aa07b435d808b1e7e19fc27289190ea224342798cbd0a2e0d3c29586910d1e190c33889911c56388423d847508790f561f283d48cff0e3c33f47518a56226424489808beb1aec045841d13e628bc35d808b083a092c2fa83d50a6e0f6c52f8a3f09e60e3c28b86910d1e19c471586b106e6297412a851115850f5651786bb0116107412583d509122264440888b00ea13cc1c789e687ab28bc35d84e50a56022c20e824b154628fc1ea8a4e8cff0ea43a845f5945e1aec045841d0cfe25cc1ed89e314be17d451f467f945e1aec295808b083a092c4b6848910a62264440888b07f20e3c1a7867f1c4925b6272840315461acc51f8a4f13b63c944b649f383e227ca517ce45145d2a8e2728b86945f1aec045841d13e7210c7a683e515511aee20e808b154514fe042853e8c77252c3f145f5871e17d2212c52b07be3cf2211c423084910b61a7842d1a32158412a86bb07a5022e0458f4f0c75022e04589270c76022c420890b09ee28ba31dc08b13e50e0627e80b50b3218ec1c049e7869e145c33fc6910d1e190c715867f07a5252e242814d13cd0f1620c84851dc1022e1e2808b1eb90f164a583db0a5a2fc4273824b1a5a211c246842d0ac20f6c2968821116e24441e28b9701ae3cbc49e4d2d92962fc471b8f1b090a139c71d848507b6139c69689149c770f6c5cc4e3792962fc42738e371e8222b271bc48507b614b4273882099732ab4475494b9972153c5f884e7011620fc7b083e5091a252a65cccb91c8a248265ccbf1011620fc7b083e514b52fc65f8808b09ce24ec7a0891297e3022c48f4b9b890a279a55bc14d1029161e2c38602913f1234242889e955313942958489104222ca551c08b1261296e24684e71eb620844574a4d97f62d72519ccb91f09260e4c1851c945f121478689e693e7022c49449ef8a0a0f2a4f6c821116d25ae7ad839b07c625aa4f5c849123e1c6449d487b891a121443d49e78a2e260e71b8a0a92d7139c325481797f62ada120c5051f01022e120808b083a248a120c08b0482) (ReplayFast.packedGroup 6 0x274242fc8e31252233c12c89eb0c0238ac1b98912909f13942478ed0901f096413d45bf892227e2192c34107c63dc419284c30b7d1d4e6dd8a891aed19fe6df8dc7032a33722b9c5731b7a334c0cc8d7e8cbf124425b45738ae6064c0cd8cce8ae733140ca8d788a7f275442f41e9832e00b44de818482ff075c0bf410b8246093c088849109da042c1f9854d03d207ac759802c83d313b4248824f07e6153409c804b032e00b4039c1c900e60654006410b849e1244276810b1329057e09e818e8217093c0888491021607ac0dc81cb1349042e0f483d9021610ec2488bbb13962e2c5dd83c110f6057c79b892915021d4c19f867e82bf19bc34c85631402125c4ee89fc821715cc0f480fd02160f64078828f050e2e2c29f827902bd14fe4278e191d72203c32f415f8c7e06fc1e0815f03f635b46df8d170a7e37620afc1c1018a31bc6b68daf1b7e345c6ec8d4b018e057a2b9c0fd07b2093c08889ef011606440f5829104aa073451883c10ae61d16494886f0e8915ce1e08573134731bc6d78dc702ee1fba2b9cc6f1ada36bc66e8dc71be615cc01f807702ee016408d83351d39203e272814b03aa0abc40781831c69197e32f89a2941733746fb83211bc518fe00d863e8ca7290c1878a5283d3093c088849109da27cc329854d0782081409c8185109e066c0f48196940312dc19f840d11222fba4fec891176d27765a183f71e6a2eda43dcb8b177621ea4ccc65f13320e7c4d1465f8736197a329ca310222194c248824f13e62eec1ec8b8b10f722845ca887a8ca71244088824f13e60f64329892911222eec5cc46539776277479b8905123e194c47a49f9802e007c72649f383d606f24f7ce630455278e14280e2939721dc42789cb1c311d164098745105927767b78b9893ab275442e83f70c8927464488b98938f278c42449bd83922cc24cac54d078228c410241118222043c4ca49a5868e19624cac24f092213b42a685d381c60a14016411189da12442e9811093030fcc7aa415586a23d52088c4ed137a05542488111077e0fcc132896d89b21532088c15507e626f408883bf052d219e7918a4307f229620aac15512da219a447c5af0ae626544c0486f98de371c0bb8dae90cf14cc24884ed0496192c04545d3821a271a0aac155137a124427685d3058a135c086864a905f223c24c888c8fe709644f5453f846214fa3a1c9dd114518de13d8e2c82ab05542e9c0330ba601a20aac63702aa1a7c3a144099eca219a0aac9bd08be055431b8409092226f4162810f09ae13b43f984b7021a17e23f9c10d13a110260ea84ad038628c416b83b7081229bc41783f7134910262bc84090d3621bc2b58e471c121fcc70846378ba621dc31b8b8b11423d2c49f49ed84b209f24f5c84904f61fb20aac5d3137a12440aa49e989ca272e1578489176d20be34f882f04b2381a4cbcdd91bf615546fe442d885a3be451645d384a2124427689c71462117c02f85d293033aa4493487b91ee29a451e8a7310f629f23f9c2a70fe51d16411887b1011174e34f89810e861d144cb857908121a6c2aa85d2932f3adc49d499597560fdc4b9c49912351d164ca874512e616ba4cac7450b5e2d0c12c83f71189260649589951302265a4b6c533092213b412585fb12d9082627982090cdd25b64b681e7096d25b6125810f13a1209e4048341104d21b64368d1a928309644a047f9804e01423f9c9cb04b225b23f8c7f90fe21fca31dc63b187e2bb46b849939e8e3d1232fc3a5132518de31b865e93cf087404c84e293c7233c0c1893a93bb29f40c189c493af096474849d393a62d0a4e8c9d10a99274e4e98b4713ab218424c886293a73e3443549bd937a188a427c3811c3118ee31d884e937b10ec4de47f984b6097c3fc49d183a200b24e5c9d71395265e53e8a1d1ece265c51e49c78c9608bc07149c187ca0d0420649bd84a21244276810f137606d4095864b039200b24ddc04b0a9926961fc8a4290df2f8c437499b845e1fbc6d78d8902ea31ba204c579168615cc34c82590ac626941f2899b081126e61a384b6934b26ec4db499b8a5213cc2b982591e260d04243899a933b270424c89bc932f121c2748341065121ee2438f728c7705e40b98c4a8c3f18ec30f487790f621dc4e947459252247c1fb8744932b241c15388f6930314744908b53120d25ce12c88c692db265c1fe89949287096412d8942873325b44e689d5073227a24b6c9c7073e0e6c4e5487b943a28f41cc8a7290ef0e7c1cd8a0e90db21b46a8472984ae1ca2437ca2107fa28a2436c0c718f11d667c7875907fa1d3a3aecba317c11d5e3ae83f50ead213e6d08aed18b50a760fc829c815f00e4057482f934a26c44dc8e89133920861f885dc8e9b024404984e28e8b1d143a6864511ea2414744891e8e9b23dc4908e89120d1d164948b43125519fe1fb8a2d14120d0433f474391b6234c46c88d507ee3a2239ac82702c229b2396c4f514a11bde28c85791e291bd612c85ae8cff0a9c1cc8e0e8c970fc42a6464597822c7230fc61f13a918ee31d83890c760e8c397423b84760e241d1874c8c7727441cb872c84771d141cb8a1e83eb08ec0fa83a10716280a30fc9dd07161cd22fac8f30b530e4c48844ff91ee0e4c48a43d5873e0eac3a143c9879221bc1d586f687930e4c1cb86f48703))) (q (q (ReplayFast.packedGroup 6 0x322a39bc953137e095c4c2472992a6096c12c89468e37054c394873682a7054c38d4ad596b22d5c1908ad4966330640648c28963b2c740cc8193196d2c7665881951a612c0e3798771013e20ea415c82b1a3d2bb65758d25063232a2575c3210626329a572c3bb1785290e5218bf695672f941728ab295c700c40584ac780760b02561c4eb169d2ade2758b8e947f0e0c2a184151459181e03e8606945b28fc27584ef145a0e141c78904945b13ac516838912512ace15c8bdc955713ac1178aaa95530afc1de8bde93bf0ae457242bf806a0afa003c441000e003e00782cc8e2f10441a3415382a61c5a4d3ced30f1d250612d894092e3269c4b8825713bd0dfe1a7837e954702d44544a8987ca23b2212c48708490d6e1a5838906b52a061f88a5a8d070fbc1d7868287a30c3c2438ac707a129f60cc819519e129be0638d0e94db29b45378c0903263032537c195033230f2536cc0b1876066c62a41f9803e00740fc4a678926177252ec52b090e0fb42014a5b8a6215320ddc067037506ae27681aa94b30ab438a4a53855a2412528c4eb09de0ef2521c2e917cd28fe27584ef147e23e2520c07d00f62e9251fcb55121528be3f28923029a21020d5c1ab02ad28b627788fc808f011c4ca476589321d92515c0d911d528a620b89548ec713ac4894759890a39da1ccc4f907310afe27684ef057d1d5e3ac87570ec5283e2818c04941713bc12886209403053459649e7843a279c05f49fd98860bac6c645df802e177a4fcc14b1c7127c61778dcc888b0a9c1f4848b1761081e0b0820683bb13b42e484950c45053e01f8041008a30ca099c07b026600a40c9817903ba11140a749ef87ee2c724f5c4f707ea39ba4eec3f101d1275e2a3854b03710d461f9835093ab13cc42a49b380720992119c25f03de08ca4c7c34f1365254e4f8898f04be254a2b8c33b0ae1223e2818161111d274e0a68930817322cc0a68832810f021c05c49d1810e037a2f2c5e503b9272e15e801d0151270e17d8f08937b009402849bb802a26ea11ac1ef046926ee00e82bc853b007c00e829c8b7b016c0c98e9e8023002c00885bc81c3124c070468b87ea1a2a4dbc3ef068a2e024dac5650c650d461a882648d6f14f435b49a989ca0fb45db4877883214942a888770855269627283ed172925462738950934700fc5de4145828a05c24cdc45b0bb5055606f815500a1266619c8ae2932b0ccc14c82cc85030a042a640bb823e02ea30bc62b0c2d25e603d8052802705d400945ed89fa17b41b948c187ca100a448c33f0cb1081e0f782068cf70fcc738462787c60e6c33d40138052004c313488f83de095c103487b890a197433886a710ef1d140a58181036921ae5a082c490d30cb457543cb890a0f2a3a2c4851f091cb62988b1e8e2b1214559453f8a5214fa003c041000d19f60ba8b028ccf0bbc01580508c6f1ff404545d589ce3bea2dfc3df07fd102601c8e6901550f4e283836b03a22a421e1c3e91e090e663338518855f345c63780c71a9508fe1f1867c834b096445f41559d6a15f20a9c2590e2904461f28aa282170f0c128810b092213b4117811101c6192a088c3c30222094411f83d302a206940a983f302a908fe1e18251034a04441f9849109da10ec4dd81bc834b117c085822f0786094424884ed169a042c11783c304a20644088849101e20fc411f82af081206940e081d5078212b42df839910ee38644cc84f313ad0abe12883d2847f0fc41e0810b07b208bc1e182510222124431b823f0372071c2ea82af1c321d122eac3c110ee268a157c3c1045e2eec2ea82af090e2eda2eacdf319ba0c646f1423f878608fc08583f1078208bc0c8811101e206940e084ad146216fe6df8df31b5e33746378dfd026a11e42ea423f8c6e0f0c1f883c1021608bc1288111092206ec0de82c5038e12d426f85bf047e3864505423f8e5a095407e823e8e5b0fc4447463787860444248843b04a206340dd45bf878221dc4cd45a1884216fa2adc02101ca3d22204c1b9039626e21e9c4910ab50f3e280872c8787117c2768491021610241e187fd1e6e18dc49f43c3879e13fc276849102160f3c20487fd07860f4c2d04863861e1f8a42fc183033d0f4e2bc869b0ad60f4a2d0c5a1105f15e43fdc2590ccd0f0e417848f09ca237c46c83c30be90f4e4f683d288130f3c204893f1e7624aa204c08b0216217c4c983ce87a7173c3fd43cf88be13b424884090ffa0f3c450853f07a624fa427c04d05ed0f4e27283d317290f3e085840909da12443fe83cf1e6e18de47188cf04b2247c49b893b061e3aaa1e7c10b081213b424887fd079e19bc34d856b0d1e38ac427863709ca123c5cc83df1189213e272848f17320f7c46c43cf89e6139441783cf0b431394431885d0b422182417c4e510d2219443585a1890e0f0a039c19700e604e21e7c2590b423dbc75783ce8ffb14cc125864a8fe71f7c15387dc8c030fa44604409881224fc04588a10a7e13944bc8b948a7f14bc29589c28813117c045810b0812238c46782590fe61804715893712763adc44d44098116042c204882f09ca278472f44098a7e10244e947fb89ca1ffc3fe87fb09120f0a417c66f0d3615ac3478e2b105e18de12c8636905f13944278891136e26a41e189b48a7f13944e9853f04b2168441783f707be) (ReplayFast.packedGroup 6 0x14c64b825d000a10fc2504005980e07143e381cf195e071c64d80491952002c65282e900a6325c0ea80050662016c64f80070a46197c237400b809232a44cd8164800b073c65781c5009232a40e38c9b00b6073465087c7180e0b7c0298c9700aa00140b48ca4800b0b7c19887c7180e001421f8b71023a04ec6038011004600ac0108ca30562056a002c00b000901560e28049195205a465281591946301c0e28c9f0f8e073c65781c719360b7c0298c97009232a4198803f052a01545b88215192602ec76a8ecd05990156603803f002210fc2d180bf1daa02ec6494049838e326c0e78caf038a1f1c603807905be014c64b8055193e0c041858307194a32ac6518b47009101560e38c9b039a328416f87c7180e00440b581870af6178402a81e3193e09e477480bd0fa9061e02d87c7180e00fc229857682d7073c657833b01130c046524053805205e402985830bce077a03cc0790406329203ccca7038e326c0e78caf00f20cec0e68ca1038a1f1c603803f0112061c64b4159980e05e464b808982761b8203ccc0719460b9404481c7193607140ea807916e2176464b4079980e328c172802b0112073c657833b038e326c02d81cd194207140ac8179192e327c03c804882b31f1c603811d895e268a044c1cf038e073465081c502d6329c6578c9b00b6075460384790532022440382e519461b8464b81b303261f42044c43f06761f1c603803f002205e464b86e119460b941678ed5017e3b5c08e8c92800b1f1c60382450046001401580290b46328c64b8613087604ec2f3808902b1002e1968c0705d21f1c2bd85850c1611dc00541c58e4e32a40e2832b194d071664e849f194e32740e2833719361c9c6548acb180e00fc1e382d319390f1e23c805b14890cde0df8c9c85a7070c5a6424585d20b420e2c679095a32bc0e08c99088e329421f81c5194e0c4c7218ca2838b0c0417f8ca315d632a20b4c2ff02cb2bac65140bb959607340e381cf1942326c657811d00b62d3a001c1770f8e00442bf8edd00aa000c3ea81fb0189012619d8cab0f8e0bac0248c9b00b6001c64c89850ae1001e65582eb039a2dc4650821519261f541bc811d000d01263e38049038e261464c404985d615c459940438536254a008c049194a0fec6568011193207340088c9902d232840248ca50102010c649816501763b240088c99023e01042b685e282cb004464c81c1193a1f1c0fd80431926047c00d847302e100460088c9d009232940e28caf088e01246528043192602040df81c31936328410081650175071600881c5193900460088c068013111c4c2800880231f1c00881b780ba329a008c0431926047c64f8049194a0df404084411dde1f540fd820119420a1458740098012004416941698f8e070464e40498086324c0c58043192601240db8c99040232846038169168210fc0e181c9193a326c3e38177137d06de22d8b4082d32d040b48ca9066211546574169803a17f205bcca10392326a024c01d05aa010c05b8e570b02301c0248c99038232741808ca902d21f1c333899b1945012660380b71cae16042d287cb05be000c0db8c9d00e201220dbc04306060c0417f87d5159e32a2001c17712f2000c0b140b78086324c05b818b823e32b205bc0431926020405b8c0702d30c0c3ea40498086324c020801d0382070c0df8c991942326c08e805b00923b5c56585fd195105962e3816880933b740db8168808700740b28b55009232bc0e78c990086072c64d81c5193a261430483c68087012465781cf1932010c04a8c95038a32743e38b8100b23b741fd8ed682cb01246578099012e2b44566844e80932e0404a8c9500b2026404b8ad1159a2cfc64e81c1031601240b284511949059664c804306761d9c56586788093062c2e18b3f193a070464c8043012a32540e18ca1037e326c1188135012e09145c08059066e1d9c5a08ca5088e059460380490e492d0600e82dc8317025464a8b3f193a070c65081bf193608c40e08c99026a3b640c58479194d2cfe59f8c991682327a59fc985003a2cfc198833b195217f46524b3f8f8e301c5c08095192a016400e8b3f194a111c3048166967f0b7416a843f05be2cfa5c0c095192a046c6564b5585ba32925a9c0bf19252d3e1988ed6969b114c650497982ee25e25a3cb47193212d44c28c9c968f00ac14a833b05c610fc16786150b0a0e0c0e08c9d00f601443ea8b41842a030a599c1c719312b3e3338ca2959701f46034949895632ba3e3c07b180d1c9e25a8c9c866f0cdc6534679896a32a22f1c1c7193511ce21f81c71936073c6578041129211cc250c4a10aaa32b22ecc1b3032605e43e341df8326077a2b6c05b1dad12be08e8c9f042a324a24fc4ad195d002e005834287f70ce465642d180fa014a12ec49f193204ec03f856d0c4a19e476a8473067601141748343001610fc0e38c9b039a2524650811d192605c410a8c9e80170ba419d85a305a2002c1fd8cac830f11e402d81870326176476c84af0bc61d9c393825d03c126fe02d8b32930b05dc603449f980e127603f817705d215c2229c1211959002e005807f065a01140c48477095e0d0c229849d093e111c64c8cad0aaa0734650445387ca0a6414a8acb159e121c72e444f88a6113a4a9c2ff0b15251e4a38c8105d2383a4a3c2e105ca)) (q (ReplayFast.packedGroup 6 0x189a23ac25f03de17b2239c1ef0d0d11561d882ca81330ec405f808d013229ea229cad71d5a0b2a227c3e101b217ba222c3e90d0911061f48f7686bf13945db431d882e283a17cc4ed161908461cb847481ef03dc10883d31275084617c80f7093a23cc108844111c21054488839309560dac1b7850f04aa2fca17cc0f7157624d424e88f307061c3c18e89030762244449d82c9042238a434b852706be1fac117804d05f20f0e1898c6a86bf0c7448183b112761c3c07b8911157624d424e88f3059213dc1c1845316550c76387838301ee2aec49a849d11e60a9c48883c3059218bc293884f0fd503de3878b8b093a23cc22a847701ee240c005878b07da0c74250893a863b2e2c22a847701ee240c005849d08e623ca07bc93d093a23cc1d080f712761114227810b125d03de24e88f307420fa415384e91716115449e847709d61ff43c5809f06be1a543148633122239ec2b380f7063a353448e4477892211dc497893b093a23cc232891d126a0f7c2574455919a1154470851b0981160e2498e588a370fb477b44c188aa2384108893b1716127447984a188d2119449784af1269115622a84a0895f139c20b848b1caa2ab2250c935094224ec49a8b8b08d21274479892f09ce105c2458aad0a4a10041ef891c894324f424e88f30a2a0eac337844f0d22042c32e892f093f105c55644738756113a22ac49d08aa119449d4455927a096447983ab1591113e3c5893d09e62e2c1f68429127a08444708473119a244422a870e8883127447983ef120624741cf82a716ba157c34c8e95126a2aec2274211893a23cc250821107de240c1cf84408423084424e85f48423048c108878b094224f45c5847709ca19bc767849e8943128424e88f3157624d427a83ef120624741cf82a70ced128624e847711e62aec49a8aaf116e128438783ab12220b6c06182c91cf112862988413094e294430d84b6893f0fb41ff8f6f09163964276892e88ef12744798491092624bc42382a9093e11dc348865d0c59127e24e88f3092224bc1548547157624d420b8aad0cc6154c24f8415067e24441c98e1c893f1244497849d11e62aec49a8417155a149434b83831d29127624f893d08da24ec25085250d2e19bc1c1849c8943119c49a846b125e105c24e83af1cca240a24fc46d1276127448884f7075e240c1c18abb126a11ac49784170a2e1a4432e8e64893b11b449d8345082a0fbc1f8849f12061e2c48e893d157624d427a849c893f11b41a28415123a0fc43c583ef120624ec279849d8a361c3a23bc93d09e616a428b44738a66124c1248441120602ce27780b2888324f433786910c560fa42208ea284231e2c2998ea50422233406c891c88ab1fec7144453809a1faa220c2a7055a1104479444f8cde24f2220c46b125d10a67b78f12881711b4479840b08d224ba205c91108ca24d4164841705522ab433185530fd61c3c1fdc395109d0f561cf8444816f02dc70940bb849a02ea0d1c06107da38cc0d143c787760d141de437b86f60e4c1ea437b86f60e5c1d189f486f71ce41c4873a86771d744ff89f70e8e0e54510433786d2399a157c413068d08761578b1d1969082e0b080b50415086e10d81cd04390cd620b8e64866313e4195c4e51e010b4e3fd866e85a30ea433742cf84b20dca166cc7f062a31f2158ca851aa50abe02f8b1d1a5e066c69f42a380be06543a9425d85460b52119c2ad11cd05260a48233054e2012119c2ad029108863c48901013e1c32038c60d0afa0b3403880508433095c12f89ce841309141968b1084030ffc260842881d3023c07441e385460b620efc943129d07161fb840a836f219c539418b87363c4a0c3c881085505ae242895082d324643f1883f16ee246a04ace630d56099c04a81c70441059e2608e3882cb13dc48440a9803a0064054416391f6027c3c1415396ca054c1d183a9144105662a4829082a72d945248b65073a289209acd491a2a031c63640bd817a1d843a583850ea90476157811d19ce0334616411d8196032460e40bd817a392c3a340bd87362e8205dc1eb052102de4a382ef1909022624a82c480f3090c11e80d70f91015612f81ef016a0e5c1044053830608ca024c38900230d2c15683e906b1002e125853309de1882004c4df09a20862003c32f024215da002c1530e36096c12f871c8007002c0038ca9009207140028c99180e05dc3e38003194600ac17781b71345000e0248009194a071460387c7007e0a6c00181b71dad000e0048ca505aa301c0e28005193205dc0038ca90afe00446518009194a0b7c17e8002802300ac17782d0800f12ac0298009194a0dec6538caf000e2d340e48c9b08f2001464c8049038a301c0bb85cb1d85001e653805d009207140028c99180e05dc3e38011137e001c05b401180123294029837a800f01240e280051932301c0bb87c70022001c0b3405380120222024ccad066a329a011c45505b50026004800b802202fc0c58c928013004405f800b195225240e280051932324c3e3833b1d9a0022005c1c5000a3264603849d195e002c0e58c9a8017001464c8c07038a1274657800b03a23282005c005193204d402d832d180e07140bb87c7007e00442298ed71dba058c003c20116a500160e287c7180e073c0e381cd195e326c650804919520cc40058ca505d2) (ReplayFast.packedGroup 6 0x1de607689a88edb14c428147218f021dec37184c10ef11986299898e87370e6c3b641678972059a29ac38f12a1092602c8248864b14ac330420189ce08020e2c3db0389062e1f1818a85470a9c192420985d208220b5c52b02d5059e29a816683ab075415143d187be0f4238fc6f316721bf21d1c71f07120e8c390471f8e3e0e5c4d049ef892602ca3cec3ed0f3927ae29f8f4a939f0f8419847b387da0f7c3d947b987da1ee24e4c25f118526fe1d789b3042126f61f4890093670304756835314f5113e1a783fd089d256e27784930a661ff44c7470f997a1c3a39bc24d0926256c07047298e521cda4d4c0f711ae230c41e8b3911591ffe297852b0ffd25ee24c80f692cf25ec1cd8966934f12442768e7092cb0f941f48964933f08ac1484555867a15523dcc3e50f711dfe1f483ed0efd266e3858397121916560f785949313256c0da472d8e5a042a438c48f090e21c24c2c3df11d51fc63f887ee8ab313cc2ac44c389860d624b0c4f709ea243a26fc1c712c109d613a8e408437134426f8aef043525860e081b480e701cc016495d890e03da3dbc3e507da1eda4adc5c5037124d6299893492b3096468c494f890e0c3c73f494d89162302387c70f14ad01ce025807292830fcc26e80a5059522460da8033037121364d982ca8f471e8c381839711f11e8e1c483a30e0911de1fc84768347123c0d147938a523a5a395c5290a5629da1b9c3ed0f250b4e1f683df0f4508d647a82d311520dcc4a9866f0d22132c39588bf04be28ac11a472b8f221b9402a87a086e722a4169867b14261ea427c8f5b09160fb419542d385a61cac4a782570cde1a3c715884d06e622fa426c95d12b619bc3478e2b0d2213cc7ad8959130a0fdc4f785d51cde125c448884c86e723b41b988e890ef121443b472b82460b4a333c18101c10b4e45488bf04ae0b4c395805513910b4e4a982d284af19ec47b421984ae253412b82191311095e3338257128225820a3c147031d266627389548cf70f4c4704595830616521ebc4ef0cf508e6187834f01b208e41eb498f8a06022a07ac0f507ad1d160c18744930b256c1ed89589307122c477497f8cb6136c3a24979830619223d2c3ed07ca1e92403c14d11dd20166af8d570626357208ac115100a0c541898cd4900b377c1908cd8859b0b3459783130642304208accdb1be20c646f040ef81de0452401c805100e1c9c401496b854a0a5a4a9c8f50e020e5c474495187b627aa4a7cf6311d925264c180f683f307e412e467989ba138433c494786e211ba134c2690cd524f627b832a927719a45074935858603b2493c9271ab924be04f8700924f148c6a3491d8296388a088c48f022109f612b827c8edb0fa4156876d097612f45328b5e922307cc53f48b7874622da481c1cb03920db22f1c5e3165923ce5bb814d03ae178e2f1866491c32aec2374727861e1c9a466c30f1ef21c9a45bc1f317d9227e15b8ad304c51a1e4fd82ad142100467328bfb00211a163438684859b0b346074897849a0be2440c487140d21a60b98aa090bf3144621817318c1211e72b88688ff7340460d817519e11fde1da8e8e8fd70b0c03447d587162c2a3e8c97f1a191f2e613817318491f260ba8d348f8f29b42b980cb04391e7e75d857b12f11e2e12881b48b7f14b42df476d891625aa3b3c48b14511d76245832a8eb30da4057474b8a1209823a3c345096d1d061f784148e7705e4629473989ea13e43fb42f7882e0bda14bc3f3052d1cce1f5809f06b500de277874d06ca00da393c7150d431a841e547199ea21c6448b435587de0d522f1c5690bc510be0c98cc28493015c02e8cc0847b092411e415387de0a5a05ec15301790ac654282b119760c846ad42f78a4a149c29e842f05ee05d422640338066056a392c3e50ed91c765378c648e370ddc043463185d218c238cc92b07fa242a387ca4714d5091e123823c8dc31fbc357c14d10951a561f683e90f3d1a2e53e80028d0f264c50683910e81061e24681d7029a061a342c9930eaa280c1d38a488c2f227c44b848914e90bd61c38e6b0c2e0bd233cc25d08b919de27387588ccf25044cf440b8916102a32fc177029118b660f80cb19d1189e4d389068c43121c4d4461382c61c1a306c7110f1a027c48246099c56226a1b9c25f06e511164338a6883e7122c222409583e602522fac3e31dd517be27e8ec48bdb142c06145e38912217a2f0c3df131d03b621380ec88ab0fbc22a41e3899a078a0d3c1a71d1901ce75980728bb301dc4de40e183d603822e5c37513310f3e28a83ce8b53124c2d440e981f203a2192c4e90649156e125855a8b8f0f7438c4431891610c2120c4fd0481170e1378ebe879f13cc1e745a9849a27ca0fac37b03e916962428a3285430a6c15082628b47139448f4037806e394a043c117010d155609085551cc102de05b894705d60b9c1718c7e816f02dc2d182f105da320a2d1ce0b05e631ea05bc0b71c19159e58a8de888470fbc1d8841483c7134426f84d703c5029605380a50845102e27283ff1e26162425d8aac85a327b439982d081ef03dc493840b127624441c784f70a2e1a642b1868b1239146e5eb851c8a0b1abc70f45038926282a260c25708e5128628282c9082e058422642078a06081a24ec4a316f511d605a847482fb05840be447789ee))))) (q (q (q (ReplayFast.packedGroup 6 0x28f238fc99d1389077e4b881df04be250c4c5471d85520a9c51a46f989ce368a2f8c52d0a5e26c2222c5f114bd06de43381b7088a0fd452a46e989220b12373c71d1a89178621d846e887b178421e444d889a1b9c17882f31b951b9e63082ed18b911362268c62871f0e3c41646e595da20ac68e46e3982a05cc60b46a19abe1f0c61a468d818e34a2342c3f3057117f62fe845c8ae305d42b846839de20672336c49108420b122bac57518950e9e3428993074d190e1f78e588c3f36bc0658d3686a32cdc1a845e18bc231441788db28bc30bcc1768c4c8aeb36a41748dac88e7145c2ba84728ba317445828c4502ee35fa2e8cda50e7635d22e7cc451b2a0ba46c745ab9b2e374c0bc8c8e8acf159c0bb87d08acf34140638d3c89830ae405b444d93e2374221ecc531b6a0bbc6dc43a98d422cb20f2c1e503b20b840ed43738ace0dcc5908c6c874f0ea41d3838d0ea90ea63b0839514910e661be8dee871f0c3c411435186a2378a068c04d01a10e26263862886e72c4c1708c6686a331bc1728dea85eb0a9c17a4349854e0b2417a427d85a609f41ef83ed0f6a1eac5e887b086631e741b983ed0f2a2f443cc42b587be1c1a114c3ed045109fe1f683df0ee509f61ef8164840314643488ecf0cba0802120c389122108d620d8499141d08b62a5854910d508a61ef878283e70f943d6417d8d3e0caa024c0f7009205f437d4049809205f41cb88ac82fb05f43d1804882fb07cc0be84f909ca146476787071ede16fa0f9c049075614544a989b703e5082e37383890dd105f60be820b09f2139428c844d0d2108461c98704841f1ba41c986e4841701241d5839702fa1454105846b12a5082e295890d090a1e044e7890883e73d3c024417d80921454114817d0f4613e428a81f304fa1c2a0f9c5190d22190c1c18855054a0a5c75687050e0e178418783771a8d05f602487a300920eac0be8251070613bc0f984951e9e2a044ad820b04320e62105c2b50d06083c05384dd06a2054404441f380920eac28a8f4f12b626dc11a417d8a2a01240be820b0c3e145411481f309de1db41618277000a2eca105c0490a2a256c30f41f38e620e3c397417d8092145430f804907520e5c28a817d13b20fcc12889b70e5905f60f989a100920eac1cb84f90a2a08d40be804907520e5c4ec41f38092145430f853300920ea41cb84ef058627620bec9db0a321a4429584e5083221544c882a502f9012607b81f30092229c28e869b0ad61f5c2e7883283e701240f9851d0d22139452e877683e7121c28a804903e608b421e827d12ca27d20f9c049041622cc28e869103e622aa105c515045a0124249851d0d32158c12889f30eda22c445d868d115d05f61a4820e8093082c02484f90a2e1a44272827f0422090422684f90a2e1a4419886970ba2139452e87710efa075c026817d08be1e22198c52b0f821dac244833107c21f8a120c7db11a61bfc02684f90a2e1a642d58ecb11ad084609684f90a2e1a4428a822d09ca0904108844d94ba1b8a108c4f90a2e1a442728a5d0a2a0ef410887808483124427684f90a2e1a3c2f4869109ca0fbc3368a5d0e41082e28a8049045a090427684910ffa10f4235845f09f2145c34785e90d2e14f42e886910996082c412844d03ae2ce438f88bf119601340be444d889a1be443084c11105113620d8161111e113442b82c910b52096120804909da12443fe8515045a10f422f820b09f2145c34884cb0f822ce43ec477b8382073c25b420b89f2145c34785e90d22132c3ed86ff117a26a446f81ef041510f627680e30585090627c85170d22132c024849109da090431b843d0e3e1244276863709f2145c34884cb0a2a11ac4d483bf0ef51e5e0e081cf13711de623583be887b14ac24389e11e9509fe235804884fb09440c5c3f30315090628a804904820f64295848710490906128818b88d61cb2024c4f909ca145c348818b131e062c02484f90a2e1a6c2b587e70482173c421424189f2145c3478635121a124c128870b123209047be893312462a04264843c831701240c5827d090a14ac3bf8f4a84fb13e428b86910cba2cb4242852b09de04b41f7827d1e4e2dac7a583e10ef209fc399c6ef029a1bca13fc4f90a2e1a6c2b5873304fd1de641e894b0fc11cce27c85170d3216ac05a80d302f21f8a13ec4f90a2e14ac242869b0ad61a3c2f487211e960f8413e88c48317012427c85170d1e17a434884cb0ef21e5c0c5883701da1cca41bc5170d2e14541168251092626fc1e381e71d1621da0c5c4f90a2e1a443cb84850a5614541dd877b0e12062c381479783e623e23bdc515045a08423bcc4f90a2e1a44024868f0bd2132c28a822d0256015407687790e671c7c260883512961f6202ac251092627ca024c8dd09f2145c348804911ae18ac02a877b0dfe1ccc46a405589f2145c348865d106e13bc3cb83ef1e4e13e428b88d70d1e17a434b853d12a2234c3ed86ff117a128402a847311be2a2c472479780921e5c24289f58a563d2a024c4f90a2e1a4432e8049106d26fe55b8bc5058520de46e8b2d0fb6053441b404989f2145411689bf11ba124c12885170d2218ac4f988d7009223524f9c0e3016526fe46e84f90a5612144f0832a84130a5410449a183de22f24c7ca5d0f0d0846061821092a3145411489bf0dfd) (q (ReplayFast.packedGroup 6 0x84499848b036b2e2c0da41978d06065a0dacbcd065505f6156851a81bb04e406e80f70af21a44338865d0d2e093424981eb01c221dc0c084990c92166418788eb08ce246a06ec139004205f40da80f70a06037448c41b580421e1c31080f682fb008447f817d124611dc486417d8246008447f83e90af21a4431585b906b6243209cc02102fa04e43b087ef0d5e06d449583e5041f059c3ca832a836b048c0da41bb965a03da0dac02102fa04e43f786af02ce212c3b084e50f1e0fb472a86a70d7624e423388f6827305f409c81bb091a15e4348852909ca07cc0da41bb824606ea0f9c5790d22197450080f6837705f409c85790d2214a40dd41398af23b3c29484e5091604e44c688408273048c09c417d804224cc01081f3112a048c0be892283e7008442184f30a52123c783832a83d3241c1cd892a837708a42ea4139891604e20dac8c10fc904e613f835e8267093c4cf409587d20e7c15381388043117c0108275022100863b9811104ea008423584ff08d600844ae872906bd008623583cf0a2e1a642b181e900421ef404a8b8b0656121c18f840d14e102561e785170d32158c0da87bd0d2e149c78e8a791436387c538402183d204cc23584910042044428a81bb03e60b1404a84d7016507ce4ae82a50a7e0f3c28b86970a4e26943d486ed0edd06ee0f4813307de13b479388a1079e145c34b853d08d62e2c0dd832a812b08bc04a41e983d20f3c28b86970a7a11ac4ae835f10561ee43db83ed17a207ca0f4c13303d2008423584ed07de3c9c4ae835f079e145c34b853d07da0f3c10780f70f021e2424c8bd10b5e09643c8420f86621e6a0f4c46b079e145c34b853d1ede0d7c0ddc27d0f6506d652589c1140904e627281390d22145c25c86dc827318ac26141338efe25747ad8961065500f65838587188100862358111155e1454085803d03d600844c981b5007a0fbc035802109da124410783c900c204e430d403d8a2a042c0da803d0042264c0108111036a0e0c0dd83c9041e018424783ed0a7e0fbc27684e5092204cc0f48b35012a0a9420a833f065106ee1f78e63013629ec4268c88836b14540fa8021822206ec0da8020837706ec28a810a837700840f58021022206d40108491022213b410b81bb04360f641b0421b9ede27aa10bc49109da0a0c1448b8b005a15341ec842909e61eba0ddc2670d56398c0e38bf5042d06d62568b7a8043117c010413389da07a42a640898a22071c0e58679028d008628a802103760084044803d824e125412681bd09da190c26b803c811304445578089024d0256374821b04590226248802107de13b455f8f6f079e14fc114832a804300840888515155e042a01ec63d0111008609385150f42124433684ed058a135c010824d036a39640e58411096d008633684ed02220b142688421012a063c0568021002a01b409940218cda02b4162841f084201ac01e8020812b02542e1466d8a2a19b43d0c24f06f519b6248866d1536102473482bb022212442768133031e170e2e18abe826709e428a83bd026515ce1458b1e826715cc5818d0d184233f40998d088e530fb4107c20f07560e5c3d0466d849a18f40de45c393ba398a0ddc24f031505f61f2835e82231ca42e181bb02fa14540c5824b04a2229441988b1115a14bc08845c38376012428a866d01c2170c3df417d837601240be849509da1dcc72d810f0b5105f60dd804902fa093c28a818a82fb1ca40dd808b09f23dbc5c8817c8ee714543df4729837614541bd824f009119b622f851503760124127837b0d3e3dbc07b852b0ee50dee24884ed15021efa0ddc66d037611ac1bd45358a2a14d2336c1bb0efe03dc24382f884333d6419541bb88d608640248515037603840f581c70a6b08ac31d41bb83761f943ee83410fc614d43f04219837619b47b7845f043213d478581e285f3139428e82f90d2119b627281bb1ede14743488f0b05f33d6c20141e39eb60caa0ddc46b07de01240f1824d092a0be426c84d7113e00b40e481ba83c7078c0248515092213b41f7822b06c3038c30d41e388be078a159c90901b21e020f1c2b307de145411580e3163e19b411686e902e222740f187c085670acc1b045139b1231bc0bc8dc686c301242488a9b06c23dbc114835f0e261fbc47b884b07561eaa1b0c72909560e92159c2b31536012428a822b01c61244276836105b2144c3e0c63b0f811ca625384b68a27051439485128f831f743e087e90ed61f8403082c919ad1ca60e783a584de0dba10cc8f1074a24920efc1df04320b24394482b9eb61e947a544c38986100a412c3ed1cd91efe235810a8f5f22847a546ed8f5e1bb43df82c9109d1f6e1c88f2c8fa312cc2b947c3895602da1b0c4dd058a0d844f24587960e313c0b98c5e833f067c2c3827a8f6b25fc59645eb880617ac44747738ee63d2a218c30f08611dce3b9832a8f63053437c47ad883221ec49d4767855a1d9a3d5c5d1038e15ca2cac4890b291cb639680ee8e3b289451b82c913f51a1e38e8686848b00a4122479d818e000a3ccc68b19dd1d8624587608f2b12ec37c444b882e112a3b9c4f509f2259a396c0350e591d8624788988eab139c514473b94320c3c504473187d23bd2158c6e5059a031c158421d843a031c536472f81820472396c06901dd1c8651c8a370932) (ReplayFast.packedGroup 6 0x1d041ad42cd882a010c1f881a705661d041ad8043059906f63a0841507e2010c14141a7808610541f88741037a107c0d382838efa24bc47341a7808606f41418741082a151c1f8854b034d107e166835b88760ae20d3c469095a0ae45b9815713122db40d386e4859b008c3e14283859a06f40a5841507b21d0448f890505060d341ad80f6859b06f4021841507e2152c2a3874112621e3448f890511ea0d3415382830b7621243f684ad087610842268989087a05dc4c382cc85071d0420a83f10c1906f60de828312621d0402181bd05061a1c24b891f0e4e03da141c043050623a402184ad082a008c141874107e2107c24b84c1039e13a627485d089830524401441f81863a3c09242838086008c3a084c0837b11a422f81cf008610541f8854b0a8e12b447a841f0c7a390c0de82830fda1e3442485d10b0e018417382eb1825107e20a8547008623d4162841f0b1602da021c41507e2152c2a38043095a0b760e5898882df04740b74043882a1d041f882dd008601ac05682b308da07fe30686e4808710541f8863d0e8202b416e82b305be152c2a38405095a11ac0de846d008618341b68cf719e233ec67e8cff182a33e419c807b06ea07fc4ca42dd8e8211ac0f48467158e0b74186451189261e2a1e8c34f07a1087610e840d881a1e62254c0170c1d11ee05689970c4e345a20ecd8b1b92066c66f436d8fda274c4244267869e0ff413343638296037211ec1f104790d4e138836c854b139c47742838b9e27f417982e71881098e1ca847a8403042412941a5855e1c5c59a8350832f14642bc84f5142d05be31d86f082db06944694131942a287424c8a18814f05cc09840558c26144402a40a587e6107414b83530e59015621380a500aa037401d81e908ce0af202ac0a70a2a08bc02a80a5054a3c842458200814b029c1288493014a0fcc277896d04c5029e2138895014a029c07b852b02da0f7c212416d8402065c7a540a7884e2254052851508ce029c15284330a4a1a5c141851c814f0a5c1c18948814b04240b68613084e0294053836908ce0af44a0829b02de1172052c515084e184c052822f09de0fcc07184a8814b1294052416d8c260fcc213851502da099426c836301ba140c0ab436387e6099426c84ef045e05bc1e2416d88ce184c252842706c6029427783f30a2a08bc07185f9014e260416180690229029605380dd02ae07a40ad80a50cb205b42fe46138266012223bc4770fb918266358c71079a30da2fbca6312ea05844114445888a1c3c52745ef82ae11ac2e1c5f702ae042c0e48ebe8a6b13cc195427d87be09f21f1c38507f20f8c2f78f0f0d7107e60fc82d4801f1674305837d0672003c5a444458e1e1112274c4e90a6a170c0b9858706f2309a2e1cc4106f2309229acb0702f205dc5844527819a19f40658ce489d313a41bc8d310f9230aa121c0c115ae005400e82428a37342462c80c71a81067e0eb819e8a0b21b431680cd019230ba0d9c1c7038206ca27ccce11b1e066c6e744e98b0e35f226ec1cd039e3a02268c161016a3392262c50b04c10f1626983c48987048c05e41a38f4e21cc0eb81a286930d041a44421892a071c0e0898882a31254210815105890f461fa83d080971244276804b0c3512f628586d2897713a447344b989ce253223bc14d107111ce3528e870fb510a640084c5133110963f1814d107d1036001868b0336341a1f0c5291c5d02a605482a087930ec474743c589ba13844f3435b902e0d6a1c9c2a90a0a127a121c2bd052508fe1a5838714c1086e1a0823e81cb039412141ef83de2f9a0f4c01f17a504ce18f8515084e04cc10d83c482670c7c28a842703d20fcc1e281eb0a0604cc26c812303a219641a38307061609920f4c0dd02960f240f483930af10f26091831e878b055c06e43a5891a1ec21cfc22b01750e6e35386090cb50e4e34883618cba06ea18fc48b063d0d76785832a863f0acc0a58229041d0ace15980211e0e0084159831f12ba0d7c48684f7065614bc4998e451191085e1fe821686b70ab41ae433f890a03da198c061153d0ace159831f065209c419f83df0916059456d87b30662146424b8419062e193219fc32909160c7c159827101ee14ac195837112c10ca6114832886631ecc0b288548653122c0dac35f03690ace07b8b910452122c272832b097a13dc46189090566109218fc0dd009108062728201097612e44aa42898a5e1be2141c95307260eac382427f859621344e58264845b05dc116427d8a56253a133c52d0c3103d61f080f4847307ac39b422d865a18c210cc0f10c2507be1728bde81bb037455780dd03de145410c821b83d609bc0994219843600840f7808b1722225479082188437048c0f7c0dd155e03740f780e10a2a008410d822d0e4a08e40c683a509461ffc39c875c847300843f3822d83de07ac07081c70a69086e2538659068a09bc4a341ef81ba2abc0f7821b0fb208b43eb84f904aa1f84377839708e508b633580dc83df3d640f780f709ca14641e2869114ba1dc210dc26901b907be06e8aaf03dd085e1a783d083df008406e826910863c1c3c380f7116623240c181ef121a08e448c4197870625aa09ccac1175205e45ad40dd81ba04e401089330fde085c10d892b0736241c0f580e10a06071c0cb421b8246085e06e878f07da))) (q (q (ReplayFast.packedGroup 6 0x1c6399870a80df052c3da406d813e22aa031cf110571014642a80f6809f058400740478c3a012201cc5190d2219c407b8419090a2154024850f0a561bcc2ea8039092e011c240818306a61bf2023c0f710aa146434886f30a560c5c2ea40398832121418b847c804f156437a847f04aa1bf40c0823c804b1f840a6883c803b0fc4159401999e6342c0bc8c1c801f00946d3801d00320bec6d68dab062a332431e8b69053600d40318c4b05be003c681802700fa01442be859b01e22cec6b1808501460d5c0374025803200746d58313060236b200cc0391b5a007416a8019004a369c6d58b6716d20c640438cc8807336ac54980259e1200765b48b670072011c625801d152e36a41758daf08262be42fd8cc91dd20b7c07884b1096a0f5c1ad8024803b003c6818027007203c400e8dab1b520a64031806d00e233242cd80fb0142358a023c5751b5a011c03e8c4a808f36ac00e8da9132a18542c2808c807300746d48dab001e340c03180471b5a312c2ba802700fa00e2023c0470186049c209804716ce2da403b401d803a049c027801d008e2d9c5b480c300ef0f140078a7b1b5e340c031812501862e147318e8f1ac61834105823b01b20e8a027c01d008e36ac0078d0300c62e140938d631b62104c1e685750e7a1bac1d78218803b011c6d5800f1a06018c0788c4b004e01dc0278b850186358c00e84131b6236b42ba811b079a01f40aa40779b5206546d7406f83ba0b02023c00f1a0634dc0418dab1b520ccc031806f1b4e2a5c0238db080df34dc0478dad1b5201dc6648c4b1b56018c048806f1b5d024618282ae80ef01dc69b408f9b560c541898cc91b4e01de01a863d167603c46b18117001e340c0418dab00ee167c75a80df079a36c203bc00f1a06020c6d4806300ed02360078d0300c61fe462540878e460d1c03389450c9501de5a48db0809f003c6818081010616ea023cb4906fa169c30a85fe8073011c0284031868e0fbc15c4025989635c40318da10c76013a00ec12b155e066a007c44d007236a45b38b69001e00740488093020e10846d6400f804a369c0558daf001e0bc4625400f9b6203a46b180ab1b5e003c202806306ee1c6c2d38e57093616041d68357189600c403185d915c6332201cc0310c0a33240558daf004a369c1718063189617642bd860b00ed00960128da9015636bc62582eb0156312c018863d199200946d480391b5e018c2ec857b0b021674238810d06ae02c4046808f1a6e358c1bc8086821b02ac6d7800f080a018c0ca83ac804b312c01289c31b5900960868cc9004a02ac6d7800f080a018c2c38606821b00c430240ab815636b4083c1ad1b4e00c431e84c08157104c007403196d22d9c00780ab199200c43f540ab81e2003c07c8d63089a018c08b80ab082636c46d7871b0b3e3ad44e883cd1b5502ae22c8dac80ef172c6d8400f848a03c400781e105be018c03b8cc9096a312c6d0810d0b6101de12280310e46044c5b38b690361003e6d88077001e34dc0468107015e369a007c00f1b5e0ddc0558dac820f09e46d640ab880e018c3a7400f9b5a078416f807700c609e46d3803905fa312c6d4800f015639446d880811a6e0df44238b48801f312c6d48063020e33242ec857b0c3234dc0078db084f301dc05681070b9d091603b80ac83c3078403b833b1b5d078603b83b8812f11bc25a854a80ef018c03b8dad03c236bc04b82790e7e01dc6d681e1048a36ba13cc2f31895025e03b8dad0c360b7c0f08daf00ee36b41ab82ff189636a404b819500c617642c08471075a09162038db083c301dc6d683691b4e06b6190809680ef0d1c1858daf1b560c046258da900ee36c20cdc0630eae36c20cac3751b6101de031837500ee025e10f8cc880ef0bac036406f85d60de4036c0470bb1018e625860f00da36b42098127012e03c40378cc91896009403b806d1b5a12d46d0819500c616342f381e104f23ba20cac191032a066c6cd85c31ae104360c881950336366c2f78d7080df01bc086810f00da36b45b38b690bf1025e036830b1b5901be0368dad1896049c2098daf0c3e03342da8d0280db312c03684510982049c2078daf0c0a10f2036c4510982312c0368451024a0cb4037827916d22d9c26080971b5206445b081af035a368431d85e504890cb622884c118960cb4036c7cf00da340c00a80c70b750cb65b48b6709821144625807d04f2025c6d4832d008a06bc5b08d71035206b46d0863b0b7a366a228c4c1189601f407d8d63021a043c04b8da9065a01145b38b691b62153408d84511b4e00d42e086ad00d209140d4857f0ada366a2dac0310b69025e62580970c37369c228c3131b55025e2608b6716d2087c68180c7019a34dc6d7809705fa030c1e284511c8513062608daa8c3302343ac460f9b5e187c0668aef1a0517f620780028b9f0c8466445bb817e34da2c3c32f1b61025e04b80be8a9710ec31d44c1862a332222cc3151b5511365778d36848b312c31d82451ae110f60668d0288430c0422c441f9d620a421ccc02d0a99067e12c819e859b37fc1cc8d4e837b1394235845f032e069e4388efe808736e46e881771915000e20a83f1034e0acc2e282cd037a107c2108003008634841908d26884310541f887410159010e0d3851500861d040fa441f882a0fc40d382b30086) (ReplayFast.packedGroup 6 0xe7473282ad1499029e014879f014d05be39a897c8263043404a811312521f9405988b1026608ac491845f124a058409840b382260254059846b02de249404a819f092e2dec4bd892a833f044c384892902de23b41d5892509ea145c348867102de249448b80f70337106c440416f88be044c04a80b38166248a0afcb71038e0382098c0bb039a003a08bc3670571044e236846502be249204ac0f702de23b40cd8929090e044c04a88fc822704c44928117033624a407b8131124a0154089419b82621194492416f8262119c492413182de24a4024895d021a10fc0b7813112521bdc34886711256236c07b841b093211fc37a85af0302231c0cac255047904c6098816f88da057e23488ed0fca248c4858417155a198c2a982a905920fec01c41319252139427a81310d3e146434880f70a56121c2014155890e25da098c10d0eda1e1449484e51d321a4452e80f6822f117c491410d821a249408b84651251043608b892908d203dc4918a2f021a388c09888c6821b21040c184270836045c49487e5145e2ddc47987b50cb6236c24b84990bd2131c495810d16f622c208ecb770d4608d208bc84101ee1224295811702aa249427a835c822f21042478155124a045c0af83d9023a14c40aa892509ea210407b808b0836146446386910d36060c338856b08fe125c4d388db00922b6c12a827b0fc9057e0aa892509ea078a08ec92b0a52055449284f51082057c08e8923091a0d7208ec46b0239057e4208515091e055449287bf022f045c491415588be248c309845f124621043f28a2f02aa12741b888db04e2075c46385e301ed055622f87e51082248c0f9892a8263022c785411d908224ac27985290a2a1394085878516fe024a059caaf01ee10642458929016624aa08bca2f1d81044e785891d056504463bd800e821b283c5798206820f148c62d40f185560bda075cead17d503a6306831f0b71037e07d812481b30a7473e40b19c9e0a1454840a5849e0c9c05240398072002438483e508d21c4423587011c4e3b3c27280f70a56121c1ff40478162011c384800900731c2c01380390e21011e3898701008e1c2c06c84690e2103663808211004e1c2c00487090cde1a642b189c0816311b4388802708d61c2a055c709008f0f94213852901561c2c01384650e2100e623684650e1a1c2c05887130e0a13f4380849f0cb6131c5e880f6804f1454013870d01b200e4023871281b3145430980270e1a03dc20c8485093a1c4c059c363175d02c607b846d0e020aa44668706815712bc38640478946011a01cc711004e1c3407b84190af21a4432e8467155a1c02013c0f708321214388861301621bfc74c86910d1e19c471580390e2602ac24c8026807303dc20c848509ea38e40a5805100720acc156876d0e0502c638884f501ee106424286131c723a640a586910ce202c43898b7b092e11fc0c086ab0dfa1d1407086f281631c4474c86910ce203dc20c848509ea38e40a580ab0932199c23f40ab8e2213cc379848d0a520ad419540a388d21efa048c499046a1adc5fe408d89120d7a025c0f7093224fa004c04b08d208bc004401d8306067a004c0090876007420883f10b8a0452025c01d082212442078003096e00241f883ef08d610ec2348659050e0a3c056836f08f6012c47a860d10fd012e1f783d909fe27a41c0401d803a012c0588491003a11ac02580090246171403988971d3613b455f815f163e0a2c21d845f011a0b5c09181150826069443882d306be21d427f867e811b11a400e846b00961244004843b1d36023420984b70b1623d41b981e50ae5023620a801d024613b4248846b001211a474d85c50876117c16b8073034a23d200ec01d015612ac209800908d610ec22f84690296124427680a301661ff474d82d701b2023425a846b1eb6024416981bc81b309cc1b740b389da124400e80ab001211ac05180731c9212ac25a8413087611a412987bf02120a5c117863f06de02fc0fa81cd023a21bc37740a3814602ae23480090b8a175c1bd40a389da002400e84ab082611ac21d845f08d201cc16182db01460dac287822700920d4447a40a3803a117c23582db001213b47938413087611a411783510a7e117c235846911d223d4169850112ba0caa00ec009092210ec23484ed003a296c2eb80a1845e045200ec4690141002623480a30ebe002400e81250146070c1b787be803b12b4051400988d600240518287051a0364091849109da038c2a680b3081e0074204860d11ea345c68a82f3183900260518287051a036424881eb02460b140e084d7001202cc0358111015a07fa051c0ab01be008405140df89220a1414580d9096e17f40168b1e81b313b424884110731028e23580ab0246117c49b849109da02c405184b708222afc0718897050201ac06c80eb0c76071c06f871f0262315c3b4804d0ec9037e6e48d8b02f231ca06cc82d10621f4c24c841c8147073c05140b1894e14c424884ed096e0dbc2088280815711ac24884ed015612dc2098021024a1ff41bd810b04a20804117836f06d6143c0e680c302dd02ae25380a0814718ec3f640a188d6042c092409181222022049c3ed091e0ffa048cf5b10e61e9c4e6806103ae2b740d1408f8822000c25b408d845e0d42043c0550565021649b881d0592202203bc6e11265)) (q (ReplayFast.packedGroup 6 0xb5c2b380b7154630d200cc0390036000400b833b01363a3c10780b91a66311405a804d1151005e00b806507e6006401b843b04c900de00c806509b210e41eb401980ca055c00c8adf09b2140a00cc01903d2055c5b980651d1e006c12783f3018613ac01d815b057a04f409f81410a420bfc0638037035e2b640774065802e019401d843b03d211b415e406588d23a3c0008017007211b42d682430b8a0d1c15840178162000600c801707de006c74789b309d61054000828b0bf1005e0918e8f0186119423682db015a11b400d8e8f002e088401c88f1072a33ac05a88b4802f00e400d801900da031c275828b1c92007c00c80ad050a1414147801701363a3c06081c7010613740d98064802f0064056809b1d1e1714033801702e20322036c019015a11b404d8e8f00da18f405b8283051e171404e806a80db02b42368e8f00da0aec0b880390032026c1ad80c080db11b401c806d01b1019610e806480db0064056809b00363a3c5b880b700da134414789570716029206cc019015a00e4236809b1d1e02dc0608283038e07040d9840d107101b6036822102c202d469c8cb3064234ea064c0c1007102e605c8beb100e20e2058c01b003200e4098839101360a3c05887190b55031e102815d06f2076a052c0390506159c6104001800208141bb815c8137006c01c809b072a11b43ee409b8136006c7478ead00721f5c05a8201124d026e06c80c701ce029401c801b019202d467587e308da1f7404d80f3197e18f40a983470d41026e05a8d2b1e56044c04d845481cf02943b540c7807202940e180ad00363a3c06387d7016a030c67540d99d1e030a063c03900360e2c3ef40a5803600e405283910246044a052c46901ce0294055c46d057102960638e8f01862c9c28184eb07e6029400c8e8f0a4211b405580d881cf031c74780c3164e093c2758d5701ce0fcc2fc880481cf11b40a440c99d1e1f5a063ce8f003600e405a87d680371f84232801a81830a3c08e401b88da006a04ec1ff02e206cc00b80668107071c0a181cd048d01b637d806d0eed0196419883504be212a017c1eb02ad007e21c81e0803700e4474890f00ca3a3c026815f115a058404e88e900323a3c275828502f6071c0a1817116e2070416d82470036007c09780e7018200b4282814f0516049c290814506aa17740648c85186a031c28d8c4518720b1c041805b032600bc2b785b2819302740648b3115fa308c61281930462124c42d417b98a603240618c2682bf0194093890f00323a3c456816111d20134142815f182e307c26e81c70286245412389c882bf0064474804d1d1e243c4568161050a01940af883d02f60024486415f815a0fbc01680f080cb0194232890e823b07cc2e84025804a2432055c69d064d019674788ad02c200e421f824f09d611b423488e9121a01340bd883d0926057c629819d1ea6192c0984019815611a400c890d0fc23a3c4568e4f122a019441e811d01ed019612681eb092603dc24c87ac803311b405580650e963a3c00c87d70fba06f401c401988da11a4055806504c2133c3a58e8f0072060c098812301d6055c00c804f115202e4131401982e212a400c4183880a060c0558e8f009e08420dec0b505920e543a48d591d5a348a00ccb71038200620c1caf7043503c61268a6681d713ac2c1849303d6023a055c74b037a1d2c07881831d1e22d405589010fd2098426984551d1e03ac01c41838e96060c234892c837b11b447841838e9603c472789390916139c08983e500720e441f040ab8e96243c747874b1c9e24e445a80ab0f1222d401c89ad07fa246a055c34b00ca048c08983f90d4a18a431a8e7500710196032874b015608843a5806508da23c405589011c9e24e40c18123037a044a0c1c06501e31d2c48740ab88d211b4130809d09a63a3c055829280cb098404e84d31d1e0194149846d08d202ae4dd872f0071019607880ab04c213543a58e4f1d1e08ec40a8161001e071c0e68b7102e2070410d8247002e0934468806510fa1d4c0c18a3a847703c4055826109aa1d2c747823b001e05843ef423b839e071c0e68b7102e2070410d8247002e093403280f70932376c20e825f10b1086e0e681c1052103c607880ab1c9e245410d81130fde0d2c236846911ee24cc25083890be9086e0788e4f06ae048c31340f1815609840788039071602d42f68d4a81e303c40918781013e00e2078c3570d3e03c4236846911d22434155890d0a52122c3aa40f182260e141fc8dfa815708ec130809d09e21d2c747846d08d222b445a87d7115222cc16480ab1156086c1a5838705560fac1ac80f10c5d02ae234846d04c2134c7478455052602ac4dd872e8477393c74788ba84371d2c74788ad0eee22d40918113042311b423488a9072622ca107ce8f08ca07ac0af85d0840f30d4647837d190902a605482d48403218c07b40879e9e081c07b84850a561e8c100832b041e13dc27a814b010e243a105c3e9144d081e004899a84030f7c4848397007107ce0ff852703e603243e540c79a86031c63141ff8ff61b8c0bc817719d907ce2938afc83cb03e405641e38c2231b20f0c49302ad023e207808e803b122400e41dd890a14d20e1c7df013e1daa0d9cb71036506f6153821a8363123c41241ad89ce1d9a0d2c52b0b29068e296844e833f) (ReplayFast.packedGroup 6 0x14e028846904ae03dc06088f10932106c02988d3092620e44778f5b0fba11dc01783a90636061a060c46500a1014e02980f6812f148c6c040538182151c29d848300a2025c23480f10cf623bc23b841911ee20e445480530cae17ca04bc05100020e0c2a3853b09d611a407888ef02ae11dc45f80f501ae025c12b40d791de01441d882b9050602b40738cf4812f01442a3853b01e2120c47480510002025c0288469054a00041c183e102190316028846904ad0306060854900a214ec2a38a6681830144111846909661f740ab8159039a18ea04bc0510d2a0ec43d2405191ea01440048a8911ea025c2728f5b034e003204bc097004223ba04bc8f5001a1a4421384e51eb6260c544840280a301444774085818236da034c33f0805019613a808480b70384283850f010a143449b80c500d201942168097177613c426a88b9122624c448f80f707ba08fc47a834514a6048c076805b049a19640f584970f5a1fb202dc30f07ba212402c81a500b6233c06b859681db03dc187893112260f7445c8069092603b2070c5070a1e02142868937018a01a4032842d012e2eec27888531172244c498891f14a603dc11f830f11ea0384076c849034a233c01c87d5071618bc076853903621e32070c345126e124c1138067022103160048064812f141c04b890480cb019404bc50f010b04740244069882e106c53a406580ca1a7c28389050a0e244c098850d126e01a44988083882e0042034c46b069223d2032c5070179015e3a98083085e3342010c46900ae0194722802108be2dc4036808480cb0024032808701ee2e4479084871e95019602b846908d600242f880e100d223d407b8a31120a247c2438064810b089c024808480af028c070402188d611a401080e104ea042a010c46900da089c24a800908d61e5c062802108d611a422f8009001e05bc04b80e104a2062c02b40e1801201b40944097801e24dc0b0809712be0d040f140c588be05440b8846900da089c0108085801e24dc033c0670fd901b60368659001211ac1a3406d839604740f5824d092a03840dc80a30b8901a63b6804e80af1a7c3ee8813103a209c04282f4809f11ac0368469009e1244004845f05b601a46aa84b7092e015c1df87c280af3c8402b4069823a11a403682b7018a01a422f82db0bc2008400488f5126e212404a891305920e3427c40c588d200241df406d809e2a0a02bc8e91eb621c449e8057126d013e08e850d08d60b6c2878507044e012400480c50a1a141c49b850f092e073c02b804f001e0b240368dec818b11ac16d8227009224dc004812f16e218fc027800f00da031416684471bd904be49b812f1b0a379c6fa8c6b010a111c0bc800f03823712097c9370ca61cec1c782c91b0631a40ba8179001e07046e1405791d2286420d8056823b09bc335410789ca041a087c65d01ce122c2198a870fba01dc1ea87de820f2e2c1ff400b80161552003c00b000d041600589a28027002c009410380160622080c00b0aed03f60058e9c80a303f4213867b020223dc2798051056601540734101884e19ec0cb868f1c5623dc07b88f10aae23a41fe88ea81fb052c1b08691001903d649a808a806f043c07185c90d3a00da079cb7109bd03be0f581c909262622073c2a90465036e291837281b312ac55240c980021f12063c52319090306291800e817309b454840a58762000204ec921013a029433d80b188da247a052c46b11d50276475809d08d60292055c0091231029655781331231027604e88eb014a11ac48c40a5918a14bc245842702ca146419586910ea208a432e876d00aa05a204ece450091026e0838c6281071d4c0ea81991af501b649b85f702de0fd4027406782c222e2027c96f009e2072032c34d0881017624581a280b7121c15686931ed101663c680611091015e5048a1907a22832005c0f700ae002c34486731d9e003202bc05d00b6015c348867100b21b4407b841b090e120202cc45f0d9d015e005800d810e1472005c00b0d7a016402e80570d9a1b2c1a780f480171b54006805d00ca01b404180670dbe1b0c247864f00161b6c151846d0db1019e041806d02260f6c327800b0a5a016402e86c10d92123c03340838d8e020c02c805b0d8a1b5c11b84cb0c0627b2041c50700b2017402d808312063592041c0830a6213ac08181050c9e1532041c50700ae017402d8903199901b61e9806d00ae017404182491d4232ec671824900ae0174573825114ce04043ab879d1821020e03682490a66094407e8a6680db01b459e805900ba016c041809b141606a46b2409b8d3e1b24366805900ba14b432084e70ac23ca2041c4690d9d01b6082806c80cb0fc4032806d8d3a017402b8ae71d7a2cf2032c00d0d8e1b0402b80090d9e11943688417030e1afa006c0650daa01b41278083001a193c410408380ba036c1f8869c80db1b54000838300da00e435e809f0cea1b32036c0650daa00041d886c8801b016c59e8a8d0019019e71e864080cb1b54089846907ca017402d8ba701ed00ee09883e51e9e123417c403789de0f045188bc280673a4c0ad402f882e0e9200dc0710b722c0c0a681c280332bfc580854c802f04ec019400188ca11a400b80ab00020064236834680333a3c061801b0002005c236833b01363a3c01c801916e22dcc0f4802f0eb6)))) (q (q (q (ReplayFast.packedGroup 6 0x4c26287e3009a24241ca82df07de02a406382c90ca100fe48483950f06004c45780b5007e0ec44d98d4b0a42032201fc8fb0432033c4d7403b91f608641d080d48027004c096402b801226aa009c02b0026247c006811d124214a476785a30f06024c41f402b80da2464009891f023a0ca2009c03b0056004c01781310072088c3f180b9009a3d44638403b80561fdc01780010762088c05c87e3008e02b40268163183900ae015891f063e24642d188af001204c4036883f023a2484294878301263b3c5c18038805700041c18013005e00ac1d88783115e00e447d8909043226bc05a86330fc61594068402b921200ac1e98920806f11a448c402b802600bc000838302261e0c45780390fb602d432a858f01a600a602687e280270b7c04e80130f0500660a6817e802700041d983b5007223ec098803712110046243835e80170bb4017400789da13bc009800b005e00ec00382b903de0bc41758bda800f006401d800b0026001c00884ed09de0ae45ef82030cbe2de200cc03b001600bc00c84ed09de2ea415c80508017001c27584ef078e001c00583451459002e00384ab17fe01145f3833900822f5409080191752004c03d82df007e001c600800b00a6111c0158b79020a071c0148080808313240228007068a0b7c0208013007e006403e84ab06d628b45ff8ba917ce300419e807b00fe2c941be811f00d217fa03fc213013d01f62778007068a13ac05e8053860e2f7a022c301000d01060038011000e13ac27783c7178500ee00384eb09de0f1a009c00709d613bc00883c71581004627584ef017a0d140fa400780320114520803f002228fc2a184ed099213ac0038ba9178610545fb8bff164a3bb41158215065e2f541888b79024206dc22281770075001e00c8045148200fc02082df002213ac27783bb080a004c58b8b23165208bc197828506862c6c0038624802713ac27783bb00320b7c2a084b709da030c57780bf03f62dcc0e7807d0072014c0e18123045e2b0c009800e80a700645788afb014e2bd2022c04105be004451f84eb09de2af45628a95158201fc1978303156a01141dd8b85080a2a641a1811b02021892020ca3f0032150425b84eb09de008c029802f09d613bc1de8a42802328fc043814b00221d8c276890d09de01042798b9b1222288a020c48b09de0194513820b02f9004600c8541096e13b404381e903a6055c0c881cf147e125c27584ef00822fe45628bad17d22df40bb822d0142110c06680111025028627684ef00ca13dc28b86910cba191440a833510510106020811f06fa00645f28b9f156a2dbc03f832f02ee03f2043ca3f0032150425b80a1010e13ac27780c5019a03844098083126d038600c8541096e125c06280cd09de01941e785170d2e14f40708811102a105c5a1837d0891038603280c5079e0904066c4ed0fcd031600c8541094a12da050c0190a8212dc27684eb09de0284251846708ae00bc03e8819103a202c40d881f05562752050c4eb147e13b427780a1103220744058065079e2442050c0190a8212dc043c1cf00f9020600c813880ff0064520807f154d00ee01d80fc80fb01f40408a9d02ee2d12040c17910d101f600c8aa7169605d45b14029803213b42a28541027600a2028c019154e0bc45ce40299122055a00cc0510052006427684eb09de079c0ab8a9d06da0e04029c3bd1581014625a801909da13ac27781e702ae014415c8ad506da0374050402989da06440ab8029096a014c00c84ed09d612b423784cd09922a3c03e81c108b901f655e8019057e2ae41898ab080a7006401784ed09de014457482ef13bd014600c84ed09d611bc277805116b2014c22d82bf16ea2f740ba814880a7006401784ed09de2aca028c019005e13ac27782e905de0bcc02883bd17cd014600c84eb09de2aa2014c1bf003213b427782b90052006427684eb09de1a1c0438191112a01940068691021e1cac1918f4a80532d5c0cc8b8880330064092828f00a1004e01482df06060c2c184805317722efc5da8bc706fa01f414a8b170026020405f4019818a0b7c275822f155612b45e480cd15c206ac561801917860c0c1858bb9177e01f42b881c1001d0336275822f019a2f0c00cc019007103361858309177e0c845da40198a8615142a080cb019a2c5c5778018818b13ac277828f0246130c572409f89da13ac0db8613088901a630a810280a3150c276854509d613bc2a080ad00a1014e185830906062ee45df8209176901460748018806f027c239402f80a21194478805108d203dc02980c5093200bc01b898511de05ac0c0823880a703dc03487dd0cd2014c0628235115101a6028846911de139c4c28f5b00d1014e06284fb005e2614028846911de0a9420b805301ee121419280f10f2606040ca405392f6031201bc0c512f600bc07080c509f626140288469054a23bc029825101ee23ac24280ed01e603c40f58123006e107a079c05108d223bc02984eb0ffa1984073872681db014423482a5044603b429980f182da1e4a076c05100a6094447588210a06044c19d81c481c322a407b80e1018a1f7404888d281c3014c21f802f04a203cc3ee80c501ee22a44758161033a0f5c25d827c805f014423489851eb623bc3ee802f1071035e0c283d6818314dc44d839b0b6e1ad40b985930895) (ReplayFast.packedGroup 6 0x55c07a80cd001a03cc113841716a21be2047c091011e00bc23680928123024c23487e6811f008c098808f07261f82047cabb0fd10226154802e80cf0204134805c80430084283803a8043020402e8f3f0102017401d846d1aaa00bc55d82db007e008403381170f8902060118aaf025901be23685de80bb0f4c02e406781b601f202ec02300ba1244235879700de0174010846b005e013c02d8903157603d40118081054e019c0788d9d087635ba040c0f5012202cc0b082db01da0edc5188db680df2aec07a805d0042013c0a585a102e211ac02d89030046019c0788a31076e367a02ecabb01ea00345e5848b00de03cc001805d012602dc05c80bf0a5e17aa037c00d09162aec07a8417004604c405c83e5051101b611583bf074e362202ec0230a621a7c28180cc8047017402d836b0046004407b805d092e0c3c004800d079619cc2c480e90e2901760118009136e2382028c341005d01060fb80e4807700ec001822e807700ec001812a8077000c07180530249000e01d8007000607ac036849301c20ae404781d9008100ee0038003005e01b40068039078228c402880d3015a3084026803b012101461268493000e000c51883c1040a007401c802f00da1a140708c81009a024a003c08900a203f4557801100da001c0064051849a01444f789e3073d01460f58493073e35cc1a38003800603da003c4e70142025405c805d018d000e001824d03d6124c05d80ef01c6072402881b88007119c001849303d61d1c1158b7b04d600e409380f500da003420c824d03d6124c04485d300a2004400389d7030201bc24c80dd033e029a037c00d0f6a02042d2400382020a1424981eb092e01b4006824d01c60074001812700a2275c2d4818100dd040612681eb092604042e98051000e072c4eb4101849a0b7207fc4190302055207ec18d0d550036006893080cf00340334059801a0162025c00d009503d6006893681e700341b640f1801a271a076c00d0e3903a60068a5281c3003434340dd801a1c8206ac00d0c2d034e006860c81a300343a140cf801a3c8a066c00d0f75031e0068912818b00343ba40bf801a238a05cc00d119d02de00688b8816b003448240b3801a25a2058c00d112502ae00688a28153003452a40a7801a29ca050c00d127d027e0068884813b00344244095801a1e32049c00d0fd902460068812811b2e4c006c95d0022003476784e50b7d02262e98502810b0b7c164838d05b60212043c3b5000102060a580dd14a624c203fc387005d000e2498027081e000c32c40759bca377c1e68d66804701d41da83b100fe01d455280d9076a00bc291802306e501fe23482b880eb2a94255807480fb02dc186802e80f7124c00e407580062a92003c007073101a6003825c80cb001c0fc4063800e022202ac007028d014e00382c280a3001c2e44049800e1ff2022c0070e9901060038e588057001c2fc4027800e392200ec0070a99004e00384e28023007446c801307a60042009c013004e00e40158011000201041dc8921115e044c48484750cc22312020c03900560044013800101860ec4017804112c6203450f804d016a148c6164041805600bc153802b0022004c1f8824f004e000406183b1005e22bc3f18909009a02d40ae8063186100de1b9802e804f00442348027005600bc48c82a9093e198c2af80370ea223ec7358908806f00ac0178919004e004401b83c902620e4c4844037803a2362015c46d0021007600e803700210076003801107a6248400987e3003a11b4023802f009a00ac4628259008220fc16180f701fe11940e8897308c5010600c84bf101d00ae003801107a6011c0178013126a0e54484401d8fc600441e98921002603dc015883f084a022c00e88c480570104462802b115e02cc00883d3124214a425c86b3059e2422020c00700220f4c49080131e4e198447d865107b214a40d6402b8fc600441e98921004e024407b40278ca20046008892100ca247a008c91f004e012448f854f00260034348868f1d9e19c471580f700221224020802b118a041c12581f10d621d4402a891a8057247c008804101ee0034348865d0e2a19c4046831712f1004607b891f008a0144029802b118e0f940084053923e009c41788d880a303dc48f800d0d221974013803900a223642cc8a5905a200bc47d89b7012901464628045808a03dc48f802100a214dc0084051800e07c448f800d0d1e38ac34886710026094407b86b109261ff42a780511e3206d2028c0070026124c3fe891f0a9e014452b83e50369014607b891f0a52004c02a869f03b9011600380f7123e00343478e2b0d2219c432e8013008a217412581f10c6e120c24886b111162964446805510f101160138865123e00343478e2b163201d448f88890012014444540418a9e010448c4027808a009c20b891f023a248427980dd091627e2013c91f008a004c48d805511f622dc0134051801a1a4432e84250375011648c811d00831efc0094029855226dc0174013807200a4055801280530104014809d02ca14a4114875c808300a4058802e807f001c79340298052247c1d5803f12320acc114814b02ce102a01fc009002500ee15582b91a4100a60098783121200fc1d888fb135e18cc2b28029007500fe48487830fc6013401f88fb007626d44d7403f807e)) (q (ReplayFast.packedGroup 6 0x1fa2018c017001612d402d82db00c600240ab80290c4600c2007c017001612d402d82db00c60234007800902ae00c602b87e0801f016c16d8ded01de003a005c05b00a20164005401780c6016402d8017013a002c02882db0052002425a806d09a600c415c85df007e00cc043863b0079005e04781c1038e002402c805b002e0b6c288863d0051023e03180a1036502363118029815600a2007c00f00da0234047400f801e0286046806c801f027449c809d0fde003c04e87ef0012016402f806d012205c45b885df0156144a031c09100d9003e0078161013a01b404888ba80af019c04e863b038e07340d9805700c6214412d8886811f016425a80510017002c05985db014237aa005c0b50016023c63340b59bc6036463740b381ca037463740b1801a114a055c0ab18d203346ee40ab8166036c633409b8156026c04780e518e902ae63b8e0101b6381204dcc7901ba380a01dc03b0136321c0728c8e8137023c06e8e1680870fd4098403d814e018a00dc03d0036174201ec043007a036c42f40018002077a001c09b000502a600080de814f00043f840a5897a000a051c4230005026604c8002800b0004002409f800207f204ece4f0005025e1da8002812b148400140938a3e000a048c50b0005023628480028113000446a4087800209da040c001024901f600088de80f3000446e406f8a46000a036c261000501ae1d8800280cf000446b4061800204aa028c051007101163ac83370006147c21a804480a3000c02881350152019c1d881e500c1019e0008051026a033c0964051970a018201ac0010449007e06480028037039401e4001800611b400180010a46000c00f8035015a00041dc801b007201446888067009a3072033c01f0fe50146001801f006a02b400083b9003600e415c8c1d08c201343f48e430fc2021468940358006007c00081230771007e001801f014a049a00fc0030002148c07183d70962000c00083b307e6148c232801f006e0b6400882a100060ecc07c80cb019d007e00183f3049e000400f806b0bb9007e001853b00020da41f9824f0766029429184370962299c33084b300ce007c0c78f6b02b200d45c281cd00ae02f431d80510f99018e6328dd901b603346eb8e431ba9017e001846505b501766c88d9701b6311a02dc46500050166236800280970fdc48a403b9c2a386c06d8c8c801b000c00083f307de04b2004c469000700ec008800d00060084051846b0012029c02c848f013e031405884fd01fa020432a859108be012c07a40598042123c055400d801a03ac01080030012029c07a8f3301ed003622f800380220f7c0758011018e0164037808d0006003427389590171016601d809d001a139c02d808d01d6000c2948094800f122c0434003817e0044001800700120034091805b01ee106407980e900b210c2014cc6f1bc603846f540078052119c04b8079000e022403e806d02ae03cc07b800d00ba024c0148b2d0cca15a407881a100be02440c28062812301e41df83a70fa2035a044c097001a0224048406d812e01e400380f302ae01b204bc45f0051024e03c80070139021e044875480530044043802100520024053846b012600e41d3804d191d021e01480090ef1012e042837e805300a403c800701a900a60148079000e03cc01080f5001a105c215865b098e024c025831d016d00a603c800701aa03cc00680f700f2001c01080f5082e10ac32d84db002205540cd8029012d01e601080870d3e2eec4ae8078810f021c05a4095812a100409b80ec819f03e4030c061002102f60ab813500e2361a01ac03501f6004415e829b0179032e03a80d90c1102f6030860901ba37b46b483cd1bcd00be0178c6701ba3772017c02f01b231a2048c05b01220032054cd491bee032c63640a1811e31a204bc49901a1021e01d809d0012003407b85c7002101f601087bf00dd01e60508131018e02f41f0406f81d6004406380f7061e0f7c006841909ce092c03e8d4d03da191c2a88155030201e2014c0290d5501860548df0805303fc07b401b824600a4030808700de048c014800901a6000400d81570b72034c15c80e7012d021e091802901a60004035c52301c5018604380d28053048c00480a50006055c079800d0052027406a81010866198c332855d0ad20294004800d0052000c06a806b01ee033c03081b1034211e46634101892e029401080a1018e002400680f70832085c00840cf814a0252054cdf9079a35aa053c0cf014e0fd405440fd87f202041f340e98012003401480e881df0ff400840ed8662024a075c021014100be170802e81cb0b9c01740e185ca00ba06ec2e9005d036e175802e81b30bbc01740cd85e200ba026c04d005d02ee1d0802e81670b8c017408f85e600ba045c395005d0216164802e81030e34017407d89fa099a037c0eb0005019e234806e8083092c020405d8006123c04e405b87da0252027c25b0fe90086027805b08da00843b6846905722aec011805d05b60ee403e405d81b2016e02d827500b9016e01d80210046022a027c2750042008c045805c80430214033808100ba008455d846f009e016c34040858166019c017808f01022aec011846909ba04c4459892d02c2021448640b380ce00bc0118f0b0552024633b80f680cf020401080671576008c235846d01aa) (ReplayFast.packedGroup 4 0x4c4009c05b05b6000400880170076004c0254017880a0d1a00ac08300f100060378000801f002400740138146010c01d400f86ca003413f810901f200440078119068e12c4013400f86ca003413f81091cfa0a7c10f805b002601cc00784b30039004e0008095028607340168012801f00042ef8639012a0d94006827f021239f414f821f15de01cc00d80130042007c03d8039041a07c402a809b0f8e027a005c035000100166208375188d0006030800b012e002400080a5001e0ae4002400f80c2002c04b805e800b002c0308097082600da000c0c300c2020400080050092002c0358097086e0ae2002c0050022014400783c318cd003e0058051012e036403a80a90229001600084b1009100060058413001e014400a805b0046021c00580971c860014634800118c9001601180870016025c02680dd000a375a00ac00b012e014401780e301260192007c00f00a200a4005803901c6025c0118015014e319437380d9008a375200ac029001601ac0188f7f1806156c00a8016806300a401c80230fde1b9c35480ef009e019a014c0230fde00e4043800f00a200440e48041002e1aa41fe87e0802f002c0358097180602bc16a802e801f104c005c059002e002c25a805b05b6018c0078031010a00240ab80290572177c058817109d2))) (q (q (ReplayFast.packedGroup 3 0x2ec0078845082e2d7c331855f00232d74008400f950e00362e68018800f001402c805b000e26f4002803912020ab405d8529091610a2003c0590a52001c4bd84fb0016003412c80c0801b00141ec803f0c01002e004800b00b601f2005c059000a00e404480bb002a019a002c02100b20004006800504ca004c4e1800f0595001604084d9002e014c26c800b0122004c2708069002e0264008805b0002003400484ab0056055c0848005121e009400d897b1229006e6248d9301b63662002c009000a01c403b808b07fa35843468206800b00240ab805d000a0ff43f7804d008d00160028c448027004c0518130802f) (ReplayFast.packedGroup 2 0xe40268003095a3242007c005000e002447f8021126624344bd83e2801b0014003800911fe00e41c5890c800f0014010805b00b2001c4838939055a00e405d800d0c5e149419a400d800a00840088906800f001402c805b001600e40268007001e20ec480800d16ed003e00380590072013402d800b055a)) (q (ReplayFast.packedGroup 1 0x2402d892c8003000402c80050016000c0eb800f026200340038009108600e4026820500a616e40568c208007003c0988023001a001c004893312f6) (ReplayFast.packedGroup 0 0x14010800900b200043ef87e70fde14a43f0807f06961cc2000c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24929 : (runProg 6 (evenMask 217) (s24929,get4 s24929 0) p24929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h80 h84 h87 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24929 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5128 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1358,(R (R Z5676 u107 107) u117 117),Z1358,Z1358⟩,⟨Z2425,Z6698,Z2425,Z2425⟩,⟨Z3614,Z7777,Z3614,Z3614⟩⟩,⟨⟨Z387,(R Z5279 u107 107),Z387,Z387⟩,⟨(R u80 Z1635 80),Z5890,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2744,(R Z6859 u68 68),Z2744,Z2744⟩,Z3830⟩,⟨⟨Z685,(R (R Z5377 u26 26) u90 90),Z685,Z685⟩,⟨(R u116 Z1850 116),(R Z6132 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3032 57),Z7096,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨Z1023,Z5498,Z1023,Z1023⟩,⟨Z2212,Z6448,Z2212,Z2212⟩,⟨Z3355,(R Z7523 u28 28),Z3355,Z3355⟩,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1393,(R Z5754 u107 107),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z6744 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R Z461 u26 26),(R Z5309 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1700 65),(R Z5978 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2850 u23 23) u56 56),Z6892,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3873⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1937 38),(R Z6212 u101 101),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z3106 116),Z7148,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R Z1101 u30 30),(R Z5542 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2257,Z6508,Z2257,Z2257⟩,⟨Z3425,(R Z7578 u28 28),Z3425,Z3425⟩,(R Z4993 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5201 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1497,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1497,Z1497⟩,⟨Z2626,(R Z6799 u68 68),Z2626,Z2626⟩,Z3733⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5330 u26 26) u90 90),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1763 u102 102),(R Z6014 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2942 57),(R Z6926 u101 101),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5419,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z2041 38),(R Z6284 u111 111),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3204 126),Z7234,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4847 u76 76)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R Z5582 u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2294 u76 76),(R Z6552 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3498,(R Z7661 u101 101),Z3498,Z3498⟩,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5230,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1574 u23 23),(R (R Z5828 u109 109) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u116 Z2694 116),(R Z6834 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3780⟩,⟨⟨Z623,(R (R (R Z5348 u26 26) u90 90) u117 117),Z623,Z623⟩,⟨Z1819,(R Z6062 u28 28),Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z7018,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4645 u109 109)⟩,⟨⟨Z926,Z5453,Z926,Z926⟩,⟨Z2164,Z6404,Z2164,Z2164⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7287 u111 111),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,(R Z4887 u76 76)⟩,⟨⟨(R (R Z1206 u23 23) u56 56),(R Z5625 u109 109),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u62 Z2358 62),Z6628,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3545,(R Z7743 u28 28),Z3545,Z3545⟩,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5136 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1364 u28 28),(R Z5685 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2475 u64 64),(R Z6717 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3620,Z7793,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z404 1),(R Z5285 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1643,(R Z5930 u101 101),Z1643,Z1643⟩,⟨(R u62 Z2781 62),(R (R Z6869 u68 68) u101 101),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3840⟩,⟨⟨(R u80 Z690 80),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u116 Z1858 116),(R Z6160 u111 111),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z3046 121),Z7114,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1047 u23 23),Z5509,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨Z3373,(R Z7527 u28 28),Z3373,Z3373⟩,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5182 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5761 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2581 u52 52),(R Z6752 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3707⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5315 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u38 Z1724 38),(R Z5988 u68 68),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6896,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3877⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5401 u26 26) u90 90),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨(R u38 Z1950 38),(R Z6222 u111 111),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7167 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4825 u76 76)⟩,⟨⟨Z1112,(R Z5559 u109 109),Z1112,Z1112⟩,⟨Z2261,Z6518,Z2261,Z2261⟩,⟨Z3434,(R Z7590 u28 28),Z3434,Z3434⟩,Z5001⟩⟩,⟨⟨⟨Z158,(R (R Z5206 u26 26) u90 90),Z158,Z158⟩,⟨(R u126 Z1535 126),(R Z5800 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2634 u52 52),(R Z6805 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨Z550,(R (R Z5334 u26 26) u90 90),Z550,Z550⟩,⟨Z1773,(R Z6028 u68 68),Z1773,Z1773⟩,⟨(R u121 Z2949 121),(R Z6961 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5427 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z6356,Z2083,Z2083⟩,⟨(R u126 Z3208 126),(R Z7252 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5589 u107 107),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2306,(R Z6566 u28 28),Z2306,Z2306⟩,⟨Z3505,(R Z7696 u28 28),Z3505,Z3505⟩,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5242,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1583,(R Z5837 u109 109),Z1583,Z1583⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6841 u28 28) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3786⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1825,Z6082,Z1825,Z1825⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7044,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R Z943 u23 23),Z5471,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2177,(R Z6412 u28 28),Z2177,Z2177⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩,(R Z4903 u76 76)⟩,⟨⟨(R u120 (R u87 Z1217 87) 120),Z5636,(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6642 u111 111),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3572,(R Z7749 u28 28),Z3572,Z3572⟩,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5152 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1372,Z5696,Z1372,Z1372⟩,⟨(R u80 Z2495 80),(R (R Z6725 u68 68) u101 101),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3647,Z7814,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z421 65),(R Z5294 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1654 u128 128),(R Z5956 u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6880 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3859⟩,⟨⟨Z695,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z695,Z695⟩,⟨Z1897,Z6184,Z1897,Z1897⟩,⟨(R u121 Z3059 121),(R Z7129 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z1076,(R Z5517 u117 117),Z1076,Z1076⟩,⟨Z2249,Z6476,Z2249,Z2249⟩,⟨Z3384,(R Z7549 u111 111),Z3384,Z3384⟩,Z4967⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5192 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1461,Z5772,Z1461,Z1461⟩,⟨Z2585,(R Z6756 u68 68),Z2585,Z2585⟩,Z3713⟩,⟨⟨(R Z491 u90 90),(R (R Z5320 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1741,(R Z5998 u68 68),Z1741,Z1741⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6903,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R Z5406 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z6244,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7204,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4831 u76 76)⟩,⟨⟨Z1121,(R Z5564 u109 109),Z1121,Z1121⟩,⟨Z2280,Z6532,Z2280,Z2280⟩,⟨Z3445,(R (R Z7594 u28 28) u111 111),Z3445,Z3445⟩,(R Z5031 u109 109)⟩⟩,⟨⟨⟨Z163,(R Z5213 u107 107),Z163,Z163⟩,⟨(R u126 Z1546 126),(R Z5810 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2642 116),(R Z6813 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3758⟩,⟨⟨(R Z570 u28 28),(R (R Z5339 u26 26) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1790,Z6032,Z1790,Z1790⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z897,(R Z5435 u109 109),Z897,Z897⟩,⟨(R u121 Z2117 121),(R Z6363 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3229,Z7261,Z3229,Z3229⟩,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z5608 u107 107),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2316,(R Z6580 u101 101),Z2316,Z2316⟩,⟨Z3512,Z7723,Z3512,Z3512⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5254 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1592,(R Z5849 u117 117),Z1592,Z1592⟩,⟨Z2723,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2723,Z2723⟩,Z3803⟩,⟨⟨Z652,(R (R Z5358 u26 26) u90 90),Z652,Z652⟩,⟨Z1833,Z6114,Z1833,Z1833⟩,⟨Z3018,Z7084,Z3018,Z3018⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5480 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2187,Z6424,Z2187,Z2187⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u121 Z1274 121),Z5646,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2390 126),(R (R Z6661 u101 101) u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3591,(R (R Z7754 u28 28) u101 101),Z3591,Z3591⟩,(R Z5088 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5159 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1389,(R Z5703 u117 117),Z1389,Z1389⟩,⟨(R u57 Z2512 57),(R Z6736 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7829,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z428 65),Z5302,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),(R Z5966 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2836,Z6888,Z2836,Z2836⟩,Z3863⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1931 38),(R Z6196 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7134 u28 28) u111 111),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4805 u76 76) u109 109)⟩,⟨⟨Z1082,Z5525,Z1082,Z1082⟩,⟨Z2253,(R Z6496 u28 28),Z2253,Z2253⟩,⟨Z3390,Z7563,Z3390,Z3390⟩,Z4986⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5196 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1472 u30 30),(R Z5784 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2599 116),(R Z6775 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3719⟩,⟨⟨Z515,(R (R Z5325 u26 26) u90 90),Z515,Z515⟩,⟨(R Z1759 u102 102),(R (R Z6006 u68 68) u101 101),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2938 57),Z6909,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3885⟩,⟨⟨(R u1 Z830 1),(R (R Z5411 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1995 7),Z6260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7219,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4839 u76 76)⟩,⟨⟨Z1126,Z5570,Z1126,Z1126⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6542 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3451,Z7623,Z3451,Z3451⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5225,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1557,(R Z5821 u109 109),Z1557,Z1557⟩,⟨(R u116 Z2647 116),(R Z6825 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3763⟩,⟨⟨Z609,(R (R (R Z5344 u26 26) u90 90) u109 109),Z609,Z609⟩,⟨(R (R Z1815 u67 67) u107 107),Z6052,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u121 Z2959 121),(R (R Z6995 u28 28) u101 101),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4483 u109 109)⟩,⟨⟨(R Z913 u84 84),(R Z5446 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2157,Z6382,Z2157,Z2157⟩,⟨(R Z3233 u64 64),Z7274,(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z1194,(R Z5618 u107 107),Z1194,Z1194⟩,⟨Z2348,Z6600,Z2348,Z2348⟩,⟨Z3525,(R Z7737 u28 28),Z3525,Z3525⟩,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5269 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1606,(R Z5865 u117 117),Z1606,Z1606⟩,⟨Z2735,(R Z6852 u68 68),Z2735,Z2735⟩,Z3821⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1843 u52 52),Z6124,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z3022 57),(R Z7089 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4779 u76 76)⟩,⟨⟨Z982,Z5488,Z982,Z982⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨Z3341,Z7508,Z3341,Z3341⟩,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z1282 u90 90),(R Z5668 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2407,(R Z6678 u111 111),Z2407,Z2407⟩,⟨Z3609,(R (R Z7760 u28 28) u111 111),Z3609,Z3609⟩,(R Z5102 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5130 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1359,(R Z5678 u107 107),Z1359,Z1359⟩,⟨Z2427,Z6700,Z2427,Z2427⟩,⟨Z3615,Z7778,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z389 1),(R Z5280 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1637,Z5898,Z1637,Z1637⟩,⟨Z2772,(R Z6864 u68 68),Z2772,Z2772⟩,Z3833⟩,⟨⟨Z686,(R (R (R Z5378 u26 26) u90 90) u117 117),Z686,Z686⟩,⟨(R u116 Z1852 116),Z6136,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z1032,(R Z5499 u117 117),Z1032,Z1032⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨Z3357,(R Z7524 u28 28),Z3357,Z3357⟩,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z5170 u84 84) u109 109),Z35,Z35⟩,⟨Z1427,(R (R Z5757 u107 107) u117 117),Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R Z6748 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨Z462,Z5312,Z462,Z462⟩,⟨(R u65 Z1701 65),(R Z5980 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2856 120),Z6893,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3874⟩,⟨⟨(R u80 Z800 80),(R (R Z5397 u26 26) u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u38 Z1942 38),Z6214,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u116 Z3117 116),Z7154,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R Z4818 u76 76) u109 109)⟩,⟨⟨(R Z1102 u30 30),Z5544,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2258,(R Z6512 u101 101),Z2258,Z2258⟩,⟨Z3427,Z7581,Z3427,Z3427⟩,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5202 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1498,(R (R Z5794 u107 107) u109 109),Z1498,Z1498⟩,⟨Z2629,(R Z6801 u68 68),Z2629,Z2629⟩,Z3735⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R Z5331 u26 26) u90 90) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R Z1764 u102 102),(R Z6016 u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2943 57),(R Z6949 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5422 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2055 u56 56),Z6292,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),Z7244,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5583 u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2297,(R Z6554 u28 28),Z2297,Z2297⟩,⟨Z3500,(R Z7690 u28 28),Z3500,Z3500⟩,(R Z5059 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5231 u117 117),Z268,Z268⟩,⟨(R Z1578 u23 23),(R Z5830 u109 109),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u116 Z2695 116),(R Z6835 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3782⟩,⟨⟨Z625,(R (R Z5350 u26 26) u90 90),Z625,Z625⟩,⟨Z1820,Z6068,Z1820,Z1820⟩,⟨(R u121 Z2964 121),(R (R Z7024 u101 101) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z938 u23 23),(R Z5465 u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2166,Z6406,Z2166,Z2166⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7322 u28 28),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,(R Z4888 u76 76)⟩,⟨⟨(R (R Z1207 u23 23) u56 56),(R Z5626 u109 109),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u62 Z2360 62),(R Z6632 u101 101),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3546,(R Z7744 u28 28),Z3546,Z3546⟩,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5148 u84 84) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1365 u28 28),(R Z5686 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6719 u68 68),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z405 1),(R Z5286 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u80 Z1644 80),(R Z5942 u111 111),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6874 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3841⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u116 Z1861 116),Z6168,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z3048 121),(R Z7118 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1049 u23 23),(R Z5512 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2246,Z6464,Z2246,Z2246⟩,⟨Z3375,(R Z7530 u28 28),Z3375,Z3375⟩,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5186 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5764 u109 109) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2582 u52 52),(R Z6753 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3708⟩,⟨⟨(R Z488 u76 76),(R (R Z5317 u26 26) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1726,(R (R Z5990 u28 28) u68 68),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6897,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3878⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R (R Z5402 u26 26) u90 90),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨(R u7 Z1981 7),(R Z6224 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7184,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4826 u76 76)⟩,⟨⟨Z1114,(R Z5560 u109 109),Z1114,Z1114⟩,⟨Z2262,Z6520,Z2262,Z2262⟩,⟨Z3437,(R (R Z7591 u28 28) u101 101),Z3437,Z3437⟩,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨Z160,(R (R Z5207 u26 26) u90 90),Z160,Z160⟩,⟨(R u126 Z1536 126),(R Z5801 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2635 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨Z555,(R (R Z5335 u26 26) u90 90),Z555,Z555⟩,⟨Z1779,Z6029,Z1779,Z1779⟩,⟨(R u121 Z2950 121),(R Z6972 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z864,Z5430,Z864,Z864⟩,⟨(R u57 Z2086 57),Z6358,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R Z7253 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4866 u76 76)⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5591,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2308,(R Z6568 u28 28),Z2308,Z2308⟩,⟨Z3506,Z7707,Z3506,Z3506⟩,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5243 u117 117),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u87 Z1584 87),Z5842,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R (R Z6842 u28 28) u68 68) u101 101),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3787⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z5355 u26 26) u90 90) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1827,Z6100,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7049,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u87 Z956 87),(R (R Z5473 u107 107) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2183,Z6416,Z2183,Z2183⟩,⟨Z3320,(R Z7357 u28 28),Z3320,Z3320⟩,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u120 Z1223 120),Z5638,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2367 62),(R Z6644 u111 111),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3574,(R Z7750 u28 28),Z3574,Z3574⟩,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5155 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1373,Z5697,Z1373,Z1373⟩,⟨(R u80 Z2498 80),(R Z6726 u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3649,Z7823,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z422 65),Z5296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,(R Z5960 u68 68),Z1659,Z1659⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6884,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3860⟩,⟨⟨Z696,(R (R (R Z5388 u26 26) u90 90) u107 107),Z696,Z696⟩,⟨(R u38 Z1925 38),Z6188,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3069 u107 107),(R Z7130 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨Z1077,Z5522,Z1077,Z1077⟩,⟨Z2250,Z6480,Z2250,Z2250⟩,⟨Z3385,Z7551,Z3385,Z3385⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5193 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1469 u30 30),Z5773,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2586 u52 52),(R Z6757 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3715⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1746,(R Z6000 u68 68),Z1746,Z1746⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6904,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R (R Z5407 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1990 7),Z6248,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7211,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z1123,(R Z5565 u109 109),Z1123,Z1123⟩,⟨Z2282,(R Z6536 u28 28),Z2282,Z2282⟩,⟨Z3446,Z7607,Z3446,Z3446⟩,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨Z164,Z5216,Z164,Z164⟩,⟨(R Z1547 u90 90),(R (R Z5812 u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2644 116),(R Z6814 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3759⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5340 u26 26) u90 90),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1791,Z6040,Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z6988,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨(R u121 Z2119 121),(R Z6364 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3230,(R Z7266 u101 101),Z3230,Z3230⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u87 Z1177 87),Z5610,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2318,Z6584,Z2318,Z2318⟩,⟨Z3519,(R Z7727 u111 111),Z3519,Z3519⟩,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5256,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u87 Z1594 87),Z5852,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2729,(R (R Z6847 u28 28) u68 68),Z2729,Z2729⟩,Z3805⟩,⟨⟨Z657,(R (R (R Z5359 u26 26) u90 90) u117 117),Z657,Z657⟩,⟨Z1836,Z6116,Z1836,Z1836⟩,⟨(R u57 Z3019 57),(R Z7085 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z971,(R Z5482 u109 109),Z971,Z971⟩,⟨Z2188,(R Z6428 u101 101),Z2188,Z2188⟩,⟨Z3333,Z7494,Z3333,Z3333⟩,(R Z4929 u109 109)⟩,⟨⟨(R u121 Z1277 121),(R Z5649 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),(R (R Z6664 u101 101) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,(R (R Z7755 u28 28) u101 101),Z3593,Z3593⟩,(R Z5089 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1390,(R Z5704 u117 117),Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R Z6737 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7843 u111 111),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z431 65),Z5305,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5968 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2839,Z6889,Z2839,Z2839⟩,Z3864⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1933 38),Z6198,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7141,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4812 u76 76)⟩,⟨⟨Z1088,(R Z5528 u117 117),Z1088,Z1088⟩,⟨Z2254,Z6500,Z2254,Z2254⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5198 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1484,(R Z5785 u117 117),Z1484,Z1484⟩,⟨(R u116 Z2602 116),(R Z6794 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3722⟩,⟨⟨Z519,(R (R Z5326 u26 26) u90 90),Z519,Z519⟩,⟨(R Z1760 u102 102),(R (R Z6008 u68 68) u101 101),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2939 57),(R Z6911 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z6268,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),Z7222,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z1127,Z5571,Z1127,Z1127⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6544 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3454,(R Z7633 u28 28),Z3454,Z3454⟩,Z5040⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5226 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1560,(R Z5822 u109 109),Z1560,Z1560⟩,⟨(R u116 Z2649 116),(R (R Z6829 u28 28) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3775⟩,⟨⟨Z615,(R (R Z5345 u26 26) u90 90),Z615,Z615⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6056,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2960 121),(R Z6996 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4559 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5447,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2159,Z6386,Z2159,Z2159⟩,⟨(R Z3234 u64 64),(R Z7278 u101 101),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨Z1199,(R Z5619 u107 107),Z1199,Z1199⟩,⟨(R u62 Z2351 62),Z6602,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3528,(R Z7740 u28 28),Z3528,Z3528⟩,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5273 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5868,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2738,(R Z6856 u68 68),Z2738,Z2738⟩,Z3823⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1845,Z6126,Z1845,Z1845⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5489,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2206,Z6436,Z2206,Z2206⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z1341,Z5670,Z1341,Z1341⟩,⟨Z2408,(R Z6680 u111 111),Z2408,Z2408⟩,⟨Z3610,(R (R Z7763 u28 28) u111 111),Z3610,Z3610⟩,(R (R Z5107 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5132 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1360,(R Z5679 u107 107),Z1360,Z1360⟩,⟨Z2454,(R Z6708 u111 111),Z2454,Z2454⟩,⟨Z3616,Z7787,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z392 1),(R Z5283 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u80 Z1638 80),Z5910,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 Z2777 62),(R Z6865 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩,⟨⟨Z687,(R (R Z5380 u26 26) u90 90),Z687,Z687⟩,⟨Z1855,Z6144,Z1855,Z1855⟩,⟨(R u57 Z3034 57),Z7103,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨(R Z1044 u23 23),Z5502,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2243,(R Z6456 u28 28),Z2243,Z2243⟩,⟨Z3359,(R (R Z7525 u28 28) u101 101),Z3359,Z3359⟩,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5171 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5759 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),(R Z6750 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z473,(R (R Z5313 u26 26) u90 90),Z473,Z473⟩,⟨Z1712,(R Z5984 u68 68),Z1712,Z1712⟩,⟨(R u120 (R u87 Z2858 87) 120),Z6894,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z3875⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R (R Z5398 u26 26) u90 90),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨(R u38 Z1945 38),Z6218,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z3120 u128 128),(R Z7158 u101 101),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4821 u76 76)⟩,⟨⟨Z1103,Z5549,Z1103,Z1103⟩,⟨Z2259,Z6514,Z2259,Z2259⟩,⟨Z3428,Z7584,Z3428,Z3428⟩,Z4995⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5203 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1499,(R (R Z5795 u107 107) u109 109),Z1499,Z1499⟩,⟨Z2631,(R Z6802 u68 68),Z2631,Z2631⟩,Z3737⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1765,(R (R Z6018 u68 68) u111 111),Z1765,Z1765⟩,⟨(R u57 Z2945 57),Z6955,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5423 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u120 Z2073 120),Z6350,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3206 126),(R Z7248 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z5586,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2299,(R Z6556 u28 28),Z2299,Z2299⟩,⟨Z3501,(R (R Z7691 u28 28) u101 101),Z3501,Z3501⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5239 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1579 u23 23),(R Z5831 u109 109),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6839 u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩,⟨⟨Z631,(R (R Z5351 u26 26) u90 90),Z631,Z631⟩,⟨Z1822,Z6070,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7040,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z940 u23 23),Z5466,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z3317,(R Z7337 u101 101),Z3317,Z3317⟩,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u87 Z1210 87),(R (R Z5628 u109 109) u117 117),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6634,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3547,(R (R Z7745 u28 28) u111 111),Z3547,Z3547⟩,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5149 u84 84) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1368,Z5691,Z1368,Z1368⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6720 u68 68),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z415 65),(R Z5287 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u80 Z1646 80),Z5950,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 Z2790 62),(R (R Z6875 u68 68) u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1866 u68 68),Z6172,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z3055 121),Z7124,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1051 87),(R Z5513 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2247,Z6468,Z2247,Z2247⟩,⟨Z3378,Z7547,Z3378,Z3378⟩,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5188 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5766 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2583 u52 52),(R (R Z6754 u28 28) u68 68),(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3710⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u38 Z1729 38),(R (R Z5992 u28 28) u68 68),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6898 u111 111),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3879⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z5403 u26 26) u90 90),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u7 Z1984 7),Z6232,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7202,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4828 u76 76)⟩,⟨⟨Z1118,(R Z5561 u109 109),Z1118,Z1118⟩,⟨Z2264,(R Z6522 u111 111),Z2264,Z2264⟩,⟨Z3439,(R Z7592 u28 28),Z3439,Z3439⟩,(R Z5022 u107 107)⟩⟩,⟨⟨⟨Z161,Z5210,Z161,Z161⟩,⟨(R u126 Z1541 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2637 u52 52),(R Z6810 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3756⟩,⟨⟨Z561,(R (R (R Z5336 u26 26) u90 90) u117 117),Z561,Z561⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R u121 Z2951 121),(R Z6976 u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z877,Z5431,Z877,Z877⟩,⟨(R u57 Z2089 57),Z6360,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7254 u28 28) u111 111),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5596,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2310,Z6572,Z2310,Z2310⟩,⟨Z3509,Z7708,Z3509,Z3509⟩,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5248,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1586,Z5845,Z1586,Z1586⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6843 u28 28) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3789⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5356 u26 26) u90 90),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1829,Z6104,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7082,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4750 u76 76)⟩,⟨⟨Z958,(R Z5475 u107 107),Z958,Z958⟩,⟨Z2185,Z6420,Z2185,Z2185⟩,⟨Z3322,(R Z7358 u28 28),Z3322,Z3322⟩,(R Z4914 u84 84)⟩,⟨⟨Z1235,(R Z5639 u117 117),Z1235,Z1235⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6652,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3575,(R (R Z7751 u28 28) u111 111),Z3575,Z3575⟩,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5156 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6734 u68 68),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3651,(R Z7824 u111 111),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z424 65),(R Z5299 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),(R Z5962 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),Z6885,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩,⟨⟨Z703,(R (R (R Z5389 u26 26) u90 90) u107 107),Z703,Z703⟩,⟨(R u38 Z1928 38),Z6192,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3071,(R Z7132 u28 28),Z3071,Z3071⟩,(R Z4799 u76 76)⟩,⟨⟨Z1079,(R Z5523 u107 107),Z1079,Z1079⟩,⟨Z2251,(R Z6484 u111 111),Z2251,Z2251⟩,⟨Z3386,Z7557,Z3386,Z3386⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5194 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1470 u30 30),Z5777,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2589 116),(R Z6760 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3716⟩,⟨⟨Z503,(R (R Z5322 u26 26) u90 90),Z503,Z503⟩,⟨Z1752,(R Z6002 u68 68),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6905,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6252,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3181 62),Z7216,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4836 u76 76)⟩,⟨⟨Z1124,Z5567,Z1124,Z1124⟩,⟨Z2285,(R Z6538 u28 28),Z2285,Z2285⟩,⟨Z3447,Z7608,Z3447,Z3447⟩,(R Z5035 u109 109)⟩⟩,⟨⟨⟨Z166,Z5221,Z166,Z166⟩,⟨Z1553,(R Z5816 u107 107),Z1553,Z1553⟩,⟨(R u116 Z2645 116),(R Z6818 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5342 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6046,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2957 121),(R Z6993 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5439 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6368,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3231,Z7267,Z3231,Z3231⟩,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1182,Z5615,Z1182,Z1182⟩,⟨Z2319,Z6586,Z2319,Z2319⟩,⟨Z3522,(R Z7733 u28 28),Z3522,Z3522⟩,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5257,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 Z1597 87),(R Z5858 u117 117),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2731,(R Z6849 u68 68),Z2731,Z2731⟩,Z3806⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5361 u26 26) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1839 u52 52),Z6118,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3020 57),Z7087,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4772 u76 76)⟩,⟨⟨Z973,(R Z5486 u109 109),Z973,Z973⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨Z3337,Z7497,Z3337,Z3337⟩,Z4935⟩,⟨⟨(R u121 Z1279 121),(R Z5663 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,(R Z6672 u101 101),Z2402,Z2402⟩,⟨Z3595,(R (R Z7758 u28 28) u101 101),Z3595,Z3595⟩,(R (R Z5093 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5163 u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1391,Z5707,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨Z440,Z5306,Z440,Z440⟩,⟨(R u65 Z1694 65),(R Z5974 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2848 u23 23) u56 56),Z6890,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1934 38),Z6200,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7146 u101 101),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4813 u76 76)⟩,⟨⟨Z1089,Z5530,Z1089,Z1089⟩,⟨Z2255,Z6502,Z2255,Z2255⟩,⟨Z3422,Z7570,Z3422,Z3422⟩,Z4990⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1495,Z5788,Z1495,Z1495⟩,⟨Z2611,(R Z6795 u68 68),Z2611,Z2611⟩,Z3729⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z5327 u26 26) u90 90),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R Z1761 u102 102),(R Z6010 u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2940 57),Z6912,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z6272 u101 101),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z7223,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4841 u76 76) u109 109)⟩,⟨⟨Z1128,Z5579,Z1128,Z1128⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6548 u28 28) u101 101),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3458,Z7639,Z3458,Z3458⟩,Z5041⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5227 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1563,(R Z5823 u109 109),Z1563,Z1563⟩,⟨Z2665,(R Z6831 u68 68),Z2665,Z2665⟩,Z3776⟩,⟨⟨Z620,(R (R Z5346 u26 26) u90 90),Z620,Z620⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6057,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2961 121),(R Z6997 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4603 u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5448,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2161,(R Z6392 u111 111),Z2161,Z2161⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7279 u101 101),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R Z1203 u23 23),(R Z5623 u107 107),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u62 Z2354 62),Z6610,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,(R Z7741 u28 28),Z3531,Z3531⟩,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5276,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5871 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2740,(R (R Z6857 u68 68) u101 101),Z2740,Z2740⟩,Z3824⟩,⟨⟨(R u80 Z682 80),(R (R Z5375 u26 26) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1846,Z6128,Z1846,Z1846⟩,⟨(R u57 Z3030 57),Z7091,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5492,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2207,(R Z6438 u111 111),Z2207,Z2207⟩,⟨Z3352,Z7515,Z3352,Z3352⟩,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z1352,Z5671,Z1352,Z1352⟩,⟨Z2413,Z6688,Z2413,Z2413⟩,⟨Z3611,(R Z7765 u28 28),Z3611,Z3611⟩,(R Z5110 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5134 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1363 u28 28),(R (R Z5683 u109 109) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,(R Z6713 u68 68),Z2459,Z2459⟩,⟨Z3619,(R Z7791 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z398 1),(R Z5284 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u80 Z1640 80),Z5922,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6866 u68 68) u111 111),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3837⟩,⟨⟨(R u80 Z689 80),(R (R Z5381 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u116 Z1856 116),(R Z6148 u101 101),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z3045 121),Z7107,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨(R Z1046 u23 23),(R Z5505 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2244,Z6460,Z2244,Z2244⟩,⟨Z3372,(R Z7526 u28 28),Z3372,Z3372⟩,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5176 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5760 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,(R Z6751 u68 68),Z2560,Z2560⟩,Z3696⟩,⟨⟨Z484,(R (R Z5314 u26 26) u90 90),Z484,Z484⟩,⟨(R u38 Z1723 38),(R Z5986 u68 68),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 (R u87 Z2860 87) 120),(R Z6895 u101 101),(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,Z3876⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨(R u38 Z1949 38),Z6220,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z3124,Z7163,Z3124,Z3124⟩,(R (R Z4822 u76 76) u117 117)⟩,⟨⟨Z1108,(R Z5558 u107 107),Z1108,Z1108⟩,⟨Z2260,Z6516,Z2260,Z2260⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩,Z5000⟩⟩,⟨⟨⟨Z155,(R (R (R Z5204 u26 26) u90 90) u117 117),Z155,Z155⟩,⟨(R u126 Z1530 126),(R Z5796 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2632,(R (R Z6803 u68 68) u111 111),Z2632,Z2632⟩,Z3738⟩,⟨⟨Z548,(R (R Z5333 u26 26) u90 90),Z548,Z548⟩,⟨Z1768,(R (R Z6020 u68 68) u111 111),Z1768,Z1768⟩,⟨(R u57 Z2948 57),Z6958,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5426,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6352,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3207 126),(R (R Z7251 u28 28) u101 101),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4861 u76 76)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5588,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2304,(R (R Z6558 u28 28) u111 111),Z2304,Z2304⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5240,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1580,(R (R Z5833 u109 109) u117 117),Z1580,Z1580⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6840 u28 28) u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3784⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5353 u26 26) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1823,(R Z6080 u101 101),Z1823,Z1823⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4741 u76 76)⟩,⟨⟨(R Z942 u23 23),Z5468,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2173,(R Z6410 u28 28),Z2173,Z2173⟩,⟨Z3318,(R Z7354 u28 28),Z3318,Z3318⟩,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R u120 (R u87 Z1212 87) 120),(R Z5631 u109 109),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u62 Z2364 62),Z6638,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,(R (R Z7748 u28 28) u101 101),Z3550,Z3550⟩,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5151 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1369,Z5692,Z1369,Z1369⟩,⟨(R u80 Z2493 80),(R Z6723 u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3645,Z7808,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5288 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1649 80),(R Z5954 u68 68),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6878 u68 68) u111 111),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3858⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u38 Z1879 38),Z6180,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3057 121),(R Z7128 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5516,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2248,(R Z6472 u101 101),Z2248,Z2248⟩,⟨Z3382,Z7548,Z3382,Z3382⟩,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5189 u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5767 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2584 u52 52),(R Z6755 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3712⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5319 u26 26) u90 90) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1740,(R Z5996 u68 68),Z1740,Z1740⟩,⟨(R u120 Z2914 120),Z6900,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3880⟩,⟨⟨Z811,(R (R (R Z5404 u26 26) u90 90) u117 117),Z811,Z811⟩,⟨(R u7 Z1986 7),Z6240,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7203,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z1119,(R (R Z5562 u109 109) u117 117),Z1119,Z1119⟩,⟨Z2279,(R Z6524 u111 111),Z2279,Z2279⟩,⟨Z3443,(R Z7593 u28 28),Z3443,Z3443⟩,(R Z5028 u107 107)⟩⟩,⟨⟨⟨Z162,Z5212,Z162,Z162⟩,⟨(R u126 Z1542 126),(R Z5806 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2640 116),(R Z6811 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3757⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5338 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1788,Z6031,Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z6978,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5434 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2095 57),(R Z6362 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7256 u28 28),Z3211,Z3211⟩,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z5597,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2313,Z6576,Z2313,Z2313⟩,⟨Z3510,Z7714,Z3510,Z3510⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5249 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u87 Z1588 87),(R Z5848 u117 117),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6844 u28 28) u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3801⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5357 u26 26) u90 90),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7083,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u87 Z961 87),(R Z5479 u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2186,Z6422,Z2186,Z2186⟩,⟨Z3325,Z7489,Z3325,Z3325⟩,(R Z4920 u84 84)⟩,⟨⟨(R u57 Z1248 57),Z5642,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),(R Z6656 u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,(R Z7753 u28 28),Z3579,Z3579⟩,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1388,Z5701,Z1388,Z1388⟩,⟨(R u57 Z2509 57),(R Z6735 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3653,(R Z7827 u111 111),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z427 65),Z5301,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),(R Z5964 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,Z3862⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1929 38),(R Z6194 u28 28),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7133 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4800 u76 76)⟩,⟨⟨Z1080,(R Z5524 u109 109),Z1080,Z1080⟩,⟨Z2252,Z6492,Z2252,Z2252⟩,⟨Z3388,(R Z7561 u111 111),Z3388,Z3388⟩,Z4984⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5195 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1471 u30 30),Z5781,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2598 116),(R (R Z6769 u28 28) u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3718⟩,⟨⟨Z514,(R (R (R Z5323 u26 26) u90 90) u117 117),Z514,Z514⟩,⟨Z1758,(R Z6004 u68 68),Z1758,Z1758⟩,⟨(R (R u120 Z2928 120) u128 128),Z6906,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z3884⟩,⟨⟨(R u1 Z828 1),(R (R Z5410 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1993 7),(R Z6256 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),(R Z7217 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4837 u76 76)⟩,⟨⟨Z1125,(R Z5568 u117 117),Z1125,Z1125⟩,⟨(R Z2289 u107 107),(R Z6540 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3449,Z7614,Z3449,Z3449⟩,Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1554,(R Z5817 u109 109),Z1554,Z1554⟩,⟨(R u116 Z2646 116),(R (R Z6819 u28 28) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩,⟨⟨Z599,(R (R (R Z5343 u26 26) u90 90) u107 107),Z599,Z599⟩,⟨(R (R Z1814 u67 67) u103 103),Z6048,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2958 121),(R Z6994 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5444,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R Z3232 u64 64),Z7268,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z1193,(R (R Z5617 u107 107) u109 109),Z1193,Z1193⟩,⟨Z2320,(R Z6592 u111 111),Z2320,Z2320⟩,⟨Z3524,(R Z7734 u28 28),Z3524,Z3524⟩,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5268 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1602 u79 79),(R Z5859 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2732,(R Z6851 u68 68),Z2732,Z2732⟩,Z3818⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5362 u26 26) u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1842 u52 52),Z6120,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z976,(R Z5487 u109 109),Z976,Z976⟩,⟨Z2196,Z6432,Z2196,Z2196⟩,⟨Z3339,(R Z7502 u28 28),Z3339,Z3339⟩,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u121 Z1280 121),Z5665,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,Z6674,Z2404,Z2404⟩,⟨Z3608,(R Z7759 u28 28),Z3608,Z3608⟩,(R Z5097 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5164 u84 84) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1392,(R (R Z5753 u107 107) u109 109),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z6739 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3671⟩,⟨⟨Z453,(R Z5308 u117 117),Z453,Z453⟩,⟨(R u65 Z1695 65),(R Z5976 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z6891 u28 28),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1936 38),Z6208,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z3105 116),Z7147,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4816 u76 76)⟩,⟨⟨(R Z1098 u30 30),Z5531,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,⟨Z3424,Z7574,Z3424,Z3424⟩,Z4992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1496,(R (R Z5790 u107 107) u109 109),Z1496,Z1496⟩,⟨Z2613,(R (R Z6796 u28 28) u68 68),Z2613,Z2613⟩,Z3732⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z5328 u26 26) u90 90),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1762,(R Z6012 u68 68),Z1762,Z1762⟩,⟨(R u57 Z2941 57),Z6913,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5417 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z6280,Z2030,Z2030⟩,⟨(R u126 Z3199 126),Z7227,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4842 u76 76)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5580,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6550 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3489,(R Z7648 u28 28),Z3489,Z3489⟩,Z5050⟩⟩,⟨⟨⟨Z247,Z5228,Z247,Z247⟩,⟨Z1566,(R Z5827 u109 109),Z1566,Z1566⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6832 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3778⟩,⟨⟨Z621,(R (R Z5347 u26 26) u90 90),Z621,Z621⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R u121 Z2962 121),(R Z7000 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4623 u109 109)⟩,⟨⟨Z917,Z5452,Z917,Z917⟩,⟨Z2162,Z6400,Z2162,Z2162⟩,⟨(R Z3259 u128 128),Z7283,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),(R Z5624 u107 107),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6614,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3534,(R (R Z7742 u28 28) u101 101),Z3534,Z3534⟩,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5277 u107 107) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5874 u68 68),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2741,(R Z6858 u68 68),Z2741,Z2741⟩,Z3825⟩,⟨⟨Z683,(R (R Z5376 u26 26) u90 90),Z683,Z683⟩,⟨(R u116 Z1847 116),(R Z6130 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3031 57),(R Z7092 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5495 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2210,(R Z6440 u111 111),Z2210,Z2210⟩,⟨Z3353,Z7518,Z3353,Z3353⟩,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z1353,(R Z5673 u107 107),Z1353,Z1353⟩,⟨Z2417,(R Z6690 u111 111),Z2417,Z2417⟩,⟨Z3613,(R (R Z7767 u28 28) u111 111),Z3613,Z3613⟩,(R (R Z5111 u84 84) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24929 ok24929)
