import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s24770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8633895967397272535068) (lf 57349) (lf 57349)) (node (lf 3020251149) (lf 128657893703766) (lf 3020251149) (lf 3020251149)) (node (lf 1728659) (lf 7969885229540465754124) (lf 1728659) (lf 1728659)) (lf 3211535)) (node (node (lf 80999653353768227677749252) (lf 8412580083304722071596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 1103503964563554326) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859683) (lf 828755801064947750) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 10537312403) (lf 125351037157428) (lf 10537312403) (lf 10537312403)) (node (lf 6644342851) (lf 1103503968992739416) (lf 6644342851) (lf 6644342851)) (node (lf 15638257893) (lf 1044943977549987910) (lf 15638257893) (lf 15638257893)) (lf 3408255)) (node (node (lf 6375596055) (lf 125351037157434) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 7305658325498614562824) (lf 57730333810761) (lf 57730333810761)) (lf 958565) (lf 123158187737095))) (node (node (node (lf 1597575) (lf 7822320292945868685340) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1103464381204840456) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 7305793440084505690132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244315)) (node (node (lf 1187975) (lf 1026915279752052780) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 134704670638112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731139264581) (lf 7969849215037097885734) (lf 57731139264581) (lf 57731139264581)) (lf 3408215)) (node (node (lf 819742003734659206) (lf 100061329965110) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940565910847266820) (lf 8190984947447971807240) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13355938164705535279146) (lf 7969885260326791331908) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1026906483658555403)) (node (node (lf 11476983971) (lf 8412670166292385923136) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 909828288926007304) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986667575) (lf 1026937269984591883))) (node (node (node (lf 4630683653) (lf 9150611967044938924060) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 1103463281961631756) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 7305676347593705472022) (lf 66526426882121) (lf 66526426882121)) (lf 3326251)) (node (node (lf 2214731789) (lf 1026920777309929524) (lf 2214731789) (lf 2214731789)) (node (lf 12684992669) (lf 1103500667370799146) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 7969849217236121141290) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 118759605043336) (lf 9150485880549023481910) (lf 118759605043336) (lf 118759605043336)) (node (lf 47833655337027) (lf 8781316786604770230280) (lf 47833655337027) (lf 47833655337027)) (lf 13503516619794991923246) (lf 1026915279751708683)) (node (node (lf 30239724199971) (lf 1008922878185996360) (lf 30239724199971) (lf 30239724199971)) (node (lf 1605772) (lf 7453376393276635529224) (lf 1605772) (lf 1605772)) (lf 893021) (lf 136354475368568))) (node (node (node (lf 1630343) (lf 819749695953223724) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1103490770289606676) (lf 1466419) (lf 1466419)) (node (lf 14161633435) (lf 891813891624452122) (lf 14161633435) (lf 14161633435)) (lf 3506491)) (node (node (lf 1812127763) (lf 1026926274868150324) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 134702925742142) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394278) (lf 882809992917844030) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)) (node (node (lf 103914386186381) (lf 123158187737146) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 7305604282303086018568) (lf 44535120453701) (lf 44535120453701)) (lf 811091) (lf 128651921014836)) (node (node (lf 860169) (lf 8634112164368642523208) (lf 860169) (lf 860169)) (node (lf 16040714439) (lf 6125012663782550487052) (lf 16040714439) (lf 16040714439)) (lf 3350935) (lf 8486276978811053899804)))) (node (node (node (node (lf 155655) (lf 123155771768860) (lf 155655) (lf 155655)) (node (lf 103915728511147) (lf 1117019159478976598) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972254741) (lf 8781623033578455236620) (lf 48933972254741) (lf 48933972254741)) (lf 3326223)) (node (node (lf 95118293082253) (lf 7822320301741961707564) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091763) (lf 1103473178505953306) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913024035) (lf 7969786164642314584102) (lf 6913024035) (lf 6913024035)) (lf 3178833)) (node (node (lf 14295474325) (lf 125359358771252) (lf 14295474325) (lf 14295474325)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 122058139484240) (lf 15638257865) (lf 15638257865)) (lf 100064618266635)) (node (node (lf 12819095703) (lf 128657893703738) (lf 12819095703) (lf 12819095703)) (node (lf 99135754527523827993837576) (lf 8560036922513145774088) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 2007269) (lf 1026926277217255488))) (node (node (node (lf 1335443) (lf 8486403079600620503068) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1103475376321282056) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 8560181044298291658772) (lf 52232775720983) (lf 52232775720983)) (lf 3490077)) (node (node (lf 1302667) (lf 1117015864433901612) (lf 1302667) (lf 1302667)) (node (lf 12953526455) (lf 1103478676869480486) (lf 12953526455) (lf 12953526455)) (node (lf 7047258181) (lf 882796791798988838) (lf 7047258181) (lf 7047258181)) (lf 3277145)) (node (node (lf 12416376969) (lf 1053942375476838454) (lf 12416376969) (lf 12416376969)) (node (lf 125908377182403) (lf 5682263782215928414216) (lf 125908377182403) (lf 125908377182403)) (node (lf 130857656139978) (lf 972886377069412422) (lf 130857656139978) (lf 130857656139978)) (lf 1116978477548142603)) (node (node (lf 1017911383730471075) (lf 123158187917376) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1663051) (lf 1044936277747367944) (lf 1663051) (lf 1663051)) (lf 136356019617974) (lf 1117009265149542484))) (node (node (node (lf 13221568645) (lf 94561892728876) (lf 13221568645) (lf 13221568645)) (node (lf 4362477613) (lf 134702523580428) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 7969849206241004863510) (lf 136904298930389) (lf 136904298930389)) (lf 3424565)) (node (node (lf 3288473609) (lf 109955995090996) (lf 3288473609) (lf 3288473609)) (node (lf 4362592315) (lf 1103490772168654896) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 891813893100847152) (lf 128108608643271) (lf 128108608643271)) (lf 3309935)) (node (node (lf 10671595675) (lf 8486457137089800208438) (lf 10671595675) (lf 10671595675)) (node (lf 56630687948871) (lf 6272568599774962565128) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 105557411659787)) (node (node (lf 819750800901554310) (lf 9150539933640156676168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 8560181037701221892104) (lf 6376005711) (lf 6376005711)) (lf 7449862207) (lf 1117019160485757030))) (node (node (node (lf 13490069641) (lf 864785690750566444) (lf 13490069641) (lf 13490069641)) (node (lf 3959873587) (lf 1103509461987557396) (lf 3959873587) (lf 3959873587)) (node (lf 14094516378) (lf 792724797103849504) (lf 14094516378) (lf 14094516378)) (lf 3408193)) (node (node (lf 12013707411) (lf 954873077803057204) (lf 12013707411) (lf 12013707411)) (node (lf 106115691421873) (lf 1103500669115629636) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 1044939579503476798) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 103364630364300) (lf 1116998268757737530) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933703852103) (lf 792708304429383688) (lf 48933703852103) (lf 48933703852103)) (lf 2023669) (lf 900819990092513334)) (node (node (lf 90067113590792198824411146) (lf 1026937269984608340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010252492816) (lf 101164465258508) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3383707) (lf 864776894657495068)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379562406379015110684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103365905588394) (lf 1117019166458445926) (lf 103365905588394) (lf 103365905588394)) (node (lf 102762974708232082422267924) (lf 747678904554356756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3162391)) (node (node (lf 10537246853) (lf 8486403088396713525292) (lf 10537246853) (lf 10537246853)) (node (lf 105015777091735) (lf 1103489671180615706) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 891813892429758502) (lf 15369789603) (lf 15369789603)) (lf 3293521)) (node (node (lf 1237015) (lf 1035953265466703924) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 6124949611188743929864) (lf 15235375299) (lf 15235375299)) (node (lf 16712016073) (lf 1071975470918910040) (lf 16712016073) (lf 16712016073)) (lf 85765799510027)) (node (node (lf 35736342732817) (lf 1117019159478976570) (lf 35736342732817) (lf 35736342732817)) (node (lf 128107668906183) (lf 7231916385199915925512) (lf 128107668906183) (lf 128107668906183)) (lf 8121147495) (lf 123158725189704))) (node (node (node (lf 872488965) (lf 123155771998236) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1103489669972656136) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 693636808134836246) (lf 52232641372183) (lf 52232641372183)) (lf 3277089)) (node (node (lf 1433735) (lf 9150620983040286703660) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 1103490771497566246) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099005867797004484) (lf 909818389563260966) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3391845)) (node (node (lf 14563844233) (lf 8412580088802280210486) (lf 14563844233) (lf 14563844233)) (node (lf 125908377215173) (lf 828743704423596040) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315742821) (lf 8560289158177139441734) (lf 7315742821) (lf 7315742821)) (lf 94561892663303)) (node (node (lf 434221) (lf 1053965470992777280) (lf 434221) (lf 434221)) (node (lf 1663171) (lf 855758701360300040) (lf 1663171) (lf 1663171)) (lf 1693419988264583256) (lf 136348502523990))) (node (node (node (lf 1105927) (lf 94563771777068) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 1103509461450686476) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930377) (lf 8191246163922941165590) (lf 136904298930377) (lf 136904298930377)) (lf 3408183)) (node (node (lf 5436219409) (lf 125351036928052) (lf 5436219409) (lf 5436219409)) (node (lf 106115691372703) (lf 134703329247300) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805324288199) (lf 7969849220534656024624) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 1286173) (lf 1026920777310191670) (lf 1286173) (lf 1286173)) (node (lf 127007083520195) (lf 7305586267904576503816) (lf 127007083520195) (lf 127007083520195)) (lf 1949928) (lf 15032811527)) (node (node (lf 401447) (lf 1053952271081717832) (lf 401447) (lf 401447)) (node (lf 7449731147) (lf 8191327221019652587528) (lf 7449731147) (lf 7449731147)) (lf 210014103650366) (lf 6715389547731715719196))) (node (node (node (lf 221195) (lf 1026915279751823404) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 1103473178237517846) (lf 12282388643) (lf 12282388643)) (node (lf 15101321423) (lf 91264834125856) (lf 15101321423) (lf 15101321423)) (lf 3178821)) (node (node (lf 14161207443) (lf 1035937872303685684) (lf 14161207443) (lf 14161207443)) (node (lf 106115624304824) (lf 1103503967784779846) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274597) (lf 972885284000301124) (lf 7047274597) (lf 7047274597)) (lf 3391869)) (node (node (lf 2214846491) (lf 1026930672914726970) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 74772159660040) (lf 48933166964745) (lf 48933166964745)) (lf 2023651) (lf 116553870163979)) (node (node (lf 783720904639398026) (lf 1053965472334954580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 747674509326467084) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 1035913683047710748)))) (node (node (node (node (lf 1335429) (lf 8412580074508629049372) (lf 1335429) (lf 1335429)) (node (lf 103365905588364) (lf 9150639029324633423974) (lf 103365905588364) (lf 103365905588364)) (node (lf 117112149942421) (lf 7305703368091958116372) (lf 117112149942421) (lf 117112149942421)) (lf 3293463)) (node (node (lf 647179) (lf 8412670155297269645356) (lf 647179) (lf 647179)) (node (lf 105015642841239) (lf 16443179040) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442819) (lf 999900283486847014) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 10256777044239291965446) (lf 1117019159478976564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55531042054213) (lf 7231754255613330292744) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084331) (lf 891817185193279550) (lf 61030211084331) (lf 61030211084331)) (lf 85770967367708)) (node (node (lf 1335331) (lf 1008916280579260480) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 8560081958509419560968) (lf 119310502109321) (lf 119310502109321)) (lf 974935) (lf 1117002667811340360))) (node (node (node (lf 1409392645) (lf 1053965468576858140) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1103500665089097736) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 828753600967917590) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162411)) (node (node (lf 1695919) (lf 900819985864507444) (lf 1695919) (lf 1695919)) (node (lf 1414164371814563866) (lf 1103512761730449446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 8781623047872106397734) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 118757323341960) (lf 7822320307239519846454) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369543813) (lf 7453151213295266594824) (lf 15369543813) (lf 15369543813)) (lf 7449960551) (lf 94563771711499)) (node (node (lf 6778429485) (lf 9150611986836148224064) (lf 6778429485) (lf 6778429485)) (node (lf 1654980) (lf 7305793433487435923464) (lf 1654980) (lf 1654980)) (lf 1121531563521933496) (lf 126458870415371))) (node (node (node (lf 581639) (lf 1116987273641361452) (lf 581639) (lf 581639)) (node (lf 12953460909) (lf 1103475377126588436) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 101165404782618) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 1204243) (lf 900825483422728244) (lf 1204243) (lf 1204243)) (node (lf 105565935485086) (lf 134704671424600) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805726941383) (lf 909823887121399856) (lf 135805726941383) (lf 135805726941383)) (lf 3539315)) (node (node (lf 15944730714125) (lf 1117015865104990262) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035937878814244998) (lf 8191029983444245594120) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1900720) (lf 125351036878855)) (node (node (lf 7046832167) (lf 1053965471529648200) (lf 7046832167) (lf 7046832167)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (lf 3195139) (lf 7822194192156302082076))) (node (node (node (lf 1269899) (lf 7379562415175108132908) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703188) (lf 1103489670912180246) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101313240) (lf 972881979022753824) (lf 15101313240) (lf 15101313240)) (lf 3162439)) (node (node (lf 1220629) (lf 1026937269984591924) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 134704670638160) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 909835988728627270) (lf 66527500738633) (lf 66527500738633)) (lf 3506557)) (node (node (lf 2080595991) (lf 1026937269984591930) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 6494001586253917896712) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 128649974464523)) (node (node (lf 1053937981793255562) (lf 9150621005030519259220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1745107) (lf 855785093665898508) (lf 1745107) (lf 1745107)) (lf 3244301) (lf 819740899860201500))))) (node (node (node (node (node (lf 90117) (lf 9150404801462079504412) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 136354475212886) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 972854491232206860) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 9887580933094851559428) (lf 8486367059599694495788) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503578662) (lf 1103509462121775126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3490121)) (node (node (lf 14295408787) (lf 126450683002932) (lf 14295408787) (lf 14295408787)) (node (lf 5033746499) (lf 1103509466550960216) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 972888582535184458) (lf 136904835916005) (lf 136904835916005)) (lf 3441023)) (node (node (lf 10671579287) (lf 136347495612474) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 7453232278088559411208) (lf 48933703852041) (lf 48933703852041)) (lf 958549) (lf 123158188318784))) (node (node (node (lf 1204363) (lf 900805693153017884) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1103466580228128776) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 882786896194338836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277083)) (node (node (lf 1302673) (lf 1026943871886327852) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 134705744511008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930162520133) (lf 8191210143922015158310) (lf 59930162520133) (lf 59930162520133)) (lf 3424599)) (node (node (lf 10134659209) (lf 123157516599350) (lf 10134659209) (lf 10134659209)) (node (lf 117111478853827) (lf 8559919828922833928200) (lf 117111478853827) (lf 117111478853827)) (node (lf 13355929156955920744490) (lf 972885277557784644) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1035913685262712860)) (node (node (lf 12013854883) (lf 8486457142587358347328) (lf 12013854883) (lf 12013854883)) (node (lf 1044945627757707400) (lf 101164197216264) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16712130791) (lf 1035944471588290644))) (node (node (node (lf 565253) (lf 9150620974244193681436) (lf 565253) (lf 565253)) (node (lf 16040583343) (lf 1103464381473275916) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 101165136740374) (lf 66526426865737) (lf 66526426865737)) (lf 3309873)) (node (node (lf 3288473613) (lf 1035927976698888244) (lf 3288473613) (lf 3288473613)) (node (lf 105565801250972) (lf 1103509463463952426) (lf 105565801250972) (lf 105565801250972)) (node (lf 108203214782563847118798918) (lf 8781505956480817807402) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457387)) (node (node (lf 1269787) (lf 954863182332723254) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 5682272789415183171592) (lf 47834058006599) (lf 47834058006599)) (lf 16040943847) (lf 1116987273641295883)) (node (node (lf 88859811120685952352403462) (lf 8412670170690432434248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 891787498379329544) (lf 1695823) (lf 1695823)) (lf 208914994790492) (lf 1035953265466703883))) (node (node (node (lf 1122313) (lf 1008906383632285740) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1103492969312894996) (lf 3691421747) (lf 3691421747)) (node (lf 14899888330) (lf 972878684917268506) (lf 14899888330) (lf 14899888330)) (lf 3522875)) (node (node (lf 5570224147) (lf 1035933474257109044) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028272) (lf 1103500668712976446) (lf 175926223028272) (lf 175926223028272)) (node (lf 8781695141208057757862) (lf 891817192172601406) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3449251)) (node (node (lf 103914386137229) (lf 1026926274868150330) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 7453178234893030866952) (lf 48933166964805) (lf 48933166964805)) (lf 811059) (lf 128652189450292)) (node (node (lf 7046832137) (lf 9150620998433449492552) (lf 7046832137) (lf 7046832137)) (node (lf 16040845519) (lf 828747003226963980) (lf 16040845519) (lf 16040845519)) (lf 3449251) (lf 8633850931400998748188)))) (node (node (node (node (lf 155659) (lf 1026906483658801180) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 1117021358502264918) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132995510293) (lf 7305586274501646270484) (lf 51132995510293) (lf 51132995510293)) (lf 3195157)) (node (node (lf 10537279629) (lf 900814489246040108) (lf 10537279629) (lf 10537279629)) (node (lf 101717107957927) (lf 1103475377529241626) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 8560081975002093977638) (lf 15504023779) (lf 15504023779)) (lf 3211601)) (node (node (lf 14295408773) (lf 126458870415412) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 5534653800828964536328) (lf 13624729795) (lf 13624729795)) (node (lf 16712016101) (lf 127555697705040) (lf 16712016101) (lf 16712016101)) (lf 9060401163)) (node (node (lf 14966579351) (lf 136354475212858) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 828755799051681800) (lf 119310502125765) (lf 119310502125765)) (lf 2007253) (lf 1026926274868150283))) (node (node (node (lf 1597587) (lf 8633977032190565351452) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1103478674856214536) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 8781541973183208931348) (lf 48934106488855) (lf 48934106488855)) (lf 3178785)) (node (node (lf 1433739) (lf 8486529189186280128556) (lf 1433739) (lf 1433739)) (node (lf 136902151184567) (lf 101166210785318) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693637) (lf 891803991053746214) (lf 7315693637) (lf 7315693637)) (lf 3277151)) (node (node (lf 14563860617) (lf 1116992771199549494) (lf 14563860617) (lf 14563860617)) (node (lf 14295834821) (lf 666607513789169672) (lf 14295834821) (lf 14295834821)) (node (lf 130857656139946) (lf 999907975236288582) (lf 130857656139946) (lf 130857656139946)) (lf 1116978478823964700)) (node (node (lf 434211) (lf 1026926274868330560) (lf 434211) (lf 434211)) (node (lf 1486230763019452426) (lf 1071957875511640072) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2039929) (lf 15033491542))) (node (node (node (lf 10000375941) (lf 864785690750517292) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 1103490769752735756) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272277) (lf 7305793441184017317910) (lf 15101272277) (lf 15101272277)) (lf 3506485)) (node (node (lf 5435957257) (lf 116553870164020) (lf 5435957257) (lf 5435957257)) (node (lf 35738356211759) (lf 134701986218032) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108608643239) (lf 101166881570864) (lf 128108608643239) (lf 128108608643239)) (lf 3342703)) (node (node (lf 10537361555) (lf 8634031089679745056822) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 6493929528659879837704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911023) (lf 109960223064116)) (node (node (lf 1035923583015338118) (lf 123158724788296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 909801896888844296) (lf 7449747535) (lf 7449747535)) (lf 210014640652382) (lf 1117019159478976523))) (node (node (node (lf 900799099506311300) (lf 900814488306401324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691405347) (lf 1103512760522489876) (lf 3691405347) (lf 3691405347)) (node (lf 6241820701) (lf 101166210138144) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 14161191059) (lf 109956934729780) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 1103509465208782916) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908841) (lf 1071961177267748926) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 846763051944411276) (lf 954873077803057210) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729796874311) (lf 101164196823048) (lf 57729796874311) (lf 57729796874311)) (lf 2007267) (lf 100064618528822)) (node (node (lf 90068884478223274941366282) (lf 1117009263874195540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 184723389923344) (lf 891789696731185164) (lf 184723389923344) (lf 184723389923344)) (lf 3178761) (lf 900805692213329948)))) (node (node (node (node (lf 1106053) (lf 7822284264148849655836) (lf 1106053) (lf 1106053)) (node (lf 96768634470540) (lf 1117021365481701482) (lf 96768634470540) (lf 96768634470540)) (node (lf 102762974726246480931749908) (lf 828753600833699860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211543)) (node (node (lf 11610988677) (lf 9150485875051465343020) (lf 11610988677) (lf 11610988677)) (node (lf 135802505339063) (lf 1103500666297057306) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772475619) (lf 909828290939273254) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 10256632915856606773254) (lf 1053967664244621364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 6272523563778688778248) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 7305793463174249873470) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 864776894657298443)) (node (node (lf 10625612834976808796176) (lf 1117021358502264890) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119310502125705) (lf 7305703361494888349704) (lf 119310502125705) (lf 119310502125705)) (lf 8121147479) (lf 1026930675263766600))) (node (node (node (lf 1409359877) (lf 1116978477548617756) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1103490769484300296) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 828747003898052630) (lf 65426780905495) (lf 65426780905495)) (lf 3293473)) (node (node (lf 1695879) (lf 9150638997438796218412) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 134701315129382) (lf 34638576050203) (lf 34638576050203)) (node (lf 134155989721314) (lf 972868784883367974) (lf 134155989721314) (lf 134155989721314)) (lf 3424613)) (node (node (lf 14564139157) (lf 8486367065097252634678) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853765) (lf 7010429355525432049672) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315742765) (lf 999910174259544138) (lf 7315742765) (lf 7315742765)) (lf 94561892663307)) (node (node (lf 827437) (lf 1117015865776078912) (lf 827437) (lf 827437)) (node (lf 15772246211) (lf 7969849198544423469064) (lf 15772246211) (lf 15772246211)) (lf 1693419988130267224) (lf 125359359058020))) (node (node (node (lf 73735) (lf 123156845461548) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 1103464382010146836) (lf 11879702701) (lf 11879702701)) (node (lf 15101272265) (lf 972859988790345750) (lf 15101272265) (lf 15101272265)) (lf 3424567)) (node (node (lf 9731940489) (lf 126450682773556) (lf 9731940489) (lf 9731940489)) (node (lf 864796144030826654) (lf 134703463465030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608413863) (lf 7305793455477668479024) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 18143888236565) (lf 1026943872557416502) (lf 18143888236565) (lf 18143888236565)) (node (lf 127007486189767) (lf 7453160220494521352200) (lf 127007486189767) (lf 127007486189767)) (lf 15973810352) (lf 15033491508)) (node (node (lf 319497) (lf 1117002666804428872) (lf 319497) (lf 319497)) (node (lf 6375989319) (lf 8560262102494514708488) (lf 6375989319) (lf 6375989319)) (lf 1720439936224313406) (lf 774704901707366428))) (node (node (node (lf 352267) (lf 1035922479140782124) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1103475377260806166) (lf 12282388627) (lf 12282388627)) (node (lf 15101321375) (lf 108863999754272) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 12013756563) (lf 1053952271081603124) (lf 12013756563) (lf 12013756563)) (node (lf 106115624304816) (lf 1103509465343000646) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500755017) (lf 999906881764573252) (lf 66527500755017) (lf 66527500755017)) (lf 3416479)) (node (node (lf 2214846487) (lf 1053952271081603130) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 972852292208558088) (lf 57729259986953) (lf 57729259986953)) (lf 2023635) (lf 15033491514)) (node (node (lf 8633859947400709554314) (lf 1117015867118256212) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 7969759128750899150860) (lf 5839167571) (lf 5839167571)) (lf 3326217) (lf 1053928081825628188)))) (node (node (node (node (lf 1597573) (lf 8486367050803601473564) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1103458883646619656) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 792714903646765076) (lf 119311307415701) (lf 119311307415701)) (lf 3326231)) (node (node (lf 647215) (lf 8486457131592242069548) (lf 647215) (lf 647215)) (node (lf 135802505322647) (lf 134702925594656) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442787) (lf 1044936279760633894) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 10671546515) (lf 1117021358502264884) (lf 10671546515) (lf 10671546515)) (node (lf 55531042021381) (lf 7305541231908302716936) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076604459) (lf 7969885257028256448574) (lf 61030076604459) (lf 61030076604459)) (lf 123155771523079)) (node (node (lf 319523) (lf 8412616123096857378880) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 855785093397463048) (lf 128106595131529) (lf 128106595131529)) (lf 974903) (lf 116557292945492))) (node (node (node (lf 106501) (lf 1117015863360159772) (lf 106501) (lf 106501)) (node (lf 12819226795) (lf 1103503963624030216) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 7010510428015306260502) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 7600842271574581133446) (lf 954863182198259764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414162721943142426) (lf 134702523826218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029942616135) (lf 7969786166841337839658) (lf 61029942616135) (lf 61029942616135)) (lf 3457383)) (node (node (lf 118759605059732) (lf 900819986804178998) (lf 118759605059732) (lf 118759605059732)) (node (lf 125908377182341) (lf 666607517010395144) (lf 125908377182341) (lf 125908377182341)) (lf 7449960495) (lf 123156845395975)) (node (node (lf 1368103) (lf 9150620994035402981440) (lf 1368103) (lf 1368103)) (node (lf 13557596300) (lf 882780299124572168) (lf 13557596300) (lf 13557596300)) (lf 1121531563521802424) (lf 128657893703691))) (node (node (node (lf 1122439) (lf 819749694074175532) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 134702523645972) (lf 11879686289) (lf 11879686289)) (node (lf 14967005387) (lf 855768595756744730) (lf 14967005387) (lf 14967005387)) (lf 3391803)) (node (node (lf 1543675923) (lf 954868679756480564) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 134705074077790) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941351) (lf 8191327243009885143088) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 18143888187405) (lf 8486529194683838267446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177416278150) (lf 8559964864919107715080) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974947) (lf 125351036878859)) (node (node (lf 7046750217) (lf 1117015866312949832) (lf 7046750217) (lf 7046750217)) (node (lf 14966972619) (lf 7305577262904345001996) (lf 14966972619) (lf 14966972619)) (lf 3227907) (lf 774704903586414620))) (node (node (node (lf 1400971) (lf 7822284272944942678060) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 1103490770423824406) (lf 1499191) (lf 1499191)) (node (lf 1843422) (lf 108857020432416) (lf 1843422) (lf 1843422)) (lf 3227975)) (node (node (lf 46732801187861) (lf 1053958868151468084) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 134705073340496) (lf 4765294659) (lf 4765294659)) (node (lf 8121032805) (lf 108863999836230) (lf 8121032805) (lf 8121032805)) (lf 3539325)) (node (node (lf 4228112411) (lf 1053958868151468090) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745221) (lf 828753600028393480) (lf 57730333745221) (lf 57730333745221)) (lf 1728691) (lf 136347495383051)) (node (node (lf 1417261) (lf 9150639019429028773972) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 891813890684928012) (lf 14295916739) (lf 14295916739)) (lf 3260685) (lf 1008906382558543900))))) (node (node (node (node (node (lf 155653) (lf 864776894657544220) (lf 155653) (lf 155653)) (node (lf 3288702989) (lf 1035953265466703958) (lf 3288702989) (lf 3288702989)) (node (lf 51132995625029) (lf 8191327223218675843084) (lf 51132995625029) (lf 51132995625029)) (lf 3260687)) (node (node (lf 9887652990688889487364) (lf 8633941012189639344172) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 1103512760656707606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 7305703377987562766374) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 117108525670547) (lf 128649974693940) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 1103512765085892696) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 1071967774337515594) (lf 128108608659657) (lf 128108608659657)) (lf 3473791)) (node (node (lf 12819095707) (lf 125359358771258) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 747672310303211528) (lf 57729796874249) (lf 57729796874249)) (lf 958517) (lf 123158187737099))) (node (node (node (lf 1335435) (lf 1008916278163341340) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 134699301470216) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 7453376399873705295892) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3375389)) (node (node (lf 1433745) (lf 1035951071141085228) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 134706147213344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930430971973) (lf 8560145025396877279270) (lf 59930430971973) (lf 59930430971973)) (lf 3473751)) (node (node (lf 12416376981) (lf 1026920777309962294) (lf 12416376981) (lf 12416376981)) (node (lf 14295802051) (lf 8781280757807751200776) (lf 14295802051) (lf 14295802051)) (node (lf 13355938164155175485482) (lf 1044942872669454404) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1053928081825431563)) (node (node (lf 15235080355) (lf 8634031095177303195712) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874296258696) (lf 972878683709308936) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16712130743) (lf 1035944469373550603))) (node (node (node (lf 9463472261) (lf 9150638988642703196188) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 134699569905676) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510664) (lf 999900282413105174) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3375413)) (node (node (lf 5435957261) (lf 1116992771199516724) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1103512761998884906) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 8560181056392919564330) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539307)) (node (node (lf 10404098780955983101962) (lf 1008922876978036790) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 56630687899719) (lf 675614713043927048) (lf 56630687899719) (lf 56630687899719)) (lf 16040943823) (lf 3892740107)) (node (node (lf 127005875298467) (lf 8486457146985404858440) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 7969885227341442498568) (lf 5436465227) (lf 5436465227)) (lf 2007229) (lf 1053967664244621323))) (node (node (node (lf 9740205138888510980100) (lf 8412535047308448284716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 134700107169812) (lf 3959857203) (lf 3959857203)) (node (lf 14899888282) (lf 999900282681540634) (lf 14899888282) (lf 14899888282)) (lf 3350935)) (node (node (lf 10134659219) (lf 1053947873035026484) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028256) (lf 1103490773510832196) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076843046387410583718) (lf 104465953325118) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785)) (node (node (lf 86321998758028) (lf 1035933474257109050) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259987013) (lf 693629114774667272) (lf 57729259987013) (lf 57729259987013)) (lf 679987) (lf 136347495333899)) (node (node (lf 1400875) (lf 9150639012831959007304) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 7305604284502109274124) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3514795) (lf 9150359765465805717532)))) (node (node (node (node (lf 548875) (lf 1053928081825677340) (lf 548875) (lf 548875)) (node (lf 103915460059277) (lf 1035953273654001764) (lf 103915460059277) (lf 103915460059277)) (node (lf 102762974726248130400632900) (lf 675621313334919188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227925)) (node (node (lf 11611021453) (lf 1008916279237083180) (lf 11611021453) (lf 11611021453)) (node (lf 101717107957911) (lf 134702523695130) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772459235) (lf 855785095410728998) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 117108525670533) (lf 128657893703732) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 5682227753418909384712) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 999917876880851032) (lf 15638241481) (lf 15638241481)) (lf 85765396856843)) (node (node (lf 14966841503) (lf 1053967664244621370) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147973) (lf 7231889363602151653384) (lf 128106595147973) (lf 128106595147973)) (lf 2023543) (lf 954873081225707592))) (node (node (node (lf 1597603) (lf 9150485866255372320796) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 134702523547656) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 1044916484390387732) (lf 52232641470535) (lf 52232641470535)) (lf 3211553)) (node (node (lf 1695883) (lf 8634103141776224976940) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 134702523793446) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076773038304280644) (lf 7969885243834116915238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3318163)) (node (node (lf 14564139159) (lf 7379562420672666271798) (lf 14564139159) (lf 14564139159)) (node (lf 15369576645) (lf 6124985639985762959368) (lf 15369576645) (lf 15369576645)) (node (lf 130857655943338) (lf 1044943972181082182) (lf 130857655943338) (lf 130857655943338)) (lf 94561490010123)) (node (node (lf 827427) (lf 1026943873228505152) (lf 827427) (lf 827427)) (node (lf 12175328513094792527882) (lf 7231979435594699227144) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13872496543863466164312) (lf 126452897726550))) (node (node (node (lf 13221601413) (lf 900814488306352172) (lf 13221601413) (lf 13221601413)) (node (lf 4362477585) (lf 134699570298892) (lf 4362477585) (lf 4362477585)) (node (lf 14564368585) (lf 882787995705966614) (lf 14564368585) (lf 14564368585)) (lf 3522869)) (node (node (lf 3288604689) (lf 5771837492) (lf 3288604689) (lf 3288604689)) (node (lf 4362592311) (lf 1103500667773452336) (lf 4362592311) (lf 4362592311)) (node (lf 131407277777095) (lf 972878686393663536) (lf 131407277777095) (lf 131407277777095)) (lf 3482023)) (node (node (lf 10671579283) (lf 9150539923744552026166) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 828744803935240200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1076488969238724782) (lf 116553870114827)) (node (node (lf 1035927981061849222) (lf 1026930672914841672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 972852292208951304) (lf 5302214727) (lf 5302214727)) (lf 210014640652350) (lf 1117021358502264843))) (node (node (node (lf 1138699) (lf 954857684640153644) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 1103466581167652886) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 855775192826560544) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 10403111059) (lf 123158724673588) (lf 10403111059) (lf 10403111059)) (node (lf 106115557171377) (lf 134703462613062) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755045) (lf 891820490707484740) (lf 66527500755045) (lf 66527500755045)) (lf 3219847)) (node (node (lf 103364630315148) (lf 109956934729786) (lf 103364630315148) (lf 103364630315148)) (node (lf 44535120453641) (lf 882780298318970888) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 123157517230134)) (node (node (lf 96218878664867) (lf 1026943874570682452) (lf 96218878664867) (lf 96218878664867)) (node (lf 1513254010252492816) (lf 828753600296828940) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211529) (lf 123155771719708)))) (node (node (node (node (lf 1138821) (lf 864776896133988380) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 9150621013826612281444) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 7305658332095684329492) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227927)) (node (node (lf 11611119757) (lf 954857684774584364) (lf 11611119757) (lf 11611119757)) (node (lf 101717107859607) (lf 134701314785312) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 101166210482214) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 10256777031044682629126) (lf 1117018059967332404) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 46734143692867) (lf 6493884492663606050824) (lf 46734143692867) (lf 46734143692867)) (node (lf 1925227) (lf 882809985938522174) (lf 1925227) (lf 1925227)) (lf 900805696441352220)) (node (node (lf 1297054836638056464) (lf 7822320312737077985344) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 128106595147913) (lf 792708306576998408) (lf 128106595147913) (lf 128106595147913)) (lf 8121147447) (lf 1035937874518523976))) (node (node (node (lf 73733) (lf 1026943870812586012) (lf 73733) (lf 73733)) (node (lf 12819243183) (lf 1103492968507588616) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 7010456384819777716246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326241)) (node (node (lf 1433759) (lf 100059450884148) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629418) (lf 1103500667102363686) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 134155788370116) (lf 1044926379995037734) (lf 134155788370116) (lf 134155788370116)) (lf 3506533)) (node (node (lf 14564139145) (lf 8633941017687197483062) (lf 14564139145) (lf 14564139145)) (node (lf 15369674949) (lf 7231790284410349322248) (lf 15369674949) (lf 15369674949)) (node (lf 7315693613) (lf 999917870841004112) (lf 7315693613) (lf 7315693613)) (lf 864785690750451723)) (node (node (lf 434181) (lf 8486529200181396406336) (lf 434181) (lf 434181)) (node (lf 1925323) (lf 8191210127429340741640) (lf 1925323) (lf 1925323)) (lf 136904835801273) (lf 125359358771211))) (node (node (node (lf 188423) (lf 1026915279751774252) (lf 188423) (lf 188423)) (node (lf 12953460911) (lf 134700106776596) (lf 12953460911) (lf 12953460911)) (node (lf 16711950553) (lf 8560289131788860375062) (lf 16711950553) (lf 16711950553)) (lf 3473719)) (node (node (lf 11879456909) (lf 128649974464564) (lf 11879456909) (lf 11879456909)) (node (lf 105565935550638) (lf 134703731900490) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407143526599) (lf 882802289357127728) (lf 131407143526599) (lf 131407143526599)) (lf 3473779)) (node (node (lf 18143888236557) (lf 1035951071812173878) (lf 18143888236557) (lf 18143888236557)) (node (lf 927851487757353094) (lf 675614716265152520) (lf 927851487757353094) (lf 927851487757353094)) (lf 1949872) (lf 15032811531)) (node (node (lf 860199) (lf 1026943873765376072) (lf 860199) (lf 860199)) (node (lf 7449731143) (lf 8781623031379431981064) (lf 7449731143) (lf 7449731143)) (lf 3162371) (lf 7084324429206577840156))) (node (node (node (lf 614411) (lf 1053936877918699564) (lf 614411) (lf 614411)) (node (lf 100067571941522) (lf 134702523662358) (lf 100067571941522) (lf 100067571941522)) (node (lf 123160269275294) (lf 12348686368) (lf 123160269275294) (lf 123160269275294)) (lf 3227973)) (node (node (lf 14161240211) (lf 1117002666804314164) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 1103512763877933126) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032807) (lf 1044942878038360132) (lf 8121032807) (lf 8121032807)) (lf 3441021)) (node (node (lf 4228128799) (lf 1117002666804314170) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852101) (lf 999873890375434248) (lf 48933703852101) (lf 48933703852101)) (lf 2023603) (lf 125351036928011)) (node (node (lf 1053937981860438154) (lf 8634103163766457532500) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5839151171) (lf 828759097855049740) (lf 5839151171) (lf 5839151171)) (lf 3178765) (lf 1116978477548339228)))) (node (node (node (node (lf 1204359) (lf 8633941003393546321948) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 666607519493423112) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 891813891221798932) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162395)) (node (node (lf 81605370723245044590002182) (lf 8634031084182186917932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 134703462531104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1071957877524906022) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 12282159251) (lf 900819985864540214) (lf 12282159251) (lf 12282159251)) (node (lf 11953868501719538221060) (lf 630578719991365640) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13355938164705535475786) (lf 8560181067388035842110) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 123155772399644)) (node (node (lf 352291) (lf 954868679890862144) (lf 352291) (lf 352291)) (node (lf 128107668906121) (lf 882806691161735176) (lf 128107668906121) (lf 128107668906121)) (lf 7986798679) (lf 123159530496084))) (node (node (node (lf 4630618117) (lf 8486529180390187106332) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 1103509461182251016) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 747680006884605974) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 1187857) (lf 100061329932340) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 1103490771766001706) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616103) (lf 972878685991010346) (lf 61029942616103) (lf 61029942616103)) (lf 3539303)) (node (node (lf 972878684649324680) (lf 1008916279908171830) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8412670170696942895236) (lf 8191020976244990836744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927759) (lf 123156846141484)) (node (node (lf 3691372583) (lf 9150639008433912496192) (lf 3691372583) (lf 3691372583)) (node (lf 1654924) (lf 7969876220142187741192) (lf 1654924) (lf 1654924)) (lf 9187586568371679461560) (lf 136354475335800))) (node (node (node (lf 1237127) (lf 7379517379178834346028) (lf 1237127) (lf 1237127)) (node (lf 12953460881) (lf 1103486372243030036) (lf 12953460881) (lf 12953460881)) (node (lf 14967005339) (lf 891797393312579610) (lf 14967005339) (lf 14967005339)) (lf 3440955)) (node (node (lf 1812111379) (lf 105558888153140) (lf 1812111379) (lf 1812111379)) (node (lf 105015575691422) (lf 134705745166440) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143297191) (lf 8560262124484747264048) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 10478164980977407000588) (lf 8634103147273783115830) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035941177349128326) (lf 693629111553441800) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 126452897726516)) (node (node (lf 401417) (lf 8486529204579442917448) (lf 401417) (lf 401417)) (node (lf 16040714443) (lf 666609716033650700) (lf 16040714443) (lf 16040714443)) (lf 3285391) (lf 1008900885000323100))) (node (node (node (lf 1663115) (lf 864785692227010604) (lf 1663115) (lf 1663115)) (node (lf 34638307680279) (lf 134700241387542) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101313240) (lf 972886377069330464) (lf 15101313240) (lf 15101313240)) (lf 3260743)) (node (node (lf 10182981046450943836164) (lf 1117009263874179124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033730115) (lf 134705744511056) (lf 5033730115) (lf 5033730115)) (node (lf 7047258185) (lf 972886383511928902) (lf 7047258185) (lf 7047258185)) (lf 3359103)) (node (node (lf 6375596059) (lf 1117009263874179130) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (lf 1108019663920054450) (lf 900825487650652224)) (node (node (lf 3288703019) (lf 125359358771286) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 101164465651724) (lf 14295916691) (lf 14295916691)) (lf 3326221) (lf 8412535038512355262492))))) (node (node (node (node (node (lf 548869) (lf 900805692213379100) (lf 548869) (lf 548869)) (node (lf 7315234829) (lf 1117018059967332438) (lf 7315234829) (lf 7315234829)) (node (lf 51132995624981) (lf 8560262104693537964044) (lf 51132995624981) (lf 51132995624981)) (lf 3293455)) (node (node (lf 9731940485) (lf 9150449846254446313516) (lf 9731940485) (lf 9731940485)) (node (lf 11437512780695877238806) (lf 134700509429786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 792724799251415078) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 10537312389) (lf 136347495612468) (lf 10537312389) (lf 10537312389)) (node (lf 13624713411) (lf 1103509466953613406) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 118759604551760) (lf 16712016103) (lf 16712016103)) (lf 3539327)) (node (node (lf 14966579355) (lf 126458870415418) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 7969741112153366380552) (lf 57730333745161) (lf 57730333745161)) (lf 2040053) (lf 1026926274868150279))) (node (node (node (lf 1597579) (lf 8412616103305648078876) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 891794095449096212) (lf 52232775721031) (lf 52232775721031)) (lf 3391773)) (node (node (lf 1695889) (lf 1053965469650599980) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 1103475378334548006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 7305793449980110340134) (lf 7315726437) (lf 7315726437)) (lf 3490135)) (node (node (lf 14563860629) (lf 1035927976698921014) (lf 14563860629) (lf 14563860629)) (node (lf 15369543875) (lf 5534689829625983565832) (lf 15369543875) (lf 15369543875)) (node (lf 131407411765419) (lf 8560262135479863541828) (lf 131407411765419) (lf 131407411765419)) (lf 1116978478555529244)) (node (node (lf 15235113123) (lf 9150539929242110165056) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874296242312) (lf 999900281473581064) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16577781943) (lf 1117009263874179083))) (node (node (node (lf 10000343173) (lf 819749693805723692) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 1103473177566429196) (lf 4362477615) (lf 4362477615)) (node (lf 123709622493385) (lf 1044936278686892054) (lf 123709622493385) (lf 123709622493385)) (lf 3391797)) (node (node (lf 2214731785) (lf 105557411708980) (lf 2214731785) (lf 2214731785)) (node (lf 35738356244535) (lf 134702523875376) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214755541699262988326) (lf 855785096081817648) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3285391)) (node (node (lf 87421711769747) (lf 8412670160794827784246) (lf 87421711769747) (lf 87421711769747)) (node (lf 56630687883331) (lf 6124994647185017716744) (lf 56630687883331) (lf 56630687883331)) (lf 16040943791) (lf 105562176487476)) (node (node (lf 127005875364007) (lf 8634031099575349706824) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 8191246156226359771144) (lf 5436465223) (lf 5436465223)) (lf 1999036) (lf 1117018059967332363))) (node (node (node (lf 13490004101) (lf 8633895976193365557292) (lf 13490004101) (lf 13490004101)) (node (lf 3557187603) (lf 1103500665894404116) (lf 3557187603) (lf 3557187603)) (node (lf 14899822746) (lf 7969849208440028119066) (lf 14899822746) (lf 14899822746)) (lf 3375425)) (node (node (lf 10403094675) (lf 1116998268757737524) (lf 10403094675) (lf 10403094675)) (node (lf 106115691421881) (lf 134703328395332) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266164902) (lf 972881985465417790) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506553)) (node (node (lf 103364630364308) (lf 1053947873035026490) (lf 103364630364308) (lf 103364630364308)) (node (lf 40136939708425) (lf 747672307484590088) (lf 40136939708425) (lf 40136939708425)) (lf 13651122103079349665842) (lf 136348770959412)) (node (node (lf 58827831877675) (lf 123159530094676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 747674506507845644) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3547567) (lf 819740897712701468)))) (node (node (node (node (lf 548883) (lf 1116978477548388380) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 1117018066946818148) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632852) (lf 6125012668180596998164) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326229)) (node (node (lf 95118293049477) (lf 8412616112101741101100) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 1103486372645683226) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 882806693175001126) (lf 15369789635) (lf 15369789635)) (lf 3260753)) (node (node (lf 954848892909928580) (lf 136354475212852) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 630578716770140168) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 1044953873154637912) (lf 136904835899593) (lf 136904835899593)) (lf 819740897712504839)) (node (node (lf 999903581552459926) (lf 1117018059967332410) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 110514274869385) (lf 828759097586614280) (lf 110514274869385) (lf 110514274869385)) (lf 991351) (lf 109960223178824))) (node (node (node (lf 7158066364012550996100) (lf 9150539909450900865052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1103486371437723656) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1071938082557263892) (lf 47834326425623) (lf 47834326425623)) (lf 3244321)) (node (node (lf 1302663) (lf 9150611975841031946284) (lf 1302663) (lf 1302663)) (node (lf 16711688377) (lf 1103489671985922086) (lf 16711688377) (lf 16711688377)) (node (lf 128108474425541) (lf 8560181054193896308774) (lf 128108474425541) (lf 128108474425541)) (lf 3514795)) (node (node (lf 12416360585) (lf 1008911881861595190) (lf 12416360585) (lf 12416360585)) (node (lf 13490495621) (lf 6493920521460625080328) (lf 13490495621) (lf 13490495621)) (node (lf 129207784521898) (lf 8560262136579375169606) (lf 129207784521898) (lf 129207784521898)) (lf 819749693805658123)) (node (node (lf 6778429475) (lf 1035951072483262528) (lf 6778429475) (lf 6778429475)) (node (lf 1695947) (lf 7305766411889671651336) (lf 1695947) (lf 1695947)) (lf 1693419988264583272) (lf 126450683002891))) (node (node (node (lf 13221666949) (lf 954857684640104492) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681342992) (lf 1103500665357533196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 891795194960723990) (lf 16711885013) (lf 16711885013)) (lf 3359031)) (node (node (lf 5436088337) (lf 15032860724) (lf 5436088337) (lf 5436088337)) (node (lf 4228341815) (lf 134702926594110) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777063) (lf 1044936280431722544) (lf 131407277777063) (lf 131407277777063)) (lf 3359091)) (node (node (lf 711654513434574986) (lf 123157516828726) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 7231799291609604079624) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16040927409) (lf 9060401204)) (node (node (lf 1035927981531652230) (lf 1035937872303800392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 1044909887320621064) (lf 6375989323) (lf 6375989323)) (lf 210014640521278) (lf 774704901304713244))) (node (node (node (lf 106507) (lf 123156845510700) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 134700240994326) (lf 3959840787) (lf 3959840787)) (node (lf 1576312102153994270) (lf 891803990382395424) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3547567)) (node (node (lf 12013723795) (lf 1026930672914726964) (lf 12013723795) (lf 12013723795)) (node (lf 869299194305118384) (lf 1103500669249847366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273498697) (lf 107764488208452) (lf 57731273498697) (lf 57731273498697)) (lf 3375485)) (node (node (lf 1302559) (lf 123158724673594) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 891787497707929608) (lf 57730333745223) (lf 57730333745223)) (lf 2007219) (lf 109960223064122)) (node (node (lf 129204227498147) (lf 1035951073825439828) (lf 129204227498147) (lf 129204227498147)) (node (lf 184723389874192) (lf 7305658327697637818380) (lf 184723389874192) (lf 184723389874192)) (lf 3227913) (lf 1026906483658752028)))) (node (node (node (node (lf 1204357) (lf 1008911880116764700) (lf 1204357) (lf 1204357)) (node (lf 103365704237196) (lf 9150639028225121796196) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307530437) (lf 747678907372978196) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 6346382602072256233604) (lf 1008922876306948140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669479) (lf 134701583253536) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 10256777044238822162438) (lf 1053968763756265524) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042021443) (lf 828739306377019400) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030211084387) (lf 7969876249829001691198) (lf 61030211084387) (lf 61030211084387)) (lf 954848891969896476)) (node (node (lf 1297071879269629968) (lf 900825484362317888) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 128107668906181) (lf 7969786148149640167432) (lf 128107668906181) (lf 128107668906181)) (lf 974951) (lf 1035937872303685643))) (node (node (node (lf 4630585349) (lf 1035951070067343388) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 134699301863432) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 855766396733489174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309863)) (node (node (lf 1695903) (lf 864791188308672564) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629402) (lf 1103503965637296166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 134155989721284) (lf 8191327237512327004198) (lf 134155989721284) (lf 134155989721284)) (lf 3539301)) (node (node (lf 101165137297544) (lf 9150449851752004452406) (lf 101165137297544) (lf 101165137297544)) (node (lf 14295801989) (lf 7305577260705321746440) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 1044953867785797712) (lf 1957999) (lf 1957999)) (lf 900814492534374444)) (node (node (lf 827445) (lf 8634103152771341254720) (lf 827445) (lf 827445)) (node (lf 13624713357) (lf 8560145008904202862600) (lf 13624713357) (lf 13624713357)) (lf 1121531563521933528) (lf 126458870685798))) (node (node (node (lf 319495) (lf 1035922479140732972) (lf 319495) (lf 319495)) (node (lf 106114751766673) (lf 1103473178103300116) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 747682203089240090) (lf 16711885001) (lf 16711885001)) (lf 3522871)) (node (node (lf 11879456905) (lf 136347495383092) (lf 11879456905) (lf 11879456905)) (node (lf 105565935550622) (lf 16443179088) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407143526567) (lf 891809488611885104) (lf 131407143526567) (lf 131407143526567)) (lf 3506547)) (node (node (lf 51129505521691) (lf 1053965470321688630) (lf 51129505521691) (lf 51129505521691)) (node (lf 8486430125394151096454) (lf 7969669054559328321544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15973810352) (lf 15033524276)) (node (node (lf 3288653833) (lf 1035951073020133448) (lf 3288653833) (lf 3288653833)) (node (lf 7449862223) (lf 8560289124092278980616) (lf 7449862223) (lf 7449862223)) (lf 3187075) (lf 7379472334386467536924))) (node (node (node (lf 1155211) (lf 1116987273641410604) (lf 1155211) (lf 1155211)) (node (lf 3557187605) (lf 1103486372377247766) (lf 3557187605) (lf 3557187605)) (node (lf 15101313240) (lf 118759604551712) (lf 15101313240) (lf 15101313240)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 123159530078260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115490054320) (lf 134703731048522) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047274569) (lf 1071964475802632260) (lf 7047274569) (lf 7047274569)) (lf 3473789)) (node (node (lf 6375612447) (lf 123159530078266) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 1044909887320227848) (lf 57729796874309) (lf 57729796874309)) (lf 1859795) (lf 126450682773515)) (node (node (lf 1053936882281627786) (lf 9150611997831264501844) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839151123) (lf 7969786150348663422988) (lf 5839151123) (lf 5839151123)) (lf 3195149) (lf 819740897981153308)))) (node (node (node (node (lf 1335431) (lf 9150449837458353291292) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1103463281693196296) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109332) (lf 101165002522644) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195163)) (node (node (lf 1187979) (lf 9150539918246993887276) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 16442327072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930430972003) (lf 7305766428382346068006) (lf 59930430972003) (lf 59930430972003)) (lf 3359063)) (node (node (lf 12282224791) (lf 954863182198292534) (lf 12282224791) (lf 12282224791)) (node (lf 11953940559313576148996) (lf 7969624018563054534664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13355938164705535475754) (lf 972881979022901310) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1026906483658555399)) (node (node (lf 2886000675) (lf 1008922877649125440) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874296258756) (lf 891813890416492552) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7986798647) (lf 123159530528852))) (node (node (node (lf 172037) (lf 8634103132980131954716) (lf 172037) (lf 172037)) (node (lf 12819226791) (lf 1103512759717183496) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 8191102048734865047574) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 1140957193) (lf 123157516566580) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 134701583564842) (lf 12953559197) (lf 12953559197)) (node (lf 57731273252903) (lf 1071957877793341482) (lf 57731273252903) (lf 57731273252903)) (lf 3391851)) (node (node (lf 118759605059720) (lf 8412616117599299239990) (lf 118759605059720) (lf 118759605059720)) (node (lf 1630279) (lf 8559955857719852957704) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 123156845395979)) (node (node (lf 6912663591) (lf 954873077937373256) (lf 6912663591) (lf 6912663591)) (node (lf 13557596300) (lf 8560172030501967134728) (lf 13557596300) (lf 13557596300)) (lf 1121530463204868280) (lf 136354475212811))) (node (node (node (lf 1368199) (lf 7822239236948668891180) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 1103489670777962516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966939803) (lf 828753601236353050) (lf 14966939803) (lf 14966939803)) (lf 3473723)) (node (node (lf 5570207763) (lf 123158187737140) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 134706147819630) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 8781623053369664536624) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249)) (node (node (lf 86322065875085) (lf 900825483422728250) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 7231817306008113594376) (lf 1646665) (lf 1646665)) (lf 974899) (lf 126450682724363)) (node (node (lf 860209) (lf 9150611991234194735176) (lf 860209) (lf 860209)) (node (lf 14966972615) (lf 7305586270103599759372) (lf 14966972615) (lf 14966972615)) (lf 3318163) (lf 8412490002516081475612))) (node (node (node (lf 1155085) (lf 1008911881190506540) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 1103500666028621846) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843416) (lf 118753162035232) (lf 1843416) (lf 1843416)) (lf 3342663)) (node (node (lf 10182981059645083369476) (lf 15033090100) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 5570601027) (lf 134706147213392) (lf 5570601027) (lf 5570601027)) (node (lf 8121032777) (lf 999907981276201030) (lf 8121032777) (lf 8121032777)) (lf 3383707)) (node (node (lf 4228112407) (lf 15033090106) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 7231871349203642138632) (lf 57729259970569) (lf 57729259970569)) (lf 991349) (lf 105562176667712)) (node (node (lf 59926672416811) (lf 126458870415446) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 1071957875780075532) (lf 1728707) (lf 1728707)) (lf 3162383) (lf 8486322014807327686684))))))
set_option maxRecDepth 524288 in
private def p24770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d41d645af8afe16ba2d9c57f0b6510362c1840c895b160425646c78dc61b4a35cc6e30d711a8e37186a28ca71b8c32946b38dc61aca357c6f30de1189e379862680231b6c008460d8db61832342c6eb1c25175637585d48cdf1bac342466d8cde19b2331c66f0cc51936337864c8d4f1abc353469b8d5e1a6a341c6af0d0518a635786288d871b3436146bb8d9a1aea340c6cd0d01176e37f85da8ccb199436546938cca1a4a33bc6650ced1ab635686c88d571b1c35546a98d8e1aa2318c6c70c61176637685d88ce71bb433945c38df6170a37ac6f90b851bc637885c28db31bdc2e146d78dea170a2b3c6d90acd1b5636b85668d9f1b542b345db8d9e159a008c5db002117662ec80108bab17540084dcd81c201546e64df380be37ca6bfc07b1afd360603d8d808967162425941c980be07220e6c05f0399072e02f81ca839f017c0e741f980f607e20f8c07b03e107ce03d81f283eb01ec0fa4d4d80f635320fbc07b03ed16de2c385b6883f162c20f435780c20d5a090c05d0241025e03b8096896f162425b44b58b1212d2212c58b084910862c58420883b162c20e44238b16108a035c05b00d516e62c385b88b7b161c2de45bb8b0e16ea0a7c079029d0d66030835886b701841ad4d8d8b4636326b3c30b1acd391e24c802e9c8b0af41084e4385c2093a31fc68907d50d76030835c8c4718fc311461d8dd61872720cdbf038538fe06d81129c7b12a44fe4e3b878a0f9a6d1c0cf1b4538e608e80f69a9f01ec6a74e37847a1532302c0450a1201aa04ec605013938d609482a69c6706a40174e3188a611fa717c39500d537566ea808483270b840c94e198cf217aa2f0c05300ea178470c4e2d80ee01f41de4e2b8afe351a343c6ed0d0d38a603d82310175389e12d80ba9c4b014c7124643813a190c08a4e2580ca001c1a54e2181aa3882711c07f0779388602f82330175387e1bc83e69c230b8440845ff813a17fc37586891c21387601880849c3708cc2aa4e19878a014c181836d06991826304809c9c2f014c08a4e158bde1a32709c5ff013938461b683e68da31bcc36885669c1f09641794e0d80a600d40324e0b8d8e18c40ca46218c2a18826e5c011013a372c2ec4e09846e153233ac6db0ce919fe332867e9bab375404e46018c020272703c2370aa1381606a825e856717bc2fc41e9856607a2701c095042d380603981e89bdb15fc6f64dff8a92154246ac8d511ca37f616482e29bf71c0432dc6f30cb518fe363863e9bf31a4c33285fc9bef0f2c1f64df58dc219aa6f9c233039137c62d78def8b861b7c37986f08bcb179434d4ded8b1e16ba6f5c1d11af137a62ca85af050607641714de78c2a18f2370c6e30dc1181e303809c8d2f1bcc34b4d978b0a099413c465985c6365c32c4de5830a0b726f1c269059e0ada37ec6ff0dfa369a6f0c2450ab1374e0698dd29b77028c0548dba9bbf09142aa463b83d602746e5863a8c731bac31c4ddd833e13040e145ef8db617ba6edc6ff0cb1376605b82dc8bef1bb42fb4d518ace170c6a886ce8bd317a42e74dd78dda18ea6eac5ff0dd617d26e9c077008a025a2f0c67f013a178430446038c06027233dc6db0cf53746321809c8bbb177404e46158db61852321c6150db6180a2eec5dd0c09177e2ef86428c231bac3084dcf80aa371a6dec09d1b7a17aa30bc1b713f917762ee8617022537360bc81128baf175c308461f8dda187a33cc6eb0cf1368e04e8da30bfd372e37686009b93028c12f4dc7813a17fc2ebc5d70c5606526e2c6110dd617aa6e1c62d0c171bb430546378bbe18da6e0c7010d7f1bcc35f4dbf8c6e02742ef86069b7b1bac2ff4dbb8096025a6dcc0a3014a0b726dbc46d08f536d62c785cd1b67350c2d64db180c20c141ac4daf8b9a17a637e85e90ddf1bbc2e14d478b1e351a16bc4eb0aa10b5616b80b505a9195e2c5832b0839179e2f386569b5b068c0d2857c8bcb17943734dab8b16171a6d4c08b0781369e2c785ce9b1f363c32c4da58dbe191e37986468bc71b842f1866b05c5368e2eb8da18d120fa26cfc59d068a10d26cec5a51b37161c15685ba9b3316942c382ab0b7536362c38d8c9b2f17a43334d958b36173a6c9c6670c9f1bfc3274d9188ae362a6b4c5110aa1192613c85c31ad219222d8c57f0b611b4e36985669b1f1bfc36e4d8d8a0e16da6c5c5870a2216da6c4c5e30ca60a1234fc6ff0d3d361e37186489b0b097412a80ba9b0715ac6a94d81847607c26bfc23903e535f618e80110ce21bac2ea4d7b876a0ee2258c589096135e62cd82cd050535de2c1843d07e610326bacd75179a0dac5e24d759ae22f3c1b78bc29ae70af42e34d7187020da45e4435580c20d52000c007000a00041e3836908560d2c08a8d6f8cfa35b6363861689931324268857c9ad7170c3598d698dc61bd26b3c06107b20d526b2c5510ab208dc6b1c3e3017535861e283ea8b7f11442df4d5f8b0e16fa6aec05b01ae01aa6adc05b073601aa6acc5c305c61bc437986689aaf0b042e34d558ada354e15f85c69aa31bfc3774d4f847a07d26a6c1a103e1352e36f86b18de61ac26a4c57f0b1e139427484eb0a6e351e2d78d458b9a350e36e8d418dfe1bf269fc57f0b2a16c21fec3fb07fa00ba69ec269058e0ad269dc9a90882266269cc94f088224f22d6c57f0b59) (q (ReplayFast.packedGroup 6 0x1d4e3a98d350ea61dac3bf8d8b00c2017c02e8b59187e31441b882ad18aa328e3b48d8d1e89315602e805f187e1dfc28881db18a92ed63b681bf0f6d2d66030876b085634aa3bfc06100ba016c5e88b5908562f1a3b5cd8b016202bc3bf8ca3055e0ab416d8bb50ed5328e6c581d30eff02c4057805f055e0ab43bf82db0ed60b346514d8b80b62edc5d38753176e0174030805f1a1a33fc6228c9906e210ac3c78d8b0b4616943d681bf0ed52ede05980af08e92ed602e805b16b20a045da47538ea602bc05984750b6a34223a9c0b1015e3d4415782ad05b61db402d87830ea60b345db4f51815e02cc23a8f510b72168c3d58f55068a1eda7aac4570f213d4e3db83450f553d460308cfe976f098c2cd8d950e06194c14181d303aa2eda7a7c2cd1b2a3d361718f4b8cda1c1a5ccc1d117313d26160809504313b8e1608ee29e8f3c246cb4cb583a632d27a2c1bf0f293d0e030805b03a62e7a712c5f10cfa0db47124f418aee15ec0d44f3f85f60d8c1a54f3d87c20d5a79dc0a7014a153279ccdad0391027e050809f060e013c01740f181e20482310c17901c2054c3104f3781a601aa332c1eb0c8219942a04f3587521472799c6df0d6212b2798c3191e5f12142564f0d8aba157c7864f2d876a0efa282c48b0a093cae160809504293ca622587c29e4f3204649851b1939141628284b08ecf1d9c07d872a9e4b01f403c84669e47168c2dc4f2188aa16ea36ac6d51e3f1a6c2064f1d8a6e1732767c6af1d9d3c6e2a185529e331b7c3238d969e2f09e478ac64d0dd216c2789c26304f13c462bf82cf1a8d3c3e2c485c69e0f01f403c8f069e1b103c785c2791e13193434e4f0787f211a2782c2bf00ee01e40b44ea78d86197a28fcea70a3d3c0e77f85ae9e0316547804d899b121c0a77ec64d1df93c0614285b11dff179c37446cb84ca1922159c03100ca0acc36546f58dea103277ec6e90b5d3bee11c81a1039537166e281128bab015c0cd85d49cff0c1473f4ef980ea0f3c3424ef7830a053a77ac3e106b51bf637e86dc9de7352c2d74e199c320d2a778c03101053bbe11a825e9c2701047094eed80f608ec05d4eeb847e0722321c0550c8512ee1ea84bb0699060e0c180ed02413b6e1ec8eda9ba305cc6e881189dd3061411d82d29dcf361c3354ee5859e34fc6a185ce9dc702540b64ee1846a0b7276fcd410b953b5e0df8c8c8f97115423c47b98b4a142c2dc475f9dae1d7c3e584550f71195e1fc86569dbb0fe420e4edb86160d5a76cc5871aad3b5e23f87b89d3f16dc2b884b28deb1a6c37a47c387f2107a3afce9f0dbe37b43af84fb0f853a6e2988e9a9d9b15fc357475f9d9a1d7a76ac3f908453b4e16482b89da3143425847af812a0f023cbc58f091a0ed423187970a511e9619a84228f2f14dc23685ca8ebf1d7c75e843b0f5e1e5c22187a5066a10923d7cebd08761d7c19684250f5d3b3e36f8ebc9d9b3a7c36f47af8f4a10fc3d74e9d866a12d23bbc0e7029d1d7e07c875f0eee3a74765c65d1b0e365a760c43f1d82103a764c48d0a513a7e32d8e9e9d3b01c40398e9c9d8f0ed42314ec5892200ba761c5370aa13b0634d8ebf8dce16c275ec58f0b613aee11d82d89d731b7c2d84eb7862612b275ac10d08453ace248848f005d3ac61fc84629d3f01c40398e9e9c4f094c7134eaf9bea0b92756c44b08ed3aae084841e82bb03ec0ae4ea9887e3a62753c6c30db13a9609981669d4712342594def9bde16b2750c2590aa93a7e3bb8e9d8ebe0aee13282ba9d3701d40398e949d3337bc2d84e978dc216c274ac4850a45379611d8de49d270c141c583549d231314367c6bb0d9d3a3e01c80550182020436d8e8d8c2217d2040c15b01013a2e24985289d1300dc1b3834d1c3338640324e87830603b40a74e8588a611f2741c0d71ab701246ad4e8182fe0a0408940f5829e03d42314e478936391a187c4d509b215f2186c30f061a15f2682c5fb010533e61e583c71a0a33e42668e7f871a0d5a73ec3c90d0939660ad8e589cf70bb42e34e7980620de47334e77870639d60328e738be639c634983ec9cdf364c1714e6d891a12c2735c0e1028939a611b825e9ccf0a940324e65841e171a731c18d1ac5398617d834a9cbf151405d4e5d81ca048272dc4b906ad39660ca80830bee18b272bc3df06b9358e1218d629cab0f7c1ad4e53891a14ba728c60d0bf1393e18283df06a9393613282b49c971a4c1f74e49814a028c16c4e3f860a0d52717c27b0561387e70a83ee9c3b161c2e34e178cc6159a709c40901f9188608a8621028937761f0830506ad37561968d830961373e21a86a70da935d6182833c9ae3020470585fa8dff170c33682e48df737146e646f98506193c32242a58bda17dc041429d853a15d415246f782fa373a379c06f1ba917861e685e083d301cc0f446f18196387a376c3c907d91bae02c8ddc8dc713ac6ba46db82e638fa302c05b0c091b4e0308e2e8d9b05cc70b46cb80de3872364c3831ae116fe2c385be80cb014c032408580de02120f5c07303d505160388144869b01641a6408180de02021a5c05906950d3e02c834e8387015c0e1411580aa045208bc055022d046602a81188227015408943ab80ea0eaa041c06f010509e62c282788823160c20844158b061052209c5830825103e2c1840e875b) (ReplayFast.packedGroup 6 0xc56057806100b600740a8815316c1026602080cf032a18bc31a860d0d2603f41f583150132004258dc0cf00b6018402e8b5102e600fc5b68e5916352db6067805b00c201745a8817300be2e045198051076e2cac5e08b9300ea0f145ed4b27807203045e34683896215dc21144e78b5a1a0c1c440b389ce02cc030805b164e2f445cf4b278166139c5934b4d80c2016c5b68b7106c22dba596c06100b62cb45dc8bc306ee2f22596cb2d177e0d845e74b27969a2c9a605c36117092c6658e836116312f765c8836117292f6e10f863e967f017402d8b4f16730d845aa4b2d86d63d92593c05b1a6a2cea273cb2d06f22c9c273806119f604cc6134b37840a0212596c06101662c9c67684e702663082593c36d016601847af84e701660d9c1b68133184502ce59684e7026602ca584c05f00b62e140678b668f5b19b417140b38f5a02cc59b83d3165a0d7c384805f00ba2c241b98c2d181a305c0c08b2717ba2cac0eb8c1a965702c40508e7b1cca097a593c35f0e1200c405f8b27183639ec02f8c1701620284028825f0a9e07ec617822d0de52c9e02f81d7182d2c2602d8b3a8f5b2cdc1b6836b01660f4c02d8b3f0f5a0174593818100a22cac06783eb0d123be43428b3900de0edc5844b37816601846908c2700c2016c59b83851852305402e8c0b03020f24065805117b618fa60cc69307d5305602f8061182a087c1168c190a9e30aa5edc06100de01d45ed83b7184934865968b4d8266139a5a0c5e50b652cb602d805f165a2d045d14b2d81662cb4236836d08f6016c02e8d2116992cb60308cfb00b601845968b9e9a57164c2d84beb8b5e1f266d2827889cf02cc236847709ce2fac69584270f55139e02f87c906e20db427347c983a61f226a3caed1a5b0de457242e986e20ba2695c05d00b62d5c690c4310f552fae030805d00b62f145a884290f550ba61b683731a6d02ce174847f01652e8637e8dec96c3053c5b04b9782e6065a5c5cefd1e251c2601080130b16162419e42e98e122e5c5f580b10142017c02d8d2102662dec5168b6b0b8e2e84112822b043e2e2c5cd8b8f04120ba412f4ba186c2016c5ce8ba1019e01745a68d2982e60f1c028863f8d0a18fa690c709172e016c7b14beb972e34b43844b978e12017c0998b2d1683074c64a4b2d80c2017c1b68b96943b3c546cb40b3943a3d4c05987530e120d7c5f58709143a02cc596805b16822f465ce836117452d0605981330e112cb63a9835f00c22cb40998beb1ec12cb61af802100262cb420d850106792cb61b6806102663d7a059ca1d01660db41b88b40816702cc057805b165a11d45e84a1d8ea61ef4030805b143a34ac3ce84431e322f1469083791a5134ae6a387091a562874030813319463d7a720c2c10e79351e3848d2b1a5b018402d8133173d34ae76e8a1d8e12018402d8d2b08361f245968a1c9a571d4c3de806100b61e742218d2b143a1f22695c06100be04cc5cbcf4319212d0602f84e6967b157c13c4b2d8ea62cb43de4b338dbe2cbe3238f12965b11043d54a1d83a62f123e4c06100be32b45cb8caa8f631ec41c183851a5d1ec669483871a591c26384806100b62cdc02f81d318291c26384836d00be074c60b47ad80b6017c596822d043e2d042a78b2e8e17176c36e470980b62cac02d805f165a01745938a1f16620d7c03080510042004c0b9813908762cf422a844b167634d47aa83c706d60d84067833d095e171c0cd870b1682130411687ad09d2169c6958b3305021c24720470b80b6017409c8b3b1a6a112c1af8f550042004c19e80cf06c20dac1e3845508762c9c38583450a021eb2385c53700b6017c596805d164e2874028870b0f623d146a347ad8f921e8c3d6842f086610445dbc5e50b592cf602d8bb71679002e33e867b1ada180c00581149ecb0d945dd4b99891612ca373cb9917111a0e34186e69ec704cc5d144e783a632ca271c4e70ae2138a7b0cf6106fe0d9c6804f6199da0dcc67a4f5f99f631761b38cee97d7106c22c4bc782b62f1a5f2cbe518ba05645f54be582b6054c5f24f5d8b1e172a7adc3b50a513d66107825e9e8b0a041158dd09e330d7c3a984589ca30b246d34d8b86060eaa695c0b1015e0b9c16d4c3f9e3216ca594cb0d16562c240aa8b28961b2c34587815916b92c360ad815316192f1e0418e5101f92e8602d806f00ea2c5c1db8ba08ea71d4c61f8bc70b6a3d14227835f00c2016c01080131a56362c5cf4d2b86be016c010801306da0d846954f5799462e7a7aac06100b62cfc1b58b3696b7018402e805b16b60dac5a84f5180c2016c5bb836b16dd2f1e3a98f45176e2f1a7a2cf55187d3a261f98d9e9b3b0af412c82f69b170db41bc850b067a33b2695cd2b173934d60308d3506da0de46104d3580c2016c59acb3706c22cd2698c3171b95328e1b6837919d92f5e2d282ab0b712f1e030805b17ae34c41c28bc697af0db41b58bd6987f2edc61f440d87e6103261fcc3f00be016c5e881d3196d30fe6ce806100b6321461f875300c2016c651836907062edc5e34d2b8a160cf2643c2fb1d111e260db8788987f018402d8c3f190b14441d24c5580c2017c02d8b8118a307746424c3f8ea61e445cbc06100be016c1b4838317012d6602f805b170a07746434753976e1d4a3bfc1d103a62e5a3b5c2c5054d))) (q (ReplayFast.packedGroup 6 0x102407f4b13839e090470d4b118af21392587ce5d02811b8e21f83f308710ba617486e28d930ba45e786c917a51ec647789c301f6209a174c2e90f612c2e02d80d31ac52c261c183e68f9f0fe423247a3830e1dda3aec497005d1c8e2c78db30b951c7617e83aa8e33133479e470b834235fa384c1d318a118ce0bc85d78bae373218fc04306ee12a418f434389320ecc29442d385a61f3c0db87de85a706c40d987ee849f15c42b585771b5a070611981ca8167082c050c04d012d02662c884831e6616ba028c79d087e1eaa010c70b0b5d004e02e80990142004c010837106da314a010c05d00b62d5c1b48b548027004c050809906be00841b380510b8d008602d80a100ba28842e3801381420264009831306ce2cfa009c01300ba016c0508099049e2d145a78b5500b6028402e805f168e2f6c04c80b3078e033c01f819b03822d2c10f82d300422c2a169c0b302b60814720871c8383171402e805b16562d8458582c102b61c72028c05d0e1229e2010c02100ba016c0288bc716860edc06e8b53168a0c0c0b88dca804302c402e805b003e01cc0378b49161608340f8401380ba028402d82d316aa2f6c04c81c101662d6c1af870900ba016c010801308960cf41a18b4b1cf61c621a1c05b00ba017c0e88b4685a70264050824f80ba017c1b681d31879070602e8b3f06ce0db462641bd8b96350c2d840a18142388c04c80b317b61c8c12780a103820f1c1af870900be016c0de8b0917062c4403a82d316562de2169c35f00b6017c5b38709016202bc169822116fa171c17382d885a705cc06d805f00b601443ae85dd032e09ec16f82e105a62df20decbdb0e46093c050835f0e12016c1de81bd165607445b441bd86be093c059809917b61c8c05081c1077a1c2402d81bd068601d40388b63178e171a1a1c0cf1a5106f604c80b317b61c8c12780a1038201441a1861b037a1b6a1a1c099019e0f1c60c4341832a306431a41c180be016c0288341170a2dc401c806f01b605cc06081c106290d061af870900b62dc458e834116562e521a0c17300b62f2c1e6807500be2e1406d8051019a087c3ae85dd04f60a045d8819705be0b4a050c35f049e1c243918bdb0166036c04c805f00b601441db87a316262c3c0508b8516e205cc0ad80c1163607062fc85f70c2a0d0c08a809b06820702050c0b300720d7c12787090e462db45ed80c501423d440b98e58814300e473d80b1015e028402d801d0b6a171c12f81fb05820214158814f0bf209ec30a8e8f0c652c3e391809900be016c0288b1d161e2c441e3836b019e05cc591854f0c7e08b45924b139cf602c4050805b00e601bc58985c7161b082412f47a3849e0edc391805f00b61e8c0378b1103a22c523d1c24f076e1c8c04c80b300b61e8c5b88b69161e0f1c0688b0d030205e45ba845f16b92c3601c805b00be2d9c10f8051040a1bca3d1c24f076e1c8c05980db0132017c02d805102e61e8c58e8b11162a0f1c067821f05da1d7421881951642117c58647a382e602cc3a7c03901823962319cdcd16b90bb60b980cd0c85093e391809900b61e8c127806f00e22c645e38b6506c22d7a127c0990e461d3c02d82ed17ba087c5a680cd02e602cc06d80510686093c02d805117760bec020819b0bb10d0e30983430c01093e04c87230e9e016c1768bdd043e2d3406681730166036c00e8361049e0b7c1708bad165a06540a881531dee2d7a127c21f019a05cc02d8051003e065c31786330eba18542ef80731d02093c5c68bad03f63602596c17301b6016c028862f0eba185403980710db62e345af827b1dd11d76317862b0c2a1a141a1c34302290bb63918b6d17b602640598b4d165a16d43d1805b0b8a0bb45dc8b610eba2c623d1c05b0e461e8c51885c68f47026402d872306c228dc2e3474f80be016c6058b7e8e4702641b6836701662db45ed835f17ca1d3c39181d316562d62391c37306da017c39187a319691c8e1b6805f0e451e8e2da835f06ce0db45f281d316b2171c1768b610ebb07ec5e0474f86da017c0e98c708e47074c5f84719816202842e3850104be0b043a7875d01f61c641a287228ebb1e6c1a287a28e9f1d3c1a2875c97cb1c245734bc98cd62f0e3708dec96db02cc07c805d00b604e20e0c03900de036c0b98315018217e42fa861500221a140e081128d4f0604218811481330264353806100be074c63746a781321a9c0e9806100be2ac42e346a7813202cc03085c5178611ec353815317de2f946308b2b16d91a9e04c8bc308fe11ec23686a7057e0b0405880a117912fbe5e38bdf88be0ef238bc2c917411a9e21d844b08aa1c5c38c872707e6164c21a86a71d7d2f0e5ed8bc3016603e40308bdf02ca2f9438e4bdf8b8a02645b68e7b17712f0e04c8bc717862f7a169c0b1015e0b4a5efc05f00c2074c5f74bdb816603e45e8c05d00b604da5e1c0b302b62f1c5e18099006605cc06380b1014235c438e81fb057e2f2612f8b6c978702cc030805d17862f7a5e3c0af003a05840a74bc38162018402e801f02b61c7416081f10e7a08046204bc19c5e3a3a5dcc0b101423d625b6c1d318a92d8605880a11cf6097a18ac15b06292c6e01c83158182020a04cc0b300b601845cf805b00c22dbc02d806100ba2d440b98bc301b6017c5c0805116362ee418a819b0131) (q (ReplayFast.packedGroup 6 0x1b7416482cd1a8224a47a98926996f336c0e88cb69ff707740e88b7a999f2ea466781d719353fe62368bc29fef0ac408f81389feb02541de4b5b85922d6c15c4ff39366267c22189989fe30b2415a4b8f9906074c5c74fef880211a2495c2cd059224aa7f6c2c9056a37ec2e84feb8ca61c0a7f4c0e901d615f27f3c4570b6d078e0f18c8303b62e3a7f2c26504c6248a7f1c5891aad3f8627a87b69fbf06fc6bc4fdd80ba02bc16c829c9fb702240b44fd9880211920f1c1d903c62dea45bc8b7059e231a5e1cbc31eb93f5e2368e849fab3f54221843f11153f5644a8441111131364ca84411339312e18c8d6a969f31345a7836d18951cde00987369fa307947e84fd38b2e28227e8c3a90a453f3e05280a305b53f3645881b912313f2e242851c8f5b09243d64fc98b4e13827e3c2cd05c5337e6fc83ea9813337c1028c089f8b283c7e1cc5313d93f061e5822901391d7624a875c982b163c60a4fbf87520ee27dec5350a6222ca7ddcdf907cd3ee606883e89d73165475c4fb78a6a14c444e4fb58d7e0ea46284fb38b46141c2dc4fb1812205b27c2c5111f093ebe0a18166910714e44414ee79dce09e27d6c1bf09893e061958f809f570c341ae4f3984823ce26a2cd450b613ea61d4831307713e1622b8f849f173e2c2344fa78b2e273a7d2c0a708e92ede2c98bb71aed3e8e12081c89c030674008863d1c013aa62c98ea89f43098c1424f9f862612da7cec3131ed13e6e27a84ff13892e0e0488b829f332d042084f9784c616541414f9584920b8a7c9c90f11da110c47b4f91928a110c49e4f8f974a074c64b4ef79f223bdc7c74f9193ce27cc22089c09f1f276c21e8a029f1b123c25a4f8b87b611d20b5c07900ee05aa650cca103a62eca324c5850c913e2611881f29f0f164c2ca894e9f0b0abc6af4f838a0616f27c0c109089a1092630c3f10aca31827a6cf4d0b993dfe27284e11efb0f841aa4f7b987a0b347a64c6198c2108a7bcc04b012d3dde16285e29eeb20fc29a87e29ee713ac704ce090aa1366e2d2844f1b353dc62d384970af93dbe1318f169d3315fc74c4f6d8212108a6f7c57f1bdd3dae6e983c09a9710ec2d94b1b9a9616b2279c4f3163639e2767c57f1d9d3da6245850109613d9e03f83c09ecb359c2714f63888227f27b0c5310a661f7a7a2c5311e893d7e1668d588bc7178c2d74f558a6e377a779c5311de63cba6e0ce791b823d4a78fc5350d5d1ad618c8b431e3e1ad26b5cd6b1e5d35460e484e8894312846a84f538a72165c2e54eb984c61b4475c4f518a22357a7a2c53311013d0e2b4856b09bd3cde7038dd09e17144422b8d5e8db33c2c20a46c7868a13cc22086c6880f160c20346c78b621b9435d84c2880f147436086c31b0e1b1c36c840704f13cce131859f0bb53cc6298853310a9302e243853918153c6627f89c09d8b12dc25983391d893c5627585589dfb13ec4f64e079c0e1562704ce090ab1306e1f98c1b1e251ee615687b89def10fc22189ca8deb160c37a4ec18b4a3b02774c4431a7d3b9627c8b429d830ab42dc4ebf887e254275ac5370aa93abe12285569d2f14242a84e9587e6103a740c50b0aa139e624385390a3939761ee80ba86230c4418384b49cb303ec6104e4180261da2610cf0d184138be21f88fe9c4b07441714e238a72238a70dc459192d2d5e24585010965104e5ab84129c2f0e7c02483a49ba30f742a64db38a621aba6d2c0130f21363e6cb827904c624926c0cda50b6535fe05b82da9ae30cdc75a4d638cba163c74b4d4d857a387269ac57f0b022452500c441140134a600987989a43004c3be4cb5859a2f02637c18505b1318607c827898ab0cb43d74c53887e27f2628c5311d29310607c8ee2987b166c16685cc985f03e40a1816a8043121c2c880208d9716143654c2d859237b46c78e4c9857365c6d28dec9853069c2594c27858a0af412c82a905dd2f0e5e18702984b110c4ec4c23865a1412610c5b116b31b7c323869716b1306e784840e967b1b7c2d74b1b8b1e2c6c36046d78d5e1b5c36f8d87167a16ba5b5c5b516d51b2621e88fe85d30ba43644bdb87e62f6a60cc5311359305e1ee8554961f2c3c09f4c158dfa16c2606c4871c2d302e1a284c297e3142c2594525890e14e42924bef8592263a5f2c3191aed2f6e07d8bda97bb0cb425a4bdb8b263b025e5c32f07812f1e32682788f9310fc3e44b33966634fa3e4c26301f61f2469f4bc19d5e34fa5dcc50d065a0e8a5c6c57f0b0623f25c1c33907812dd635786df1bd92db602a8dd08e97004c3a54b6582760e6409b471580261c525b1c0130f192d86035813696bf116409d4b5d834208e40fc4b5b9bf617325acc40f16af159413c4b55847a15525a9c2b115b12d362cd8ee4969703046b84b498316048207fc04101fd2c260658b088c67031c319409989da02625a3c0cb1c492d1606381948bc3032c2f046e38b261b8a585c07716152cde01d8b36968714c47984b3f818a020a040c03901012cb60628e7883d3089c0f446ed819e1bb2375c2290dd51c761e2871c81670354059431580720c5236dc2cd1b29181606986048da7015436d44cb81ae1b4a127c4cb049d2cae0228f36964b08e46a642bb80e201cc15d4b2387c62c8611e80ba963b0f7c7494b1b8dc216ba58cc5930b592c5611981ce81ff) (ReplayFast.packedGroup 6 0x26ec4b4853304ca165c2438539080d13ce1648f9488c3338467985c919ed0c4679d8556840b01f475d420396ae081428e84611fba080c00f84f2840b32dc7ee84610406007c188846d040a1c5a188c4610622118c2bb84b286233f646d28f2508c20c4476245ff82ee1d3a279c45909e612ca102c45919ba0814603451d9ff617fa279c49103ee13cc65d820117ed1186101846108da3ad40de4461803e0ef400f8461078113ce0fe820517e511861d7850106220ea47ec8f251e3632dc7ee8da509d6080c00f8339095e00bc23084f31106116428e885b0b92302471b8d030a99216e602820519b5147675a8d4489e716cc36f86bf05aa24d41588bf9059a0b242e489290a3a249a230c4eb0aaa14dc71b854d1b6a090423088830351118616682c910b5104616482b6846306f438b81b111c9080e5ab801f077a080c65b8fdd1cd21542101ccb71d920c447ee807d075239a4230823118ce091400f858909d60f045c183131d0612bc2d986e90cda0b8c36f86971b4a3f1c1648203110611d47ec8459112200bc0d48295052e04e42be80f907e210444be886c840724d4158885b124e247449485c917fe32fc10184f288c32d5c65b8fdd1cd215447ee8cb7003e162427585010a9e0ef41e08b8306220c4c2578e830b661b7c34b807d1a4208c47648eef18ce05447f7827b1106116423a8fd9005e06a449b8297052a15f409c83f108c203e46248411194221ea7ecc14b1fb108c611881f49fdf25847ff8f11125d3b2605c8ec89fbb007c7e9c3b507793e3611882370a553c6e65b88df036221fa5fcccc7040a2fe26e4c5011e3531e627a89d698cf02d46e44c4998f22ecc624863318cd3bbe7248eee9cd33cec7344ec9814e097a59fc03d167d3aee183802e9c6725bc22189769bbf036c08a4d1184b2086200fccb7003d343645481b1121d32de15f8f0e971b108c2bb84b482c3377c171401f996e007c048c43b08fd007e65b8095003e3da42c484b5096e123c248848d0b8e05840b18090925716145c6424f8b323f4a048c57708ca11b4048847f0af215dc5958077049e34a401780f7025a047416a81cd19ae24ac47381b1110d335e5cd81d31919093e27585710af224d45d08bc3058a14dc2aa824f19ab0a7c09682a68487090c2a64cb7803e369465b80770b1212d42bb8491012233541d7802f0aee052c232857908ea062c08080f699ab3f742344147828e059a668c0d52019330624684b4997b0b241724cb7803e3e3228ec4870a6614725a4cb9519aa0d9c66b493799ce224668685c91a211cde0a484648bff13d4448401f96ae007a2f0c5a7110615f2146c92b126d007e39b81fb003e15647038e0485130b2448e408b8066019200fc73703f6013459580770b1212bc00f80d50a9e097c1db8335064e02c405c8231046608d42e3816102c6022c23d9009056204dc7f78b4881170d5c0268b2b00ee116477b85e1056204e4146811d1c65007e1db82890aaa12bc0268b2b00ee16242e3816108f60f8c00f8e530a9a02c412083271fed007e39b81fb08f60f8c03b85ff047a007c045847301750a261db833505120ac45958ef708b233340ee8ba4926b3ff449a45ff83ee3fb47644289866a0a242ff823f18de0b640c684668bff013439b81fb05120c9c03b805f11062c9425783130b12116477b8cbd0bfe0a5c14a857d07e232dc65cc98b059226ca65bc4eb165632847cc80f9027132864be81b111b525f616488cb8362232a2ffccd103fa3302149c9a7059225f2144cca100ee013439b84af064e116477b83590b1217fc65e8da505120a4c0d4857d080200ba2ffcb2b0b123aec2ff81630b8d3286026873708b20c9c04584af03f62cac03b900f1942369444181a9005e040465c4ca19dee07ec0fa80b9016a08f45958475194232da807cb2b00ee162476485450a8e171c7f68f3d02c6007c2ff80baa01b3cec2aa4cbd999a07f465e4ffb89fe3fea805c36b070a2e7a39bc095009a1cdc06a83b704be08cc11880b1064e01dc2c485c702c23fbc0178f4108d1402644181a91fde00ba803c47508cd1cde39b8558a00b224c7fdc4f711613fb6297854703e11cde1db87369fbb05842e347178e2e06f2681c2410351220e138900490e7017c0588fdc8e6f1cdc2aa471791061c5c4394b55831604fa439c8730a7221d2441c88311091cde04a873716aa340c257804d165601dc2c48e9d064e3fb42e3816108f60f8c2a682411fef3fbc01781a904e20ac45c74fed9fda0f8c2e3816108cd3fb60268737165601dc2a682410b8e058c22c813902820ac41468e331973047409c4b559a0602545aa81f4994332e42e48ca099732f540e98cb8804315fc0104d03895e13ac04a80770b123b2429785450a8e39fc0f8801f1d3a022c2e380bb02c63bec0f28537165617fc23d846d1fd917fe0b784591dee3fdc5d28d03199a33f464b8d0700a6032403a83cd043e17fa7f6cbc3110e21dc42c82651fd92e3e7fd8b8ea00b09cc01750038482072a6a2c58f1a8940062e585d10b2e318e4c882c9137506f62c781bc926f25a416789368bc3341c6818c9719ce33f45d28d1118c608b4260817b0bc13ffe4d88539135d388e16485cf1bf60ae24b3cff7028124d63918ba1126a0b3c4b34935926a14e4499496792ce14e44b248e59c4623927fecded1742)))) (q (q (ReplayFast.packedGroup 6 0x2f9e05f82b282b305645f34b118aea2c42827c07d00f614ba826c1550329412e20d833c978f0cb428684b684eb00b401582748d6f0cd45c6455f99423bcc35b855f178d4126404846b12ed411e01583ff208b11a4773846296372c6c650504389f23b92820c3af08e2118a729c07b00fa394a19dc33b096940fe2488e9ca07b28f481e8afc968f40bc53f8b47154140f61b68af2a0770db4577503994fa29ec53c80cb190d032606580c9159540de1e383e8a06b2424819c1b310a540be817843b08fe23fa818c1b70362228a817c43b0b1211fc30b502d8bce1af2815c2f3056108562e2839509962cac10a50298b12162c813c9ed204b06dc47b502386fa0e0c57350218bee0c5280fc0cb0d9935ae2988d6aa03b20ec07d89f2a03701246ba47a98b12162c6ba4767816e35920b5c0f90b8a161c2c5816b0ece1ea280cc0fb1231405e21d858909f611fc4fe4a1d8082287280ac56d17ed404e2c5883111fe03ec4f34af1885610a457850118b4e0a9a807c4930a553eb62cf8faca013369c58a8552988f326c623828119d119262358648a00b162c6ab4fff9fd200ba3d1c4690f46118a7fec33508393bfe167859509ea1d4c77f8dec99170f8c1ed8e8a8ea706fc3a946e78dce074c0ee8c8a9ff7014c02a805916a12e260ef81d117113fde43881b710913b96772844316353f76027841c98b30b3c13482b490f7124c43d4be39fba31645f14fef8a863a2a7f0c5c502cd3f760ad8be297c3056c0a98be092cb338c25f8c8c9267259416789328c1305d406786089f9708f40fc4f998b3e06fc3b946599a7a0b1c32c4c118b0611ac3574be9889216da5eccbe917b1303e00d806a97d3303c0aa8c1097c72fa40a98be298b3056462c4f91836206cc48a4f3f9e7e23047c6c1b110c93cfe0db81b3108d0a5e0e781cb052e36b2797c0e102293c8615f81689ce339c431a4c3582ea30d278fc03100c93c6e2ca8593127503c6225814108f204e420f82a9031603c2777c3a908c50ade13482b69dcf061c0a74ed1889611fa75dc1550076020a75cc6770bf93a3606781949c4b1fec0df88369c33122c28184b28473068411c81c89c1f0f64185835c9bbf0da41f3428780aa015c14340118c2a00441fa8dde9bd30ed42344da78482073a6d2c0fb1a5711ac61045e58bca34aa6c4c5851d7134d62368f4e96830fcc21f8b41081d340e2c885390b9533e64c282cf12a51b3e36784c299ef124c2704c17982e151429447058d761c12679c5371d41338615e8e0e99bb10fc66e8ebc8c3f166c6c48d94828b00cc06e8153018e051430f8064993f06042148dde976b0f4c79f4b3d878e10ac79f41f581ba05c40a241a783ea07c40d38528943b0bec1b187bd88120c723dbc3151d1a1b4a3d9c48d0a551eae2c98a1c87ef036c1fb84368f23004c3c7478381f63c4a3b6c265056d1d4e13482828e7b0cc476844e3987a3fac6bc44c596f613045cf405180a21ef400987910a223b0402887bd00261e442888fe7098a1e0c3b680510f7a1eac3a980b1015e018402f805d0b460b6c5da82cd193e10c461d44c580a21ef40098f850f21014627187b71fc201443c1873d048a164426285e28e7b1cf42aa477384d20b1c141473d89c63f8402887830a6e38ac262c2c90ee5014639e84e30f6e004c3c880510a1a1ecc24185911fc2096415e8b3d0a6e16bc71586e5058a1aec17784c505522ed259ecea10e7b004c3c880510a1a1ecc0d9873c80a3138c3db85911fc2014459e4bb984b215623cec2590aa50146009879100a22ee43d940518f56004c3c884e30f6e16ac670879d06560142670c0130f22018402d83a28f3b1a5c0098791062602642e0840d06561e725dcc06100b62ee2271c06100b6004c271879109f62ee43d94cdd8dbe1a5c20644e380c2017c00987910a12138c29b8e2b058a33743b68f110ee53376030805f00ba336e2d389350af20a9a282c3310a09014602887bc997f137480143bf812a0efa65dc5311f9532862988f2e961706345854b3781862cda040c0c10101319e2c28d34989b16941568f20989315fc6f445dd80aa1772612c3c519f11bde03886f6801701540054b4782e6377a366c379006e0192002cb4706da35b4366800f000a386212bc5811e3d094612b82510175302607d8d96980f112c20f4c059dce32f25ffcc2513e11bf637e85b297f301dc03e83be97ef01e403e846897e70b1c1714b838a96155a194c48f065212c24d3c5790ae20a8230fc61f0bd9136e26d857c92fb11b423c4937831a0b6249ac5a709c923367c8895891971244259456596ba138428ec5430a9607e2203c459027d007e7f1801e8407085c10c825303f1007e00f80910405093e2a38f8d0aa908c6626843f0886265a00fc01f10b63bdc101cb57040632dc00f8fdd07820ef41898335075211ec236845f0462147412784070aca14cc38bc1b1123515962b282c90b9e1eb43834565932637044c84407880e269a118c58f0b6206f436e85371a8215446d384eb04621c5c164816501f2232c7cc856507e63c5c466492984ca1042472c1fd05c5224619a8f6890f7150c295487783fa39322e8c46d0ba1080e101801f10b70cd41e046b983ca393228ed00510ee221c45888b30592165c24385390b9a1c0c38386b90cda3894262420384063432203c9bd11ce) (q (ReplayFast.packedGroup 6 0x18c09b82b104f6061c0b7813d01b2162c502847b08b20d7c55780651b8a29f2557c0ed06be3e9a540c13d01da00a41298a81023a04b40a34a8181b216240768253003a008c7138a0507860d3c01580170052162c01a8a8115e20cf455785651ce92abe1e185890b0e153c2898af7160e17ac70681d30d9a0db455784d315c92c1e2c385890a2613ac3088b0707b20ee2583c56b0ad2354413d8113030205fc37e8b0706da34b2583c5890b0e2bee4ef81b711e92bde25c903909a6074c5384af181da00d41e1835f1ce92a06076803501b204f4129801d0046389c502802b002e00a412d8a7d150217ac3088af1160e2bb43538afb199e0f6c2848af7039601d418185d515652c1e1f083910aa12bc61e180530b12161c2c5833d15ce078457e854f0a262bfc25c8c8715da0f641ef84d315ee2bec5598181045a3be2540c0ed0056005c2c485870b1638340e9835f0aca2acc19e851309a62b9c1b38aec940b032c0638a9e827b0d3c076806301b2096401a84cb04f6047409e8a7f140a044c6b685f1146201940658af8946303b401580170b12162c1af833d15d20de457c4a0582fe074c571828f1569132e2c38b52869f10ec0e4c47f0c2d070e0658e76828f07240e98aac81db005c00e80230052096c1298259038601ac0a3854f099614241ce81cb069e389c1e18a0507d2048c0768e311fc22b6452d86192025281606c8587056204a413d8e310c2e2be45778a7f160a2ad455084c1045a033c0b9875f0bb9185e30b86198c32161c82f90288c3316242c39029087e06dc50746178b1212fe30b88fe869f15a42b785870ada046c1f482b1025e0d3c15343e98b122b7c56c8a7515a62ab421584c112060d360db8a04828f096c00b81c300d6096400e80230b0e094c2a883e90a9202ec08d834d028e12fc15881d51559051e00b806b0aa2046c1a680290ad215bc2e284dd1be6186423f8a31054204bc667814715e22a0453f8a67160210c48094a81940610ac2138a80946300a46f9801d0046398c1478ad9140629d4569843115b5280e2c390171405186608d85690ade15b409a813105420d3e0c280f6869b05bc25c835f01b22bf467b8a8304f6044c30d867f097e137457983c7069e0d3421582fb16060e6457544bf8ad215bc2b690110546061409780f687d30964129825b0386154400e8023005215a42b781cb07d233dc08e82a705462a0c7318135160e2c0c214902e87d30fa41298029039609640e185690ade2d1c83184bf023a04d415144bf84b2094c01481cb07d2096c0e18b4720c6154400e80230ad215bc23f8619054e398c57884bf14e22ad4518902e95e329ec5778af1205d418e2c382b115a612fc5564b478aa200ac54643e98aa200ac1f48a8d87c20d721f4c25b03862a3423f83e8951b005c0358589073204d40958131199e2b4456d8a7515a612a42188a0487d3094c01481cb038618641f481d515611866091811d025203b47718a8d15322ab452d81531c490fa61f485870c3228c40ea8a70946310ac31bc1d51569186627d8a0887d3162450641c3838628da0fcc43f1399070e12c801720c20474510827b0b12036401585870b1628941f4835f03f20cf4289854f02e6044c51884b9147e18641b086371466134c513822d0336070a1f4ca2504b2418413d80d907d203940738a21144605e4089861b0d262d1a830c587056228b25a3c0cf07dd0fa651280cf04b2096c1298b47199e153c51f83cb20c21a2c1f45061947e287c00e80230ade15b40fd8dd70bee020450d820b145208a40ce81eb0a3628d41ed80bb08be046c07b4b47943e2894067847b14761bb4346868f0c2a18c40bb80d9002e06540a98b47151a28b4076806b14ea04ec353839315a52d1e2c382b104f604743698a21205204d407d8b4714fe417e21f890e9f4f00d40658e1f00c9333e00e80230ade15b46b2818b030e03da2b2c25b06be07e4667856515fa2b9c576837320b628da729cefb042d159666781f906be17142a88ae70f52085c2b283bc999f07e4667837f15f9333e0fc8ccf146d33de2c382b115b9333e0fc835f04b601ac0248ae703f22bf41bd8af9026a2b5a0fcc1f906ee0dd41bc8b03147a0dae09a8adc83f30d7c0fc8b2b06d61ea4575838514611ea602687a886d740f41b58385146507e62a8835f0b1217142c58253199e0ef410b8527060e0cf400c81f88acb149c2b58569060a1ea479e80190ac9333e5758385070228c4574813515a12f7e2a18cf68c87190c0058b79801e0d2a586cb0d1936074c5d44b0d83aa07845bd41e383c6333a373c2c9059a248a2dbc0f3029d0a2616682888a8b1b9c0ef81e103aa2de200ac5510a8a00542db857308fe11d40c38de8802b00546bd477d91da365c4b740278b323e9a00ac5510a8a381c2ac877d002a009c0c380bb01aa2f7a013c551076a11542a28e070ab22c3470e4015802a009c7298f070679417606b905b809201aa586c46908ea15cc2bb80a30b7214bc1578b0ca0af0064016833c8efb004c2ac905700a2115412285870b6e357c2d28e7b0ed23d3c3be505780a2415c82cc4550b6d415e23685731d8d41561f9843f081d192607d8648a00f111c23f4bf9866a2fe2054c0ad015201f403c9006a0a7089c2ee505180ee008c00a807902d2043a26fc5750af2137a602c2651809) (ReplayFast.packedGroup 6 0x1a2c30a85f701da05cc21581188003162c0978047021e05445248a7515a62b5c0b9800116950fa62b4856f09960a4409782a2856707540d481a10ad215bc12c81fb20c228845198a1b054605cc0608e8f143e04cc51c842b0232186c3498a3703c30f1c6ef41d58352015c0d085690ade17142c3858b04b609640fd806103aa0ac415382b31442286c0b9806f01823a3c50f9051026611fc51b81e10a9e28fc11683cb0c7d078651c8551147a398c0f08a3a856706a40ea812f026a07ec0e48291949e29fc7478a66842b29345328e8f14f907862148a0283ab06842b4856f04b609640fd82a320c2292453a8e8f14b6011c035838f078106a60f082150ade15ac10581a90342007414881d514790a460308077008a2cac1c7802f06160ee210ac1e10416068412c821503aa28f45618a8315fa2bcc0978073044a05cc06783c705f229a210ac5690ade0a8c0ea8cf683c307842a7820b034215a42b78259054641845958605073a08541f441e183c2082c2a7863303420acc741821505210ace5108a29146e146c03980cf079604cc5b68a91147108560228214852318cc2c4856b0ad2161c27485131c620a4428d839d0c2e0aca28dca21145228dc50f817300e6033c1e582f981b61772159c05715822bbc57c8a7f00e61bac1e380cf02e636fa148c12f02660e820f0c54f034228fc595839d1c62185c58241a1803a161c12c81a104160acc158827b03c20a3c14882f90aca153c0e9851a8c6708941168ac48a37031c0298aa714e2146c5598ab900e605cc6b68fc08acb0be406382b304b2161c15881e105220a3c13d81a1003a159470685eb0c22074c28dc58b14e21b4c6e68a571512057c52942f9856609642c382b103c20a3c0e98a9483c30be428d81e11545146e159858704b218cc09682f914de04cc52a80db153605fc32082b104f6153c54f8a05154a0f2c52142f98c8201cc1598633025a068401a8053018e0be453b8175044e146c2a78a7d150a0f2c30185ef00ca1b341af836d14f21ea453d451b856618cc0968a3105f3031c320819d056618cc09981a103f605cc17c8a5d044e146c0f08a688a3701cc029854f14ca29ac1e586010c06375c2f781eb0d9a146c52f83b714c50be60b980c70c820674039856f0ad209642c382b3056218cc09682a700be09ec0d08077006a014c00e858901b61b4c3098d6d0bb217c417c806506be1594289854f038a134c017804d0df62b8457f8aed07aa290a37dc6cd06da2b92320c56f0ad209642c382b3056218cc09682a7026609ec0d0820b006a16245398a59152e1b4c0638d6d0be201941af85650a26134c55f836d157918ce12c858705660ac413d81a10416018c00e858b148a290409c8a5302a2057c3208a8b14e618cc54b46418342018c2c3825905660ac45228a410272162c00e8a5302be09ec0fd819d0df6031c32046fb953629bc37d8a868c830684031858704b20acc1588a45148204e42c5801d14a6057c0a8827b0c8229dc3198a8e8c8306740d080630b0e096415981390b160074529815f056209ec0fd864114fe2a4c37dc7b71b9919060ce81a100c604e42c5801d14a6057c01a81fb150229b40f4863d0c8217bc34980650df61592540c1750342018c2c38259056604e42c5801d14a60544158827b168a18bc30a8a910231290609282951481291612c858705660ac403180f902720a540e481d31569290e03990529483074c52b47b78c26375c0f44639a0762be2159ca99018e06841058abb033a014c0f081d315ba2ab42a7805f15ae2b7c1e586390bd63834366835f06da0acc5684639845201cc0fd86390d0a07ac0b781770a36036456d83db15a90ace3d48ad2834300d412c81a10f6e032c03285eb0c220acc524858705622a0413d8a41153a04b452286d314852a760e48a4e952311fc30c4a818b0e0ac413d8133024a293c521847f15022912159c7b7019606841594a818c3205cc08c47b7950206862e28217003a16242c3835f0aca144c5488a4d03a62acc02f84d3034208e4576827b06ce2b9c1de8205009e299456b829514fa1edc54f4a918b0e16241af85650a26171410b825903f60e0c1b68a910b0e162428981d3155e134c11c8aef15a609ec14a813314f629843db8a9c955f161c5568ab5056204cc096827b14ae29c47478a949523292c26981d3148d0ace0fd82b2950329340fd8be694a7012c087413d9c76146c34586870759046e1e1818701b1045e027810e81db294c0408a4281b3171412d8e271c5201dc10b401d81da28142c585891502005c015833d0236161c12c801d026611fc1af82b104f6039407680d9027a383430c85eb0be61844349811707de29f2540c0ed04b2161c00e82b104f6046c07380e5140a04f45408a9114f237346b685f120463832540c2590b0e0074158827b023604cc07280ed01b204f41be8e0d0bd617cc308869308fe186408b86fb1463078454146fb8a9e29f454283cb161104f612c8587003a0ac413d811b0266039c07280ed152628c453f86fb1c190076076801d01962b5a00ec0ed0b1204f400e80231c4e0f0c01580170b162b5c578833d15a22a041bc8e72827b046c07280e701da00a42b68253027a06342324a818d9a2b5a0a3c1791c1504f62b4856f0542051a08dc0ed006a2a042b7856d023603dc12c858701da))) (q (q (ReplayFast.packedGroup 6 0x2b061e68d8a866711341994a058ad628122dec2ad0b7912fe1e384be957701dc7104ab9817e3c7a55bc2591c892ace2138bb483eb054c0fa4ab19eba4002557c5831d511b562c186d48d8f164c36343c387863092553c2bd1a212a961388f70953b021c5e54a9b9ace0ef254bc5290a5e0f845904a95818241321b2c1791e5d03661b280d895233d5c67d4a058ae215e45024a8f821a04143ae423f847e073a486c4fb13e91146228890c8a1f143c520c32d096215c47f3491b8ca60a0a48bc4fd0b420d1424181bf098d1d4e2cf87529227040c75949058a02154247dc50d0ab123ce28382af1e45235622686568fe70afc6d54421857e2902199c10b066610823b1c0f91f5d1d866b383b88d4b15fc5ba46a189063eb234ac2c7056e054c5e0445188a211ea261cdf519791146048847108e6114448d84c30aa213ac54786e90cda155412287610ec6361446a44c388a2246c236853708fe10ec0de445188da241423f844908a223ec47984c30a0e154429b86a10d4a1a545f28d771f3a244a352c5991dbd1a8648284c30b3211fc2838559048a154429b844911f611b423585cb0fe61c1c70e82bf0cda2352261c90508fe112447d83f308a223cc21d846d122e16741a28d9f0d421a9435886970d76130c7408551122613ac241831917ca170425644c3922e1144479853709862a4448944c3890613bc2614a9389ee06fc6574a918a163a041f18e08951f2c6448242ef857a0bba545c33d009a0ef2544c5310a6a2212543c17702ea1bf2542cfcb04252a0e2468a8197ba007a31dc0730c7529de027904a84eb09d418642a385420a8c11f800c94e7364c1414a718b2a29be2bf8df094db09a43684a6b807a0c7475c80828ab712042ad8f1d0a55298e32085771bd1188630f87010e0e191c32d866d1b2e32f431084108c2736143094a619c8e14ba52fccd903a232c252ec02d1efd00161e3800494b305cc0ca4a5787f20ed43d1842294ab14c46254a4f899e369a524c32d096d291e1868354948b00a40168ec50679290e2858c2894830aa41784a3b9d1a370c7094a318ea640b47d64a23857a36aa502c30d06b11cde2398736868700b40f881f7047a0d0a501ca0316d2074c6344a0383ba07445b349338b0a35622dec4570b4a16f22a3c5471cbd24be2a18e96924f01f402f82411cb91ede2b9857b05411e7615f82f085df0964177477787f2163c3e1842308760c4c58d471988d603ec7a384148c1b0cac21240fd8c1a03f237dc1b111ed1bae29b879c850b0a142148d948da7079c62c46cd859a3e52332cc23003d190e0c684748c830ed42974633907611ac4f9425f9aa6097a309c2bf05e518160678e7c8bbb013410245d786be359a006cdad0395002e1e3817306d210ac005800d0c85002e1b481730856002a0f4c30503d11596053835489b7135c26d451d879608bc301451b818e0192005c00b0695132e2f986930dd912fe1b08e608313062409043e99ce638321aec17504421a12159c6890dd90a461148664851f0e3c82d42179d961db20f4c38d0e310226160808902d9072620f8eab0eed06a65f789b8834326841648978833b066449882cf12c5066616682c91249046e49982cd0592249a00ec92f059e2582000c1a100020074512403f8a26154200ec001003a04d40e48aa0803b2a64000c1a1003a161c2c5825b04b2000413d82b120c200fc023812300d6043c53a835f02a205cc56b80cf1d1a03b6725863481b30bec25d403f84b2161c000827b0562296c0fd803f1492068483080d914ea04ac0e484ca81b3056c01c8173169500fe12c8587000209ec1588a5b0342418402d825b04162cac0228abb1c6201cc0ce8617007e132c0958393073229d40d48ad715a62b4402a817301b62b3c06783c705f6089c6e54001834209640fd800100be046c0cc9061146e2884067817301da04dc50f828f1d1e036c3698a2f1436184c1058dd71452067452181e907860f2451180d9030e28ea076c5690ade046c12c81a10332418407681330542288451b801d0566000412c81a1033241842e28e53038a03b402f82170a3a15442848291031a03646458b5c856705cc067858b14a6057c0a885d7144506660768131000203b409a811b0b8a0acc11c8df314ea296c10b8abb0332015406d86d3007e2cac039861307260e642ec8ad305f62b42159c00101da04d408d805f0ad215bc12d82a10352011414ac04907810a462c3858b042b11ec22c41a9826a01ac718839307320e742a881a915ba162453a8ad315a22b6c2188e3c83534054731411b81da068409581d481db11fc07681a10b12046c51c847f0c3212fa08dc12f02360724533411b825e161c12c800105620a3c14a805f03f6072453f829115c605cc06d86d304162cac309861b15820d7c6eb8693033a07a45498af9019e1bb4521811b160104661f08cbf09ba00b41ae4001834215a42b7858704b207ec0008a2702322ad455682b1025e04a41538a5714e240bc747842b0852291c5588ab716562c2c1ca8550823304d455640018342000408c81a903ab04b451641a98342072451c4119800204ac23f812901db185c56c400183f606a4159800101da04d453a8e8f026204d452d40ed826a2922000c2b303aa06a400e825903f60fa4000821501da292c53d8e8f14c103b606781e10d1a) (ReplayFast.packedGroup 6 0x18860788ed112dd03c6078841193aa08c60db88ec81e303c4144891d0c4210441188ae48823054410e843b08f211b427d8ba0843b09a469f8b4d1962130c78086df0dd20f5c32d866d18b210446fe821d0ded18864e1899b11de2b9421d843f08f211b43104ae59b6e2d32078c28912d625bc078893b9b6e3052496c09502d1247649e891d1da224b449e8939127610fc6db8ae4856f0b3c6a08ddb1b2a11b415b8adf82861f3a37bc0cd0ded2b1611c8f64952f03ec5f54a8f836e22e24afc43b1c6625f45d04289851224b414482cf12bd128e2518e8a951709742aa49dd89ea2772530c1b1036623ba522cc411e25247e1898c611b11239643588b5837223220b3c16711e9220e1608e0282cf06e4449407b830a059a009c01300f50ffe00983fe90e7004c56f47ab80262a5a3cdc013151d1e660098a608f2b004c522475d80261d72309c0130c25151e00985468bbb004c2ee45e1802617823c9c0131d651d9e009876684a3004c1284205802608123c8c01311051dbe0098ec48ed3004c776474b8026389a38ac0131cc51b560098d84894b004c6b240bb802602ea017c013005d0ff600983fc8947359c27444a188d6209207ac0f508cd127e2c983f304d2128c250849f094a1b52251c59307e637bc2d686df0d2e29b4251840c8deb0b8c2dfc1e5048a3caa17bc45508fd0b6e0488ef6829f0afc70e40f1887e25b2030ca8b1af501761da8ec708ce3554200814e80a307147e4401380c2004c157801300ba0142057c3671951017e17d831c80b70afc17b4013815e34a402d80af0b7e2d8c00980610e96369438a82bf1e1e1e6a02dc0af0f2202bc2c9805100c2162c02f805b05b603c415480f900261d2c3b4826317d613ac37a474783a2289a37ace7b0a89017622a805c85b7112c02ec05d00b604fa16cc3c7069502c616388e51a79018603080af9c620142030c2db00c20ab40098d290e9606dc3c986f50a02004c3a380af05921dba057c2db00c20ab469480130e8e1e542c8874b0dea13ac05880af00be016c2f181dd03a20b645be46f5802606dc3c9874700be017402d8ac509662e642bc85710f2a0a9c27a85911eed018603080130dea1e643a587ab036e1e4c74f845500a11eae3a580130a161e6e0db87928f1f098c60c406185b6018402d82b108ae32122f2c43f0bca11ac45a46f5923e0b6a250c4a10de90b6e028805b00ba0b6c229813e85b72f4407c82db1a52004c02e805b0e9604fc21d878f0f561dba3c6c46b20a916fe2df844308821e6a2dfc78f087e1e3216dc8730e8e02c405785bf188e0b6c6968507059a004c02f8ed70f2934b66238e409a43168c2dd4c478a2216fe2df80b1015e0b6c3a3806100be004c3b482cd188e16e42d189650f29311e02f805d188d16fe2df80509a233d6c2bb8ec6916b10fc206478983ba2e1a3a3cd210e8e01442298d2100b622d428687888aeb15d450a84fd13c515d627b84f113bd137e2bc85750af6139479c84de99ef13ac5dc4683866a1a0a1c4c48309fa0e2266cc50b089e3a7a667c2650da212042594c5b808e01aa5fad03120691a065958d670d020eea061c0c317fa03445fa40c3818603146654c378b8a0bda61ac3cb07ae0f446994c3197320cf2340c049071e01ac2b2c305071e1592042c3eb1bf202121ffc40107fe00ba0e0c1c12006155a24dc11709690e2634086bb0712074c263417f893607bc295417b82f605e40b9817f18b505ee618817102f630da618cc3518612c8e76783810d4903de20080f680f701ec5914ccd830a16da65fc93d12aa0d144a74cb19a7e350c61e4c0d88862232489c05b008e3ffa0b2c10102c920be1f18554901f15641de80d50e4d1cae2ba857909c11c9e1de80a107711b3e7de88af0a66285a333c2c10cce1cac420466785821fd415e881f10661c9c41783f3101e09942c28b571086167436782450412199c2408487096621142a787b28ccf176c3338dfc8d9f0b045e3882d16ae210c27b8833068a1674393882f07e61fd440782650b0a155429b89130d9e12042438c251089244e16088330b3a1c9c41783f30fea203c1328585057a207c1de8213076a0b240f28845181a0ad2393c2c10e4e2104160872b836e1fd2393c2c1066a1c9c3958e9d0aee244a657cffd0aee3a72645c2731c71244e21184b50216244a634c44d0c1929ce53982e49897079415c4c49858e39bc7cc4c298b0235aa612c20d096a0edc2974c198b2a2faa36bc57f0dad23c627a84ff11e12fbe2c884f50b5d2f9e66681d1192d2f2e380897d1ca109e6163826904f2191432686470c9e1ba43348c4897932f241724bb583963bec1198212971307948074b758056006c0874b6989f613fc4cd491f8b560ac245ac061074a34823fbc8b50fee03ec48f4b67859a0b2445a4b5396a635125aec2c7056d2d4e40b82c92091205e4cf846b102d2d2e28c81ea968f27b429889f09643358c49444c389863af258ccc1913612c1e58384508c430b1c13486210db52c1e40680fb12f52c164bc878310152bfe71b8212844f08ac1138c8085230f5c1484af78e32207a578c15319792b961648c14831303bc0c44ae1889a359c1aa83df1d612b7e081810b005d2a560b88a94828b05c40a2400b819e002a0f0c0cf03c12b561d89046958b07745c44ac381823aea0aec46b02b9)) (q (ReplayFast.packedGroup 6 0x19c0d18e310389071e77d8210838b019c0d3c4fb034d00363db800c834f13d450641a389f613fc4ee4185834e14b2033c06709d6061416881c6830b13ac0338e2d0ab209740c2847b08e612920c2c5a700ce0aa427581850ab2097412a84210b5638b40e283e50176047c17889a705420a742e281a304c22dd4489840684c3047c2d58b5e838b019c0c283e5055238b427585590daa0b5c08f829d09ba169c150827104e60bc42e289a7084207145ba811712260e8a0e2c4eb00ce0f941548e2d0ab21b5408f8bb908422d947b58136830b019c15481c501460b4408f87b7030a04dc09d8423089a416a0e3cdff1c5a13ac36a8558838b38b403384eb0aa215642a486d4830b13ac2a885490ab209740c282d1177238b40e283c10fe636ea0e2c58b0b4e013c20c83250f2239ec26d829e83430fe43d141859c5a13ac36a8b83017504460518fa480cf09840d08067031a044474b406780ce06840e381850f9d06861308067089a38b427582d7038e047c0d08e17073e336c19181c509ae05220e3c26100ce0b5c2a4854b089a38b427580bb00d20cac1d341a186a20464808857b06661e420c7ce2d09d61d2c2ac41498b160ff42f041118a920442033c4eb04c2019c23685510a6e38c420f81bc822338c423a406784c20cbc088806701b3124c2a18f5a810f37f44d6406784c23a1403381c5038e0cbc2c7827b1c5a0d4c043814902de10d412285b10dd219b436e869f0dbe1a5c21b841d066e063c74c83f7182a036425381a0886f107440b443589d6155c29b818f96a6063a0a4c26106a6163c1978e850b621ba433680671c5a13ac2ac82450e962aec1e08313029210766fe879c829316c436f8697102e0cdc74c840d1e8a2432043c149010d0d4e1d78352810f3f6405d8087153a0ec401743f78b621ba433685c91d320b8c58c4149823e05221f2c54905ad0e962a1855086a715241a983e4831f35143ce8ecf05922c620a4c149031d036682a83f3081a0fdc21a8437022635bc06c432f9d0a107a033c2611d0a107c0338111858a13ac7618d4480cf09842d38e2d09d6044403384671c6a0a7a088c2610b4e13ac0888b1119aa0e92088c26109d638b41a88f15022215bc39587910a960cbc2e38a9d1eb20f02088c2610b1e13ac742841f0b621b7434f85a7054e335408e83a7092a14dc26a841d022218dc2be449589d638b4270832f0eb9119e58883510f21107e77e84fb18a5107619b8d45059213ec4c0433789f626aa130c467100e0b5c29b8549092a15ec139827104c211b423a81bd030e10ec37b841d040a11a2130c49504e209cc130857b05ae163c29b846716d2107c21d8d4505923ac43108f1701f2108c19b8204883f12542bd82d708ce107c20e8935860a3df224ac2d70a9214dc233858b0b4e250420f843b1a8a0b141fc84db19a9107e2338e2d09d6125449a81c507f70fec20f841d064a21ca1fdc3fb12760ff224ace2d092925062c58a46927721cc19b8424892b125c24a48e588ea061c23444958aee1254439841e900f3b44233c8e505ae14dc49d8806810f119c0a480bb077a118c04383fe92770b5c29b88e5123b36dc0de48e589fe13ec0fc480796d23514164879d89f626123becf3108a11bde7ee841e8c43232427c88d0894311ac3f6449f864621ca21cc46b17b504462d383f10aee15ec49a82a7067e044421c40f7829603da176c46b1069064661e8f551f8d059e078894103220bb44ed897513be3b4441689c902ce23d416787830c8a376c48e8e4c85db03c44ed819101e2277c0b38ce11aae15b439b82dd04762ada0c8c0f113b60244078894111ea06444ba82691da220b44ef89c90c921c6429883131af6279210ecacf1aad0646078897505aa250416789df03222b3c6ab8166832311fc0998ee302cd03c60c8862101e2087421d82ed12de0adc3e18645093d0bb60c8862101e2024410e42db8dbe13ec6f6421d9d7a1b7415b821d12e10a161628ce0843b288c47240f185b618840c880f1043a0bb4142441189422702176cebd0dbe196c62c81e51bc6050c13486dd0c9e1654167828303762d342368d410afe0bb423384651ace0fc42b9857714da352424184850ab62782176c64713861e0c477428581e20644310821d1d7a1b7c323896b0f06232210ecebd0dbe201c1678d450a6e3a8432d87d71bc631640f3814303ca298c41541918512064410e82ed082225bc21d8595050a11b42e787010f86191c24fc0f90ef90a16134859515be378c32e86630ca61c1c14289ca88233af44b782b70db90bb61448091182a11b4756421d8512087469c8091043b30542368ead1279064616d819083f307e44e1419181e20a2420885950dee16c436f86dd0dd2196c34b864f0cda30546a283d712de09a46f18c591e020a1c141807102f203840cf82250322127c65a821d05c6054c0ab82ed20aa270224fc5950b621b7c2bf8817132a3a6412b849f1696379c1b246f7851224ea0c8cebd0dd219b460a8d4507ae1b7c4e188271336304465a82e30a3207fc0c8863a88230a2460a846d08f624f202dc05b0f3a3b840c6847a81e3104476880f10c421bdc0488ae4923b079455b46f792e21bdc1628ce111c91bde49d84fb12bd1886547893e81e30a2448e80f10c421bdc4cc8b63087604243e14b6382a2087237bced101e1) (ReplayFast.packedGroup 6 0x1b746a081908043037c1998109031e16542d786df0c8e16ac15881af065e00843ca88dc804316542d781af065e1b7434f86e50d761b7c2bf83f3087e0fd43b3846b0fd200844028501199d0fd6229850d1a1d0cbe37286bb0b2a26745ab8bc7083d06be2258cae81bf1edc084818f0b2a16bc36f86b10c8e06bc06f81b70e56236a0d7c8e110321e0c4d040df86be16542d786df0a623bcc3c680df11ba236c21f840b1d31037e2ca8ef30b5e1b7c02186bf1d36121429886dd0c9e15fc13181af14e20a1c368832f06a2037c1fa8d7c8f1b1a5c59787e911ba1e3446d47b78666063c22587b7102703e479447b78b2a16bc36f864712261e7677983131db9107e3db899486670ccc084818f1a76107c3ce88170ecf16542d686dd0d3e1b9435d86df0d2e204c46e88d911b61d9c6bb48138b2a16b436e869f0dca1aec36f864716ae00843c18995133a1ede3db89a28043204440a88130042206a3cec41f031e165469d85ad0dca1aec3ce88dd11b20cd47b487b711c51e760c785951a7616b42edc79d0dbd107e0c785951a7616b436f85db11be063c69d841f13590cce5e383328f2b1e0c40a4333821216540c788d5066616b436f85db902e26b42bf8db28213176c37181088ecf0c4c0108f6911c51b8e71886f6821304243b380f90dc51cae5a188d88dc716540c7857f0b5e1b7c32386e31e2621f447083f3090a1cac36846e38b2a191c35f8f1311c2237421f86e28213063c08487679dc61d9a084c59501f204245c588da8bb7176c3ca86f78b56007a2edc795031e165437b83330b5a1b744cf89a907e6308c4d784870bb6237a3cac6f7031e165419985ad0dbe15fc4cf89a9135a0fcc2428a6d12c11bde37b8f811a751bde3ca818f0b2a16b436f86bf0d6226b458c848519420c4c1df86f6917706dc45d487d91ba21f40dc89aa92273c4c470490d8b5e1b7c35f88f18a6209fe242827f1de51cae131872a8a97063c3ff81b10a95231e0db89f490cf315400f480784fe32823ffc5950bc607447cb47b7890e06fc1a284c68f3b191c3418f12820b043408287928f2b1adc74e810d020a2fe43c9479183ae331a3b3c7670edf22040d888e08ecf06dc0d9884a8e5709a446346f791be06e443f46e38a621b8a010c3f30b2a0082371c485163609fe18983be8043121c0108345098e09fc37146b587e60082341c0f90d6d184e1a28d008aeb0af47ed41a3834615d22e4c0d11bed125e1148b4a853300943094005818e0012130cf0704c1014624b80508313029c2e440e385320622008c0e3002118862cf8a30827b0f1409e461380321e521aec0cd06b918160bb860483930fe40e445db8b0a3cca202c4051151172605687668abb25740dc8866877f220c7e883be8a970b1c43a441f8b661b7c32386b1090a247c6504405981a225a1eecee50aba1ad21a8c57f090a3bcc20285da866f251c60887fc865f26746088814843b27bc2358836838b3afc4a3418f831e2354197418f865e063c19b8c5500ce13ac5dc82d50b9216ac158821c831f0cdc0e280a3014e063a0e2c54b016e0cdc2758bb9083e071478a855107ba0d422a5cf73083f0cbc611832f1c62184c20f84eb0b92351429b8eaf0b92107c033858f0b621ba4336854b05c62c64310461399ee0cda26fc56f09bd05665ec8be102b2315a2a5c4d5102e2fcc8244337866e0c8e191832e866f0cbc7188337034d12964a48c110ffd0cde25283371f020cba19bc3370a950b7605280a3014e0b74309454b865e308c74b8537083e152a26ac4d5128918de31b88650a62219a31bc5330a6a2572310c41f1d9d172603384fb033915ee7b08f748a97019c6a284fb19f1135e7db88990a6627d2252c32f18460cbc25284d709f61f7c2358899200e228a26bc32f09f6135c0d887ef08d623e4223890889af195c23f82ed85da27b2252c32f094a1df40d884d70b2a13ec3ef854b08763dbc72c80f918d222622a5c47f1145129625284d70b2a0cbc74c843b08fe195c20f44d780ce13ec43244a59d9e10ec23f84fb03622422197c4d7065e129226bc54b09ae17242bd8f9a8b93135c478457b89ea13fc2bd84d7105202446d2457b89fe135c63c454b8b56007c252454983421f0a270d00b17460dcc67d44d796ae129226ac46b0ff5129e220844313d103c62d580f0894b019c250c5ab093f13fc0784495866a12da233c5930b22240a21bc08d077910d625088f6883b0cd4258441987fe118a20ace7908da3bba173c2e70b8d101e2468bdc87ef21cc60343e588e611ea1a9c5890aa215645ab835107ba3a8c70443519cca0ef2033c067066f13ac2a8847f0a6e10ec48e4139919e0b2446f406782720c8c0334333935210fc4cf432389d62922188ca8d0aa10a8e25b83270edd04e61518e2d00ce0ccc19383390b560cbc22c8323003e13ac3b78ea3023a0cdc09c806b01ae0c4219bc5ab1dee3af436f86971b620c4c22c84eb01f204bc1748411082a13d44e242a39c5a019c199832706721e4419185891c5a13ac259876f0aee15c408e82a28667019c27584b6865f38b42758329066a1a0c258849110e50c8e5ab8066853f154414f880e85af3af4374866d0dbe196c16488771bf90a862a88f37101d0a7e29b8f3484c311343e1849f1db909760888726838b38b427585510ab2151c0008e6880cf))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec256405580aa3a8429b82851c55272e3378da080ab277402a89cb1bda1b7c32386dd13ca27a44fa8c1110c60adc44b49f5893a1df431b8783056e3eda4f4cded0dbe196c0dc84510da622fa4f2c86f0372233a4eec9050a6e211a482cdb71785211e1f28e2d1516155439383af0da9015602a85431d42211a02ac84713ba06dc6f686e50d7622fc02a890a908f27746f686df0b02211c35781b71bda1b7c358843507f227144828a5693bb27744f285431d4127964ee849d0b5609644f0c55908fe114c28949dd81b216ac24e83b51af6203c4a085129397127416949c987f227167ad8ec70a6e3fe2423c535108e37b436f865b093a219c7fb49c387b61b52433cc5910ce378a423c1b7108d0156750853700a9269e36f86e90c8e196c336810a934b1c1c61e42618b160fe45528260934703ec2558412933b124c2f048c783ca3fc2350c1e5185908ee05a823b118d015627886a0802301540084981891a309209ec2fd027925ae221893a8e6f3c14820873692bf33cc71549578a6e3c424a5c8651dfe21c20d2c1a50a5525262218bb68833081420c494394022762439c8731da904162bb8105084507261fc81c8821b04340b6482f9fd2126a3dbc82f08e907260e487b692830e5c23f493b81f63c345ac85ac927336043c14085818a021249bc8ff088223b242ec7d710ba1e0c4264929872e1162490ce83201a416a48fcefb171d24763848b8103a22e4a251c4930945246e0e6879d119520161a28a928d2b2d244028694922727ec2358844921b006404b490589023ada463c5470a5522f6637893708c922ee240881a90fb2d744338d3c8dcf0e5c6bd401d8dce0072433c1e50286298a430c46d0a6e344239bc7370175217e76d8ddd0a510e061c08b1e907f3bd42a8483996aa2c3a3ffc0b91afd12665388952868712641a187fe85131294144481d8b36173448d870286af36d44e4418586ae3cf476d80b90309206e7f68528902b133c2954181830231923ffc3b30a5d1ede7c58464870f310c672828119290e063db8c0282b30564594437f8ffe0dfc1c3837b07022eea3e8c8150fa20d9c1bc8d18902b34545d6836d1a2520161bc836d19a5200659a8b3a8fff0dfc3ff837d06ea2f3a3ffcbbf070634923c6c02b06790dfe3c6837f06ee0de45e9437f979a0dfc69b47f989fa22ba3f4c5431fde2b1443d47e7892212d20acc1d302b11f465d7836117611ede1c1836d18011e7611c8a4f0f6508f611e8b7a8abb2d3c2ae8b3916a11e566b384a4847b32441b68c9483e308f40f8478d9a4e348c1c28bbc8f1337cc77582f28eff1dfc3c48c888e57013c19e44dd89ba3bd2387c70f170a0da45c0470f86e20e0c65546e3970e32b41b68cb28d8f0894116822b198502be05786c689a3134452346c7970a2dfc1b08b80815f02bc1bc836d194d02be0578caa8d2b2e441b08b928abb0de41b38c4e89c313842ae44a59522129462e8ba28abb2ea4685836d1a01152e2cc8c0a8a07140c79144a599460d845ce443981723762206c58114a9102e5bb8b6b16e50cde35886bf19423ea465d432f8eba1782085c92915e2365a010c02102160cbc19b880108a202446d28ed112950cde2d5832f03f20cbc010810b08a215740b4c2c1012a11ec0b4845f1fe90cbe010810b12ad07162218da482170cbc0e2810b0a96008419b85c1031e163c2d786df0dba350423d846d17863d4c29b890509490cde2c7818f0042152c19786a50a660cdc3e8885f108e10e443043378042152c197818f0b5e1b7c34b8647038a16ac15883530a1a140419b840b117a1fe46048920881714342c4843f081a0c4c1e08b2b0b8e083c2aa8a4f171d0cde4a189491272121c29c86c6865f042c37181c5865e008446089310d2a17040c789510b2616bc36f86470a96071419b840b0d3f219416b892488173b8c07c8d8e865f008479f858f0d3e1a54010818f0e5607ec2d78ef30dbe1b7418980430c8e1afc45d846b08160c5c1a887e70e1e365c133c2671f7e0cba395c58f12191a7e2c7818f0216112c3ce4695831e00842a586950d4a14c446087fd128e071472c4695831e0084085854b0d2a23044a88947038a308455780f91dc618da34ac53114de38c42c9857f1e3629544a1454b9da2042e08580210a96040c34a88bf0362218a34ac4d50b56219a2a5c02112a606dc45f410b8216152c01085ab128a22fc4a78439035e1fea085c54b02072fe419a8b8d0206042c3c98e9c8a9700840c789530a623e1c53744a793e211ac41c40218042129c2288595031e16bc36e864f0a9606c444244a7894e00842ca818f08a2098c34a872b0d3e2fac58385950b5e1b7432782c70ffd1a7e0108451094e1a5439582630b2a063c34f881c8e57098c2ca818f0d062faa34ac02108a2098c2538595031e1cac5f586950f1a03ec463478d907e1d9e0db84508d2b16540c7845104c62fac07c8c690ece3ca422882630b2a063c2d786df0cb62fac2d5816714021a544c44767836e20fa395c451036e26da34fca971349176e5958218894f00842ca818f0b5e1b7c3238a4508a1107e04a83c11dc611fc7fa830714ed0fd65958b7a8667121c29c8fac865f3a6c65d8c51045238020fcce31003d06be5e3801e832316542ed85ae821338bc47b40df894e07e2010c5950042063c2d786e90cda) (q (ReplayFast.packedGroup 6 0x3a0445142ed843a0b0419b421d843a0bb2178c59b059e1734380865b10cd087610e82f11e1d087620884d5102e08743198021091a1e64824421d902e142c8248de1082213546248e19043910562e084151a05104620882ed85da06dc21a41ef9982123432081ef0f2e0ce41ff44119e1e10d420884eb00ce3b043194411894e1e6c3d5821d0fea16740db82ed178e10441a287b90c663bdc0ee84e6894f1eac10e8313036e0bb466084a7090e1fd45e38411068a1e6c2ce81d10f72131c31986bb0dca2fba3fac9e708d620c23cdd0490f361fd43368dfc8feb06dc17687ab043a1ba45f787b90c651e6e40b82f1857a1e6c0d882f08f5710d40db8b5705d91e6e15f84348f2311a47a083fe8e0727ac4c18719120d1bd628581ae8d37025455345d184b23caa0abc157132116fe2c285c30cc624cc2df8e4c8b4f3b8c07c8d970c8a191c6ed86690dea39320abc157123107fe1fc87aa82af07fc12281570b4e3f3450a88fb003d169e2e88a1083ff1e6c4dd82c905c619a432d8e4d0eda050c0f28157110622c40f38a631431055e3cd89bb059224642c288430766169c6cb8c050c8a191c6ed8669142239343b68dfd02ae170c0ff85d11161169e07c85a71e522842325c2c9012a192c33486470cb6365c617876c8c9737f41228f488ba317443cd8c628ba31fd432589f91232264429b85d10c8a204c6cb45d19a82376c3b681430ba21f3a325c79109c2210c48c899101f611ac2018c090c961a6c50487031d291e463c8850d06a51fd62aa899100021e6c4dd82451bfa19a43238d571232365c07c8f290b4d1e6e3cd87910fe70af47874105803e1434082479b916206c448c4791923206dc50a475d8b0a1aba387c76716860e22354c28d01e2067233ec80301f62532222c4270889070e01981c2888b0d8c559867d0d52111220bc41706791b8e371870f16e20da45b9470f86da0dc463f46e398f62dbc1c18c7c8bc31c3c37145738ae63e440db88588ae73e4445744df8b463e0a125c3d7044605dc1258dc689b721dc2f144b38b360a0c7f58d9489471a5c3238c1108d6268a013c8eb004e06c4445414f859e1d4a013c96d004e274c0a781b7139a128c4e78bef0dbe191c27a88231856302407c86b7137d009e0138997036e27342858bb8829f06dc4e68027132e053c00f402792da128c0138265059212cc2e687010e0e196c33683b31fe237f441181e5048a07f4795888a896706dc4e684a3139e14dc29c89d1091a1ecc0f284b317e213ac61689d2894723ac5ab81b71399124e2c0858511dd11c62278d8c876719b4326866302150c9664687911735076e5cd8c8d03b633a2149c2c905262bdc473415982b21f940d887f4852f12d474185548517033c1f6414984820a5c26d84cf0516137a07bc69313c9023e0d3802080a301442c583f90fe63c1c6b8802101ee023c2f040f79e0e01443f9802107f235c42bc875d0f3603da047c3251ed901460788493209e150c7f7887b076601440478b250292142425141498b1635c44ce408f892605fc04740519fde0ecc2498543209e11c4028808f8582023c0a444a38ae6128a463c18f0d49158e79e85508ab7158c463855a9463359c6d883b89403153c58649dd8ab2155427589dc93eb133477a49e9878a1bc24f2c361206d278e308867908620f4c5bc86a68f1b00dc032901f018e31c200bc0170f19270e1b48b9489cb16942dd44b186b233f21fec0671c550cc628484e4844b0b14177419f833e089431d410586620414258433b8aee0cec1fe470393c610f44fc411d823a0a82351c3f308d61c0438186970d46103c7449018823b211c08e854f04860bd23d5c3b520891c162cc8f530e0a302a1ecc3d90f5520562498b251029081610283bc934b03e46034699908a03ec4fd45a793f203ec42144718b4e21ec5928bde871306dc0d9884c85e3225c23587dc853b0d145f283890d3100362d28587001a0a72168c2bf05a20bc208ec47108f503de08e80f691770d0c03042959656043614a806a811f023c0864795816a02dc2a6473797ee410405d40f181e20154270cf490002355a078c49d0b56069c01087370562138407847379c620cda270c343076a0ef47f78b2b0a26138227cc33d0e563ec216ec795077101861da8060834f0b7427c849d034e38c407841a785ba063c27c849d01e224bc0d344e1830a13820c0c737030230ca39bc17902fa311216ec05505ba0254790825919c237947954109836e042216ec2dd066f12745fa42dd836e015423f843b0b1e16b436f86b108f63c1415f82dd08a2016c19b8ca11d4a14dc18981870aaa270c1dc42dd9aaa360c1278f0505ba1cda3b1cd970ec61db221bc2bd086d1bf66da88610df913ee68e84c11949015627d80548f3321f47ad86630a6e26922a3cc3d10c21b6a256c54310f6155400082090b8d015602a8021095a023671683b5086e35ec1de804d011a083c106855514c61e640a68546895b22ec02a858f13ca16bc36f8021095a06dc42944ad8d6214d425648bb8b1e27942d786df0c8e22ec43187dd10a61e0c44b48bb8a6a06e445d49e59c62015401080d913ca1544482c5371209279624e85ab0a25015627d805493bb14dc19b48bb886a29c445f4437876a171c2b6856b08c611a47ad8187086e151a256c3f9076a295c82283130052) (ReplayFast.packedGroup 6 0x9fc5bd878d0bd619bc0778c950e3a324c1858a5315c23b72087c007191e09fc0238b7b0f1a17ac3378c9501e7117c0f14065800e323c13f804716f61e342f5866f18d6325412881e2808f03bc0038c6b0006034c5f6806502aa056c62f8c1301e6011c08781311db901960038c8f192a034c5f680ef000631ac04f8b3f0bea187403280e3199a30e47358c5e80cb035c077827f00d20192077c0071b5101966418c6b191a0bd47084007800e2dec0698bed000631ac051806502a205542db8c5e80cb001c5bd8065192a31ac001809f1d1a18b42fb800716f6034c5f680bd0105027e0ba8173191a038c61c406581a600ec5f6400798d63254053806300ca30e40b9809f192e03bc648830506aa0e3400385f10be618c43498b450282324c12883b717d9050664a83c509e503be2158004813f018c58e8c910ba203540318b8e80cb018c0298c6b000609fc64a80bd0146038c0778121191a09c404f8c13028200cc58e8065192217ac1e385d101aa17746418c9300ea0d7204fc003014603bc090827101c632346358c95024e027c64b8c9300ea0f140b281510a92045a0b2c175192a3a340b2862f190615dc06a8bec83c71c74649400796f609fc55c84d917d9000e64a81e319220f1c1878bed05a2325c0038b7b18d60354641854704fe029c296851b00060594646847f0c850596029835d02c914b664a81e319220f1c1688c97000e2dec2f986931611078e2968c8f000e0c3c5f680d5014e0c141aa838d03c514b6168800716f60c3c5f68c9501aa320c2a3827f062613443c685f30d2617244f48c9d19260c2c6b38e57099a0e9a187cc6b000e2dec018854704fe146c2f685f30bee1a4c13f8c95017a020c176c3e7078a0bb2003c54704fe325405e80d317da31ac0038c8f061e094418acc93078a272c38e430f81a62fb464a8007191e09fc05e8b3f1c9617f2003c0070aca3242003cc95078e31ac0698bed05a2325c2a3827f03c21a34345867b0d0e17dc18a8c13061e001c1a584d58856129e0918c38861f034c5f684d518d50b4629684a717da0c3c1688c908a5b129c5f6830f0a5a32422e8cbed0a5b2dec64a83c70a59135605e808315820bb2268c0d316f6324413f80bd006e01942f98693192a0f1c13f84d481ef03dc2f9430f8a8e029c55684d1061e2fb406984d981aa078a187c547163a09fc64a80bd09b2320c06b8b7b0ba237dc64e830f1c1e0eee71d8c92861f01fc2a38aad061e116c1dd45d18aee1a3226cc547155a029c268824509b20e4c0f144d99caa291c26c855689a30e442688e548aef09fc2f78ab88a8f092429dcbed094f034c06a8b8e8493326464a83c904fe14ec2fc85fd0bde1a4c2538c8301ae092229dcc990a762dec06b8b37190514ee64a83c90a5b09fc05e8e7304fe2ae2279c27f192a135605e83e6894f09fc7dc8c9484ff3254053835f04fe325c1ba8369191e38fc64842ed84a2324a13fcc95014e0bb413f8c9b06ee129a13fc2ed06be27d417680a7193a09fc253ce93191d09fe64a83cb017a0de45bd80d317da31ac66f827e85db08f41768c9085e304ac61c42ed81a62fb4168cc9518d609fc2fe8693078e02f41f5427f862a04c4609425182aa117c62f424995722dea10ec8cb1f4505963448b08829729a42e340a9843a09440a580a902ca079c124865884db14dc61e414b829609b20b2c14b02ca1142128c0a90362233a0b2c21d02ca0ed416782f10a6e3444296846d03ca36546fd8c5882cb08740b280a912c21b347a58546843b087405481b1117d087610e82511d81087610e82d100ce06bc13f42d1843a06bc1684251843a094413784eb05a3059405482d105da37b40d986e9135a2614208c66d09e50bb60b28cb885a309fc0b280a91bda06cc37487ad135909fe05481b3141d09be286801e84a3142c128426d91be05960b28251815207ec5fa4165996e08720a5c1b1015308740a5816504da02a41548095057e0b4410c8251075e3fd20a5c26d02ca052c0548436829709b40a5816504de069c4ac859b1426262c16782ed09d609fc0a18de30cc61c1c37585cc85db170410e826d05da052c0b281a712b231640f285d085db121432e865f0d661b0c403427f843a09b40b282bf125909be10e826d1fc6052c5078953031e052c10e826d1fc6283c77180f90f1e2422136c21d02ca214c0db8cb7114505960a5816504de052c0b282ed043a025413685c10822163c6f686df0d7e09fc4d883b51e5a3fbc1898099135d10460a5816505da104421ac1b7119d10460a58165043a09b41608ded05921b7c374865b0cda24b420882e285db08747f1826d141e26141768908882309140a18c4b1e550bb610e8fe31f86310461f426d84da09be4d9821d0582243c325898a84db08740c7824d812a3f4a0b2c14b11520874437887f0592163c0b2846d05da218c1fe80670a6e0f5c6f68bc91a221b743748177114e19b439f873b112e14ec29c82e3114a093433288a306a23bcc137826d008634c2176c27b00423b1c2bb879882cb052c454858f10de21fc16485cf0e02196c0b2886310fa00820b2c0671741052e2c385c7043a0b04429814b0a1606dc451414b843a0b040a583371145052e176821d05823a8c6a784b716ae2f1c5f883390532400c2bb8bf70546052c3c883b702c90bb610e82c105da))) (q (ReplayFast.packedGroup 6 0x12a419040e3800a304c0a98c6a818b00140238bed076e323c0018c13001e317c06e8c9501c6025c0a880c518d5038e0028c13192e10240208375008a2dec80f85ed0ce6182c19081b701fd03160028c13192e003c62f80dd02e228ec64a400f801e117c64c409f8cea020e34681e0801f325464b808318d605dc06781950c6a1a4c00786ec8107011c5f68c95192e0f240028c1302a20edc647837501060f9c3468615193e3a1c61c4083992a033c6354047800a304c01ec00718d500e60028c13000f056c003400f86d2175c6484007992a03140028c130072011c64b8007191e0dd42048b3f14d617e400780fc800f32540628005182600e4041809f0bae000c01e8005182600e4003409f808e325c64a8005182600e46488369013d011e0718c95018a00146098039008e32441c98d670107324c1e28cdf0105011e64a8005182600e41e380e5191e0d8402340e581c6000c1cc905a81c70014609803916f6001c64a8b7b165a323c062823d070a175c1828c9b0786337c77840e1819a064a065c42708620bc464b40bf800a304c0c58187187231ac62f815314b102e680f8e1513d100566478c9516f6407c0a085f3074e1a4c4f48c930a12383a002c005002a11fa01bc0370a3501960f08c6a80970e3c1c68b0c802b02fc00a80b91535005600280bf002a111c20d8760802b001405f80150772114c6b34015802a012c05f83050716045c6d88065186102fe0988b7b1922325411e83c701960fa205cc4530009005600a8bed02c62ab42e3403d851e2dea018c3b7077500560028151002a323c01e8b7b18d63254018847f08f62c7411e403d98d632540028015191e00f40988c9702a211f404d8c9106d20f1c253817314b210ac05c862a81370e3c7274015802a00f60608c6a802b005464b813102a22dec5968c94802b005461c803d02aa317c1be8ab90be218c454a8c6a807b005461c8151013632441b1803d000e055204dcc6b00f2005461c80e5007a054455680830bf618c40ca817702ea326464683df0306038c14d81071f560c3422e832e802b00f40a88d0502a218c452c8c6a800f2ae405f82a4800b001c6478005192e325400a835f18d6026c1c78123192230e421583c702e602e434481e0817319e4308834b001e045204dcc9518d6033c04d8c99000e323c00a835f16f602e45f68ab9006217cc34982ec8173033c1db8c93078a0fa2018c0cf0061026e6358c95000a001c6478015013630e41af813f071e32444f182b28137325400a835f02462dec376805f819e1a342f78e0c800f001464b8c95002a0d7c02f8c99079231ac0038c3902462dec80f85f30d261bc2003c177079210a423780cf000d017e6358313000a005402f8c390316048c1d083df08e9017e64a80cf002a0d7c02f8c5f08be0c5202fcc95019e00541af805f0d1a0fba02fc09b192a001464b80cf172e017c5bd80150cf6185459e8dcd19220f7c1ca864319360c4c64682c7096e12a44c2409b992a0054067835f01d9017e64a80cf002a0d7c70f901e800b325400a835f087604c40938c6b16f630e40028c9107160e446478c9b203e17ac337809b193203cc02f8c5e8137407c2f9869307921bc202fd01f0bda19cc2f586111c5a05cc02980cf00062aac03883651b9a168402f86050d0a32641e58c9d0e2a323413e831f05fe0c046e7405fa03e17cc349809b051500160988015000a013e1cb8b0c800b049c61c8c6b192a04c45bd8005086232641e3833f019e00545558c8f074600dc80f82fb190e13ac2f585ed0bde18440278c5f08be0ee2027c005085e10cc0b98053019e01c40708dcd0bb209ac24486d11d22194428e8282806300c4733401598d6013c0988b7b002a323c64a810f191e325480f85f30d26031c81b8c911ace0eea027cc9700be3bdc00a8c8f0006013c64a8c5b16f6407c2f5866f0e3a324c1ed8b5508e9013e64c85ab192e00546478003088a3634648835906b616ec00d80b70b4a01ac58740158006013c05c8c91002a325c0748c99084e039a074c01500be325c77b80b9192232541b4802709aa139441c401580be31ac0938c3902622dec06380b91922325411e83c7000a10c464c80150e560c1c64989cb1581005622c850b1d0200541f185031c11039e013837101dd02e6027805f155a35d405c81171b62122c7f485a31dee386a032c0eb01d20c145568064817338b4080805f009e35d41828003005e039c0358fe3028e0a6464b8003155a097c05c8e7f09be10140d88f92828f2dec0ee8c8281cf017c0278d751fc605440738c5f163a04c4093818116f630e463580c7028e17ec063805300e2000c5568299158607740f48bed190632741db825f186a086c04e40e780be013c6ba807901ce1e4c24d815f1535050680f85f30d2627a40a0415582462dea02fc05f02aa059464881c91ace3ac20e4ce4f1db9059602f8c97192a0da40aa8027084e10ac64c8c39031607220aac65700bf113464a841b191e043c201813116f600dc80f85ed0ce6017c18e8c9105fa05066b38c92821f0de40988b7a81df01ac5bd409f878e011e062804680cb13241ac40038a76000c12440479f76020a003c6ab0d1e0fb2001c00304fe02f4635809f000e323c0238b7b0f1a17c4318819500ca2fb4635810f18be054c609800301d2001c647804709a2) (q (ReplayFast.packedGroup 6 0x26e44981b111e9020e2c482c30b8d00ce019848d049e16242e38fd3041e035412f84b50672025a019cfd30b12171c2468e9d17ba26042ac850b04de12d41db872708f611fc297855503e200a477380bd1b923bec59583130a6e3954275846d0876145416182df0066009c5c7812d05ce05ec48e8a03032e18b431a86870d26020c1a48347075a0fb452f40339caa11b421d803301061c8c3818345123900ce01980838e46055a019c7230066247203ec2d505120c9203bc3350656144a032c3bd19a21c9a02fc46b1275014e1918948809f11440c78ef280973abc6fe4045925e1fa2020c5a51b2100ce4198345105900c62628baa802723dc0db89ed00261ee481380130a16251470c8bf1096e27bc80485711fce27046d8880513cd004e009803313d9004e4f98013128a1bec44b85950f3e01042d786dd1a8207bc4f98041002625142ca85af0dca1aec05486a513e20084018833313dd0106275818f1cda0cb478c403393e603c4009c97711ee004c4cf803313e227cc03380a90d4a30b401cc519006d00ce4f98013133e25dc0198537006f0b241fe403393e6004c4cf897700ce40944f687b30d4223da009c97713e6019c0098dec80631bec44b8b47002b14045dc40138dbe23dc32d86fb112e099455b81e5184e0ad2007c38d1b6100260d98850800f055c146896519d1000e0018c6a800b0f8c121400380722fb4009800300a60fd2001c003192a033c0038c93079e05dc03a863f00722fb400a8c8f0026000c64a80cf000e324c1e78177006230e40198005126a327411182291906320405981510681001664a8c91000a08f41b48008800b001c64983030bde19ec64a80cf000a304c16c800f01162dea019cc95019e001c649868d1ac100c60028c1301b600546478003192a033c0038c93079e05dc1f5868d0d1e18543188113193e1a9c0cb827b192e324416f82cb1d261ffc6464015802600e45f68c95000e324c05c83f48027000c64a80cf000e324c1e7800518260d7c0098c91002a323c02082fd01720f9c5bd868d072619d43de8c96802b004c0258c9080270d7c01c8bed00063254067800719260c0c00a8c8f009e325c21382d90cf6004a00ac00719260c0c0018c95019e0f3c05c83e716f61a34007867b05b1004e3468030801f032c00140098256325a001c0071926000c1e28c948007003c64c80150012327402f8c8d02ea32640038c9300ea00146098003008a2dec01980c70a3600dc2f882270c6202fc00940458012327402f8c8d001e3264002800300fa019402282270026062c09d4065801e325c64c800518260164648809b191e102404f40459932002464e83e300be32340ba8007192601d40028c130006181c2ef803917da01dc022806502a2054c04b8c5f03f6061c05d82371c86320a032c175000e324c03a86850c563a3464a4009801200e45f6403780a600da004c00f1932002400ac0151929002602f8c8d045e05d40038c9300ea0014609800916f6014c01980c7006f36f428d40098012323c02f8c8d045e326404d8c9100b232540038c9300ea033c30486930061002602f8c8d045e05d40078c97000e324c03a80051826102401b8b7b00ca00245938bed0106027e0038c9305fa00146098041063a19c433783aa80cb001c6498075001e325c02f8c8d02ea08bc01b8b7b000a304c032808317da0304810860081070d7c5954065801e325c02f8c8d00ca01f60678c9480cb001c649807502ea08bc17e80051826102402086030cea0c7201bc05306fa031c6de803680bf003c64b80051826325402f81c316f5017e01c8bed001e325c64a80cf19320014609801500be32440328c8f013e2872032c00f192e32540018c9900722fb403b8715193a0054067805f1922001c649830300fa326c1cd806480fb01f425d40658072019203ec67b0105017e00180770e2a32740c6800719260f7c03e80bb0ed2086c11a8c8119061724348813d0d5a323c2a08305071e396a00acc9706be0dd41b48c8f1c9e3242007cc99001e005402f803900ca08f203ec00700062c2c0c687691e4d01965958bec80bf32640038c93001e32441e6830300be1a2c64a80cf1c75017e34380070756324a00ac015009f0e640274015801e0052023c0f7203d00566478007192632540678c9113ca1a2c343871c801f2c741dc8007800a304c635800f000e2fb2007cc9518d6019464c83c9002a3244067800f008e359c1f3839300be2dea032c015192231ac00780051826359c22f835f0726317c0a28b7a802b31ac64a8015191e031462f807102e203740718065075e01f4001821b01760634646822f044e088464e8c830a4e082c48681f281c731ac0628c5f02e201c403283af192a0054647807d00061ebc06e821b01760634646822f044e32742938d4e81bb0d841e380591b45031622f8065992a00546478361078e31ac0678c9907ce1a3402f867b16f6032c25f4047802a323c1af83611ace324201ec361078e1a9c218861b0cfe398200ac00518260edc01e8bec801f0014609804717da325c1db8c95191e003c5bd901f0bda19cc50e80151921003e0238bed076e323c64a8c97000a304c0078c91143a19d43468064801f011c5f680c5012a00146098c97076e323c2048041192a0dd4212800f18be03740718e131042183c1ca86771936) (ReplayFast.packedGroup 6 0x16e42b88bf081733a8c0104099802a01f42858501056202643f381cd0006026c660802081331434280850b062612bc58980030132026e4ac81bf02ad026674e80131fc60104712871901f6233413c8ff2802b2ee400a8ce100fa1404285815712b2167c0df8263058a0a0c328864701323f8c41d4099857a1e0c6d58012802b00545dc84eb013602642c8807d19c20b1437a87fb1c4a3c0c7cb40af8886004a04dcbb900fa026428684eb0b220af46d58013012603ec5c5893c81332ee404c88370a1a1bda04cc50d13ae13ac03e89550322024e054896b002501f60288065921e014c027806500fa069c00a890880fb01444878053009e019c15482ef058a257a032c051121e014c027825900ca1564286809b121101964768053009e0af46d580651e1e2422032c051121e242c2c880ae80a3013c6a68052809f019448580d90126243c010818f009e1144032890b0eae014403e8891121224dc2c585b30dbe1ac456a83f919422a94189887280fb23b40548013081a01f2028c8ed00a63f8c49b890900a202a41ee8012812701944858d8d089e0194485804f11da1144054801316ae242427e840c809f0194485804f0b463642027c05300ca242c47f859908a2024c4848531090a243c0c780211bda013c36f83130d7e0efc3f68c1104c2004a049c0651846242a032c06509ea243c27584f709e223b4520890880cb237c02981fb0ea2165c032890f1bda1b7c36e86e90cb63504327866d012622fc0108c3d0db6145429e8041197a37f469e877302ee03340cf409380ca243c6f686e90cda237c09c83fd1eaa0b8a032c0990a162424049806511da165c6cd80af80260c6405488ff0d920a7204ccec1012722fc032809300ca23b4285890911fe245c35e85e7029e0102049c8ed11fe0d1445f84b9107e024a032c5110972237c2de88bf201206fc16682d51949014e029890f00ca142c81a406580ca3a8c5fa40978a0e0e92032c065121640cc03ecb571211019625c8053121e1144429806511da13dc81a850b0082079c03e83290ac623fc1a28cc5148607da03ec451090e214c29980a90026160c29c851e80cb2f1c5fa4053815e242c2c8885300fa014c48484ed0a6a026453783130152027c04b405380fa014c660806480fb16ac03e80b9121202f61378dd5003d02e6057809b8136069a03ec8530b5602e4057875700fa019c35280a9020a2fd205cc5350a662424541845080fb237c2d5802100fa14d4541890880fb22fc0a885ab121616443a88755017201f4078890880fb01f400f40b9859a15fc05485e91ebe36bc12586fe815f2fd40298f68812f063c42984510a66025c054890908a21214429804103ce14cc1fc80af0d82148c1d481a1084623fc1898593009d02be0c784510dc21acc65083131a963b72032c18f10a6114402081e700ca163c05480af12121ddc2d781a11f6a1b7a057c85300ca02a41fc818f08a214cc02986b71ffa068421d83a90b661b7c35f8e791ed2242a032c06508a1014e189832d066a23b4054801300a623fa04dc90b00ce1d5c6f686df0dba350404d85350a62214c21b845081371afc2d5809b062615fc05786af01520fe452b841508a102be34d8336813f0fe476a8f2d14ae057c6f4409b921e1d5c2c8809b0a6a013c21b885281370264487409794de164c47f4089811215d407c8143042d01060418041086a261404b85050025025e0208097131610d44c28f690626100c05480bc812f010470c80968083027c4c38041119e026c04181b71482261204fc041119e020c28885090136261a020c083013e01044c5409f919e027c4c281b9016602e4437409f813e02bc05480131ed20c4c05eccdd12fd027e03380af0152233c05e886f0372261404f86a4817b019c4c385910b5e02e636f88cf015e02a40098083178e261405c84a3101102e634b86471dc61ebc07c8313082502ce0338dec813f020c29984071311020e4678083013e3f8c04b4083919e02bc009896f010610f44bf4083901202cc4c58083012e25bc70c84f7130d020e40480b31316025c70c80af0026202407d80b31316025c28580971f3e02bc054801301061b641568fe4816702bc0548013012e38cc191893b119d02be08180968137026c4c58923037e12e41588021000606dc48d89848137026c04fc1b110dd026e4c58923037e165427a8f03050a3e5a04bc4351309024e8048a928107261c4b78cf512fe36c4309407d891a1cf2032c533118d00ce23d803300ca142c7408e0707c638642a6406583f216242e3803308f62d5c03e806508b6020c668809707ca1cdc5e38f790d6e11fc19c82a109d6374c72a843b08da1624161811d04aa211c15482e7025a052429b872301361a543e880af0aba075c14088010cfa231203ec03316ae020c6688bc708fe11ec72a843b08da38b42c48d73041e024c1068b2b06a61554275853707c615343ca8715048201f41898335076e12bc3c8845d0b6e15f42c6872302ae199c38180b30526027c2e988f50d4623f2059c9930e0a25d204fc2930e320d5c38289fa80fb12d42bc857119aa0ac403e408396ae11ec7168033077a0f6c1f280830e962bfc2aa4083978e0f0423f847b00662d5c1de83db1c12248427583e508be11b4716809f0aaa403429b89270e2a020c17a81331786056204fc6d50585)))) (q (q (ReplayFast.packedGroup 6 0x27fa0a9c8db002600cc0db89a081c311546c6407382ea0884070863100e5052682d84b4828f1f8c02f889c828b02cc76686de818b21ac201849d018a22ec43a414190d622d4025413f8b1220ba022c04505f1032e0228dc6817701141ae4011808a004204ec0451b950226022863e80f701142ea4075808a2db2039c045013901be43d8ea3034501b6019851280bb3bec0d281cc808b017402286df17de1d7c036892f02810116022806f0cb601b40db814700e30cd4660406f8cb6051403a806d076a01147fa806e808b196c022807100e63b4c3a2407580ea052403d40758cb604fc03a81b10e9901d6038865b008a01cc769806d091a032c037874480db01d402e818f00da022474d407580ea1f1401987ba80eb01740c7807501131b0437080ba80eb017402282df004201d43af8b5700f61b7c059407b808a01c4039865b1da61dd203ac07500e61492022c08900ba01ec6f684eb031e011427a875e828301742c780b300ba16bc5f784eb031e1fa43af408980f602cc02e407b81121b7c03d865b0282288c0a381498cb606cc09f41418cb6051c0a081458ee20aec3a6414180ba069c32d86bf1d36050403381451aa615b42b589c500b9051602e81a70cb601c4039806f0e8a1c34235825705720aa4112872c80df196c313807100de0aec0a241478eb60aec3ba407b80f600cc36f865b057601f20a2c15d0e21050622882bb0ef104fe39982bb0e5902ee04885b281131d243c28033036e1e2a02ec05d01121cb402e80890e7e022402e8033036e1d02044c1b10112127405d405d811a0174036c7bb00661d9c3e2405d80ba01b409f807100e61d147698748827f01b415d813f036e1dd209fc06d057601ee019804080db01b403a80730cbe198436186291d3614943af807b01771d6c055c03300f901ee03d85a300e201bc0ae80ab0f42141c5f487b48157386403d406d80f601b403a80730e4a02ac32f86c31d3614943908e190ebd02ae036805d00e201cc3888ed30e2501ee3df80330f8e01ec05587a70b16017403685c7011a0b0a055c06d0e5205043b2406d80da02ec3a180ab0066055205dc06d0ef6051c32f86c31fc61f1c74d824d0f9902ae3df806d80ba01b40558ed91d022fd2055c5371db202ac03880730f0a01045ad8597012e1d7a055c53700e201d4039878500821cfc3dd8ed30a663a9c290406d9db20174036872d006602260d9875a80db31343e5846d036201c403987350e721ccc39785a11c45017602e82f700d901ee3e68e9b0d8a198c0a4406d8eca01b40ac874280db288c3d3806d0cc20522036c06d0e5201c4037862902ba1d92036c15b027e1f346b9856b0eca054c16282bf00da096460b877b028a022407c80ab00f602ea09fc76502be1f1c74d86c50cc604fa0afc03300b9056e3a1876502b301740dc80330f8d05560d987c682a71d9467081b10e8505263bd814785761d920a2cecb057501763df81451a9a161c6a983b50e4e028c12e805c828b01d4039805100821eec15d865f0d86149474d875f16ae1ed20a0c07100de05743128ddb027f0aec3bd413d837201f2080c10100f904ee1da87a2827317840e881d30efe270c48e411d9992338c1708c728063074c018411394b6171a084c2af0211002608980091201044e0db8112822b0ba46d8837e8213043c6af850b036e0bdc08a8d990212254a08bc43d1d2904566af850b021e06dc17b8d211419043e17b8050821334846cc81bf000608fc58a82f4820f230407d87fc8123024408381091f8616ac77b843b065a308c5ee850d073e123c18841098212041e083843b0cad041e08a80f9020e10ec0c78943126e1b5c298810e822b041c21d818f0c1a109435b8943062630a4082411383622282083c091015210ec0c787c31dba03e41898107128601f42af810f995e0412083c657015104167b1804a8203365c02040ff87f23b541db846881fb074c5d140f784c60b347a781d1096503ce5c785b50a89008e014802307f6005a077c2630df23c4a076c50b1d4503ae2c289330b86091433186b9042103a629888c681cf123420e40e58b2a3e82070c17501c1038e527821c81bb0c2420b40ab815608ea065cbf1150103162c9904281633c9420c409b8066012a04cc9a71329016e02580331279012e4b888ef0132012c49f805b018a266a02dc09b059206c42d3888e8097012c4cd827b013602644ea82af00b5012e04c80cb01361c04383865b0cda34f46fe80b10095026e04c80dd013624fa06ecc4d13a9026e04d899b104e0ecc383809901971b6c23687cb13a9026e04c809b018a09645538ab7165608e41578b8e818b2f5c15585070362223c05cc259154e2adc595891e8133277c0b38067185602643d88ed113a9026604c899b0d36026e530888e8133277c2c7816700ce16bc374866d0dbe196c1648c2d1bfa136c025c1e5048a3cac44740158a1e2d5c00a809901360ac405c8cd912aa02644ff85a1002a26bc020807d0b0a004c1f98ccf0cd21c04136804a8173026400a807d01360ac405c80c50b3a167c4a740c58082031441f88cb039a032c16a80e301ba13dc27d40e38b0a158466786510ea5037627b8620819701040628cbf09ee0b5468e40c58b0a24f401389d70b3e1d4c3288ccf07e6336400940b9802a007204dc8cb039a000c05c809b017f) (q (ReplayFast.packedGroup 6 0x10c28981a3147a035c82e806b15d6006c1ac8af306c60dac5814043810a13ac01a8051011e009c2c4856b0ad2161c2c58001013613a419f8d6700fe28fc51b8a27146a0f442b98057045a066c7ea8a39145a163c096813309ce28845128a1f05fa010c06d80cf02e6027203fc08f00fd026e04780850002134c03f8589006a023c01385870b1628fc51b8a3307aa15cc02c8369147228b422c812d144211ec512846d019e05cc0748c14810b00d404785890ad6161c7a18d670a521a0451e818f013500d6047803500df359c0378a9a806b0144047802701422bb41c28af30002153c57a80d5079600d404240a1811e009c2c485870b160db41b8837306ce2bf45738001014203541de8573060e1cac5328a9f150e1d3a028c08f00a201fe06b829480a307ec03f80d500a2023c2c485870a9e144c27580270ad615a450d8a37147e15cc1e58a2d021213a4519823300b20da470282eb144a28bc0678a8701d308bc04440d580a2023c01380a1149a0db454d8a4a8143023c2c485870a9e144c0a08ad701d2035404780270b1215ac2b485c50b162bb4274836704662b9c70280a105d6108427c802d0f11050606a808f004e16242b585690b8a162c1b681091a8e13a4050804d04660cf4702802d15a60bac21087888213023c074cd6700df1ea41dc4051811e009c0378afd14a22cac81e8a3d0f520142037c08f0b12161c084806f031e15ca03fc14103f603a403f808f0b12161c2a785130ad615a454d84e9102a1c2a0a0c1fb01d2042404780270b8a162c02d8afd040e2b7459180a908fe2a8c21d8133150e1d3c0a54109811e16242b585690b0e13ac0d183a51f121c2c52e40f3804e16242c58afd147a0d8457580170532012410240e9811e01fc7b38a9b01d2009c82e80f306da080455f40f3840228a2074c201157903163238100811f38c4000808e808b29fc5508af9156a2b8c5778a670502033c11583c70089026e0008572812f16242c386a9159d023e2c48bf4810721c4036c1b111a1016e2c485870ae501461bc8aea804f016c17b80268097112423f402780b6012c156802713ae3ecc02d404b80b6023c4798999011e016c025893d00a2161403684710151012e047805b0106012c298809713b1023e01389d680db05642e1402780b6005402584b9011e009c0db88d900b6042415e8259156e176c77d80f2804f009c02d8015009606dc02d82df00da22e4626804e80db016c00a8493009601b4464408f81060e240254083802a016a036c483059e09a42cb81bf09e2053c25986510caa29b435d842d098d016e0b3806d00b6020c04d80e90afe127404780b30dbe06e43578531018a20ac2518ed1138d03a622880e90135020e0b3806d00b6063c2e080830096023c05986df0d621afc0a084510b1e3b444748c110fd623c43874141810605ba04cc26506a1020e019805b8462012c02d80a917f240fc19d815f1ff9016e0b3806d010608c42bf805b01661b7c35789d90a66223202dc16700da012c0c7801f00b6165453785af0dbe191c04c85330362114204cc84d10ba3c4c34188888107059c118804b00da001c05986df0c8e050401287f31fc6125403e816701661b7c323808316ae05c4604809882e3204401788288283009422889731b2e03e425b86b71dc60c4c4e38bff0e3220aa036c1710096059c078817102ea06040c18187028201b43eb414182e2059c0ba8181030602cc0c386e900da21340a0887880db12b40c6806d0aa106360b380b30dba350429b8db7156106267688152830f059c05986e9104a01f44cc83b3008105061d98140830705c402582a91b3a0e220c0c16702e205d40c084e1111906060ba80c482f70b243b140c580963b4405986dd1a8211ec20f802708da22242c985cf018a0b14164842110f105d602581fb027a3b4445d417182e200cc44680251d4505c601981b100f9059e0b38afa82df06dc02541678066276a0b2c2c10c95057603e80931069053658287f681db03c407641498886017a07ac18f0efa18dc2bd893909ad03b6054849881c7203429987d2817f09940d88091028e1f6c3ec86b50fc1005600a850b055e02fa00ac0e3002a3b242858e1901da3822071c50b0ab1005601987b90029001e01288cb000e038c6f98556800f1fcc1588021004a162416a828d000e308c24580250fe60ac407a814903b503d61588ce90006096c0ec8cc6800f0b5400385a904ea000c0ab82d5051a001c6748a8d097a33aa060c02516ae0624704402f8a7200da012c50101ea00bc3f38fd301823a0c286802f0a02142c07a81030066057c7e980c10fe6124401480251fc60ef424d83af12ce1d2a060c21303da15546e883bc805f03d41e0850b01ea040c28680331dee057c2808bb501521fcc27581fb095e0c9c19c8db11fa6080c0ae829702ca094c1048e2d077a00bc1d783ff117a1d2c0b7814d08ca062c7fd8f8f0562322c07c80c1004e276c5a0801281830e0437185e1007603040e986c7178a2f541ea86f282cb03d47e9815d0aa903d608180f50fce1434595850b0a0200cc0b3815f1dee05920b3c5891cc905963bf90030aa903d60b28fe30a0200cc1db8f0f041e15543ca87b701e905962c489810b8d057e081845882bb153c542415b8066014a0acc2cd04c619b42f38deb05c50556481834d0066) (ReplayFast.packedGroup 6 0xfc41fc856713ee302432486450a2e376c2ad8a1680ff01a410b89a513ed016e507804300b626e2039c6cb131d016e48a898f05be06a40d888af02d2210402d8707140e01be2cc8db70b9d01a607d821680b70ecc48a4059831e2f0a02bc8dd00ae00cc4d44057836e26aa000c0011cc901560008aa480a302cc06286de803f00042e34007804e002c019805100aa063c2d58007003e014c04981b10fb901560058cc100160154280848d10be1e742d580510066009c1da8f5b077a24a42a78b2b02710156751800a80a3002c038800b00a216ac00f80550d6e3de442d40558042002c02a85011e762a2a02ac4950015014600585ab000e009407340479bfa07f47f8400b81e200160058005008e26b2002c00b000a011c02781051d7a056437440479da20142002c005004e21944608925008e0b5a002c00b004e015400287fd118224944d380471d79015680280518016009c02880050ffa23040e2894680a3008402881530886067460a88611a8901460a880510eb2230447c82cd08863ba45e08c151a8a1ba40bb83d70cda3f1c066822301950146270815100a210ec22180af128e22644bc8bcb0cb634f40fe8d3508f101460ce8ebd0dbe1b7437486470c9e19b46c782770d3e0b9417180cd0b2a03947cb828702e6087c6588c1507ae032a005c0510b1e01540d3800b008a015c2d886dd056e06c44384057834e3e3202ac05107f2010c21d87c302760242028c1a701be069c021800b0b5601442ca805500ae1934374849f0b59015e6c78b4d02990156236800b00a216540d38045008612842d680550dbe03d43238b331a22255c0a64055834e16542d686df0c8e363c0a68f110a6e211c0764051834e010c00587fd128e0144695404788822542022c0011ae5002e01381a7118213fc6f686df0cb6011442a88d10da6002c2284045834e230412c855512ae2342005ceff00162442021c0011aa500f62528026801737b436f865b1e22002c62c4035804a1252005c5371711001613d8055000a26b413d800500aa20644d588e10f920622002c2cd001609140028eb51c55002e16685950bc6001627585510a6e13ac16685951bc23d32000c07f00860014000800b073a1562005c00b00b240ba005c057006a011c0b580f90086002c00280010b1217142c38b03072a0e6c57c8aef15d215cc10c80d302522a8453f817301b600f45808715008a133c0e34059808638c430c405789d6015a023c00b069e001409a80468087001400085c50bb6016c01ac0350a6e11b45e18043006a002c00280010b8a161c716806700d21c548154043806a11b429b8027037a110481740358016001401a8043026a0162023c12f14cd010e02380050b8a03e40b68b2b0016001409a835f008e054401a8001008601bc5668aa116022be40688177079239c40ca40478016001409a800b008e00d42c585370002010c02c806f159a2a845808af901a20f24009807d01f61c6c0398d4480df162c204801280b301bc2c585890b0e299c03e81b71f89010e2c580590086004a037c12f00090166002800115d20e6c2ac4047806a162c00580050b12009c0578059008e2ba40248017067a00b40584059826a0012023c58b015e162457c837700260c640ae40358016001409a84788017000401a80470ab200141cd8ad1073a2b641ca8ad315ae000456385c50b162a6461b80130812044c0918a75001610ac12389a8808f011c56e805913ea2b4a02ccad7004e01641b08ad080b300142c4858b00920cf41838b2b0779011e01a8587004e162c0238ad306de0162023c0350b0e009c2c5804715a20dec02cc45915b1011e00285890b16406a01ac0050002156423f839d006a2b4c2668e5508f500d60008559000a11fc1ce8027158e2b5c06885890b1601641e3836115a2012419e847b15320c1c1f583bd0d122c2c05d8ace80130dd401340058ada001400480010aaa0f8c0238e3111c900160008555008e00d42b5856900de0cc40048085076a0012042c0850012000403785690ade17142c387b705e6062c15382b1012d0216718804680ff00042aa406f808e002423680010b8a15642aa84eb0a1214dc77d82110b12161c5e1857280af00042ac40358002155408c8034808f011c02b85890b0e068c2898a3c80af011c0008a2b006a077c51e84cf0aa9011e0378047000207745644047804e0db400081dd1595002600480570002156403f80850192022c53e8a7f07220e5c53d804714f1022e04280010ab201fc1af808b072e04b45688adb15ae2a64265901e8117000404280c900fe0d7c02b8af915b22c041e4812514ce0fb470a808a810b002402b8a2103aa28e203fc057000215542ac85870b1627d403f8215147101fe01385870b16085431c400980ae00042aa85370ab216242e28587001200d42678efb023208442b981bd08622b240ee8a32801300042aa85590012133c01a40098002171401a8efb042216240044057887611dc30b4051820e251a021c43f205d00d601a81dd0e8d00d60008a2b03a62aa2000c0350086014404780270b12161c0d180010a86063c3fc40358086153c047804300fe137401a805680ff00d4047856b0ad201fc0428f7f147a006c6ae40858a9e010a03fc043006a023c2c485871dea144c02bcaf3147a2cac0794043806a023c01385890b0e))) (q (q (ReplayFast.packedGroup 6 0x1de1bc802680e30df4013406f86de009a032c363004d01861c1802680bf0b740134021808a01b403382c90156319c02a80210d5e1c0403e806f010900860fd8021005d015602f808d001614c402a405f807e14d402ac0ab00b5008601f8169004100be02a8ed1005d0156017809f0366017c03b846b00a9017e0db801f011e11ac030402f805e02a419a8cc100160fe43d280f90b82224404981a101360ea473c86c11b0e365c03240598ffa06fc41e405798e616d463e404f822a009a01bc07d042e0102017c07300b50086010804102ca01f2010c69b00fd002e0058ed10041002e01780370016024201bc02102d2013c228803700be0b24038802f0b82016404b83b30d3a1c1c02b8599022e173c7eb8026805f00dc02c8583005e02542e1805f00e211441d9804e805f00bc0b48020813f00cc02d4005800a407202dc00500b502760028d0c813700140ab4099800a15ca04bc0050d3102560028912812700144c54091800a1b3a047c0050ccd022e00287c0810f00144c14085800a241a041c00512d101fe00289b280f3001441d4077800a1f92038c005108901b600288e680cf001446b4061800a23f202fc0051379016600289fa80af00145054055800a227a029c005115101460028886809f00144c94043800a207a01fc00510b100e60028832806f0114017c0050e2e22ca010c0051425002e00280331425001e2778026800b001c270802f000a002c01f802103622442010c021005e001401f8eff00d9008600280211e7d00be0028021001600fc4a588aa800b16ac0038a830009008600380050b562a0c0218007800a0234005803f004200bc488800711823bfc4684007805e001c7188bf4800f00fc0178021120202cc37286bb001624442c88007000a16ac013851308820d1401b84810af215c450286fd098e34bc16281bb19a900de1da8d7b13920a6440d402f8042056a003c021001600fc03384f5000e2442010c1b1005e0084005803f11561f7c44c84f500be10fc450402f800a0084005803f0b56235401381a30a2606c44558343030a228422083451a5e112c4514021836200cc002848d17ba01c42d58405002636943ee400b81b2001601780210016001435b80f900a10086010802f800e0012010c02f036200bc00280210fe602cc36f8647001602a40c785ab006e2f1c0138405028e00e45ab804f181202fa027c02701661b9435d889b0a96225201cc57f00aa1aba01bc5ab017900be005807c8043002c0278005001600e4029802f004a125400580410016001401c805300422f1c01380af005e009425b8313035607ec2e0818f006e054c66e8056806f02cc36f86471b2e130c5908037185a07d43118496805f0084059818f178e009c08180af00aa06c40a38b5700b21f5401787e080b31b7c3238c09134e054a02ac18f01c60524436853312f5014e00285ab035d00e60108145000a002c01080b30dbe191c05486b701f20402005c033000b018403f82d3000a01fc0308083001601e401c85c10f9e11b41fc846907620ea402c853700aa06c4029801f108e0b0a02acf0707f200fc45688a31b8222ac02a83f6807301e4002807f0106002c0c7803f0d4a1df403b8039185606c444080f9055203fc5f1407980c22b5400283f90106002c030807f0b56021403c83f700aa144c150408580fe2fd2041c8d5000b01fc030818f01220014041857b09ae017c3be408381661b7c048803f031e020c042805f03621f7a042c03f03622262002c09100fe018400280a9031e03d435240838fde304447c407f80fe007c0c78083120a1552041ce2d041e0ef423d83db08e61d2a03fc03f00c220d40c78ded0dd219b436f865b0c8e010403e810b008a26b2030c08300fe05a4021c01f057e0184021803f0edd020e03f8005807e001203fcbf5031e01046f686e90cda00fc04a8f49154e09140434077931a14cc438403981661b7c32d803f0362099445680391fe1018601f8082800f2f1c00340059c62001201fc1b7007d010e05986e90cda37f47aa8036807f01dc0278061008612742d584ad003e00fc10789e0807f16ac24e804300c203c4256846701660f0403f803f1282154203fc5371b6e3b7c36e4077808a010a030c01f01e2019c05986df0d621144650831300860f0410789dc8087021403f849d00ee04f40dc845100860d0c23f8ed1076a0184373880e80ef02143b381b700fe069c021808b109e019c2d583b5013e07fc4e4854907f23fbc03b802904e615c421d8de903821bf4743876a811701fc24e81a700860b4c05986df182212ac2f28850810b01fc0d380b30dbe121429886bf093a010c5fa89dd053e153c423407f893a021403f81b70ef901fe0d9808b010a03c405986dd00ce0b6c35f86b10afe1abc03f88750e622124436858f19420d4418983170636099a03fc08b05b606cc2bf80850d5e02a4078806701661b7403f857f151221a4425888502a61abc2c7809881173b4419b4085810a06dc027407f80ce0b2403f4085868638c424e8ed100c101fe6db8ba080e706dc03e405b80b6210448a808513ee03ec235807300fe02167688a0e80ff283c03f89b9003e0af43678ad51c62018203fc2df131e06a45038a0f0b32016c420891507661c1c2e7846d010a11940a1807e810b016c420891507661c1c2e6826518ce) (ReplayFast.packedGroup 6 0x3cfc0bf81cd00f2066400c401f801200040db8f3f097214dc0bf81cd00f2008c00c401b86b6281404d4019975e13045be40178ece257200ac1b7004500060008ec3000a11fc03e40118db625f403e400f80ce1f0a000c1b70001003629b80a2800306c413185390a7a14fc29b8001059a3f7c329866b02c10006012800d04f606fc13185850b2e12e4042803b02fe073401680b10ea603bc328865b036a000462c876d035607940f581790a5618f424080110da1000613d8263035601e40168c590162187c0078c3b000218ec63680c716f9003e0be8de300590036012807e800304a4000400981320002002c0490001000e000802105a607ec04c81b703561ff438f859b04c60b3407b800300b220f4539881d1af214f429c853f02ee1944329865b0cd60b8c066863b1fe2202a001c1b700b620d2000c009011e010c00480951462003c001811f001a00141ed87b7077a0004055400580120014007400d8006003c08f8475001200160938095002a0034022803d004a00141db804d01ba118a002c003001202540598015000a005c0488ba70bfe2c5a00bccff0bfe2fea007c009012a003402f80030012025400680b300ce022c09b8051003e058c0048095001a04dc1de8307004a29da006c003001204ac04a8b2b001e0034052810c801f029c00480950529000e00480950086000c00480290256005c0078b8e802f0d641ad802b016e0482001c04300120254001801709c22c4c5c780ab06b6003e500800e802f00240338095004a2cac00b40038012019c001400f80f200c2001c025001e000c05480090876004c03e81b70035000e0138043001e03e400c8003002601f407d8e248033073c0e680a500322d82013c0950011006e4a98c1b13f9003e0478009806601a400a802708fe003c00d905d001100d6032905b00a500c60018cd7006202ba007c04f1656006c019809d007e0054061808b012600246ad800f014a04446dc8cff00ae04740e7808d079205dc001822b01060222004c093001200fc045809d19da00d421c80b4809f00cc03b809c804f0184027401b8066027401f808b003615545278be680370274034801500c2035c82e806b19e2006c01384b080ef0054030c0610142003c04f8cfc80c301dc0048061173901de6788077174902d60498ced07c20f7c23040a1812602445d2408d99c6024c6734065811a01940308093175d02365d88d19011a347a032cbb30122346a02bcc77012631ca029c0531a36347c0138d1680a7014c68c80651a29014e00480931a25001627580a100c20244002405196ea0144395402180a60082002c05700090286050800481673b04002400d801a001200ec053003902c6029819c815f014c08d40ada0b20012055c0531d91029e0298e48814735a4002409d9abe001204cc2ad0009025622b8004811f1154002408b8b4a0012043c5a30009021602989b68107014c3c0408180a6054a03fc0530f0d01ee029881880f3014c16a407580a626b2038c05311c501be02989b480db014c49840498b6a001201fc5bb000900ee0298880805b014c4b1402380a62d9c45b4015800a3c2c0028015000a008c22a802d17e9005e1e08049002e415c102402d804607ec0168ccb00762ff410981dd174604ac0988c43183e31d4747827b04720744001403b965607745d1402d805a00045fe402d800a07ec011803b1f66096c129802d025604c482e806b1886307c63a8cef0032006c06d808103960d642fa800319f60bec03d402d800a008c22780fd0006072c0169057007d008e0028d8d1a0e008c037806d174501be00280231abe00d41ac80a7181d008e6838cfb011a2e8c595800500a6341c0378d0b011a2e8c0328cef1d06332c06180150b76008c6ad85a5014a028c0538c7508fe3f3c0e78475024233946848c43070e08841e9842900e901b60388db119dd01a67a8800480cf113c002404b800a012c03e405b81c20012009c00505ee004a029c005055e001400a80051f0a014c00282f717e901560db804680a7010c05c4051895e04fa023c10f0009011659880911839010e7d98004807f0d6401e4029839e073405a8029024100e62838004806b0014283835a80673634002402f8a220012012c015000900860db8818800b008404c80350009008601c8098800b0014010807c800b008400280450362014a010c03301310016010807d0086008401780250152001449586ef1bb61d743348265008e014a017c021008100960108041000a010c01080a9004a0b242df4025804a00bc0214025802600860218025004200fc03382c908f611b404285990b9e10443834043808600cc02d81b700d9010e49580050152170c326808300da054c6048d970362010c07c8ee300a100e6019809c805f001401780210d960084017800501f60b2404780ea804b00cc0db805a801706fc40e4005813206bc0198013006600e4002800b0a66015402980c1004a022c03c807f00820a8c16480690802025201cc005001614cc022803300a50016019801300662a0c02a84071dee1234002808700721c6418984b4800b01542e083f3000a103c78481008143102c5b8809316dd027e0308b9e813702dc05380ad07b1026602d81b70042026204bc709011a1dfa04ac14308c9009e1b0802681270da4013409186da009a046c371004d)) (q (ReplayFast.packedGroup 4 0x191c32d817b1249001e004804700aa0034003895280230004009804701f6015400886470f06365c0048025124900460068597004a015438085cd00120662005c0250016002479f400f804a0024036400b80aa011c0068263037e138c0d880250075001e13182cd0015000600480011da20072000c8d5001e3b44020894f004a00444fe81550906001c0008620801f3b4400780671da21f3c3e1814301f200da007c46d0b32173c3808647020203e4007401180ce00ca002c00500723b0a002c015001a0014488806f01ee11b4506808f08f10016006801b002a003400c80050a6207ec0db88d3001a14dc0d68555048a3d3c1488658800b16040068537003e06dc01086ef1ebe35041228553000a0042010c4e10096004c23587f0803f003400dc1b700e1006600681b70366215a00ac00d002a005e4ad805b12a500560068015036e230a00ac05b00e50036761802f004a14e40008009002e14dc25c800900023b0c00c800d00ba018c00280971e7e005412d80b100f200d200acec3001200640068063000a01e400a8064801b12e400685390002002400d40199d8600bc25c85390002002400c801b804a006c00b4019801a002476180050a6e006401285551d0601e40298015016100660128009000214e400b8009000212e429b801f00da) (ReplayFast.packedGroup 2 0x128009008e000c00280550002098c7bd81d109c5000600080168007011c0db800100de00e4000806f010e02b403a4001801613840128001000e06fc2cf80470006020402a807b01f603bc13d80b0800f000c02a800e80070094008800b00aa011c0038003001a165c00482c108f611b42e580f70e02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24770 : (runProg 6 (evenMask 217) (s24770,get4 s24770 0) p24770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h120 h127 h128
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u82 := (R u18 Z864 18)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4962,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1082 18),(R (R Z5798 u48 48) u107 107),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7018,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3384⟩,⟨⟨Z268,Z5241,Z268,Z268⟩,⟨Z1358,Z6222,Z1358,Z1358⟩,⟨Z2507,(R Z7568 u28 28),Z2507,Z2507⟩,Z3656⟩,⟨⟨(R u76 Z467 76),(R (R Z5384 u90 90) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1669 1),Z6690,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u120 Z2693 120),(R Z7752 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5553 u93 93) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z6811,Z1835,Z1835⟩,(R u62 (R u57 Z2970 57) 62),(R Z4441 u48 48)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4992,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5962,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,Z7145,Z2186,Z2186⟩,Z3445⟩,⟨⟨(R u71 Z319 71),(R Z5279 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,(R Z6334 u80 80),Z1390,Z1390⟩,⟨Z2563,Z7601,Z2563,Z2563⟩,Z3718⟩,⟨⟨(R Z545 u107 107),(R (R Z5422 u93 93) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1738 u38 38),Z6728,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2743 u61 61),Z7799,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4099⟩,⟨⟨(R u65 Z849 65),Z5611,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u104 104),(R Z6842 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u57 Z3034 57),Z4567⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5045,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),Z6030,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z7231,Z2250,Z2250⟩,Z3525⟩,⟨⟨(R u7 Z336 7),(R Z5321 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1546 126),Z6478,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z7656,Z2632,Z2632⟩,Z3805⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5452,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1767,Z6747,Z1767,Z1767⟩,(R Z2848 u56 56),Z4231⟩,⟨⟨Z928,(R Z5665 u48 48),Z928,Z928⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6863,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u62 Z3191 62),(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5213 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,Z6142,Z1235,Z1235⟩,⟨(R u109 Z2339 109),(R Z7355 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3595⟩,⟨⟨(R u1 Z398 1),(R Z5346 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,(R Z6582 u104 104),Z1614,Z1614⟩,⟨Z2661,(R Z7733 u28 28),Z2661,Z2661⟩,Z3860⟩,⟨⟨Z686,(R (R Z5514 u48 48) u93 93),Z686,Z686⟩,⟨Z1819,Z6772,Z1819,Z1819⟩,(R u57 Z2945 57),(R Z4298 u90 90)⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z5698,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u71 Z2022 71),Z6919,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4972 u48 48) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1104,(R Z5809 u107 107),Z1104,Z1104⟩,⟨Z2151,Z7033,Z2151,Z2151⟩,Z3390⟩,⟨⟨Z287,Z5248,Z287,Z287⟩,⟨Z1368,Z6242,Z1368,Z1368⟩,⟨(R u57 Z2522 57),Z7584,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3689⟩,⟨⟨(R u76 Z479 76),(R (R Z5397 u48 48) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2698 120),(R (R Z7760 u28 28) u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3915⟩,⟨⟨(R u71 Z748 71),(R (R Z5568 u48 48) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1842,Z6816,Z1842,Z1842⟩,(R u126 (R u121 Z2996 121) 126),Z4446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4997,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5982,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,Z7156,Z2196,Z2196⟩,Z3456⟩,⟨⟨(R u71 Z324 71),(R Z5296 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u76 Z1426 76),Z6406,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u18 Z2576 18),(R Z7607 u104 104),(R u18 Z2576 18),(R u18 Z2576 18)⟩,Z3729⟩,⟨⟨(R u76 Z580 76),(R Z5427 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1746,Z6732,Z1746,Z1746⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7823 u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4115⟩,⟨⟨(R Z859 u82 82),(R (R Z5618 u48 48) u107 107),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1871,(R Z6846 u28 28),Z1871,Z1871⟩,(R (R Z3069 u107 107) u127 127),Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5194 u90 90) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1193 20),(R Z6062 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,Z7261,Z2280,Z2280⟩,Z3566⟩,⟨⟨(R u7 Z340 7),(R (R Z5328 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1557 63),Z6506,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2642,(R Z7690 u28 28),Z2642,Z2642⟩,Z3824⟩,⟨⟨(R u109 Z629 109),Z5468,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1782,Z6752,Z1782,Z1782⟩,(R u120 Z2857 120),(R Z4263 u90 90)⟩,⟨⟨(R Z964 u84 84),Z5670,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),Z6867,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z3231 63),Z4702⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5222 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u57 Z1248 57),Z6162,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z7412 u80 80),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u65 Z421 65),(R Z5353 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1634,Z6614,Z1634,Z1634⟩,⟨Z2665,(R Z7739 u28 28),Z2665,Z2665⟩,Z3864⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5519 u93 93),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1823,(R Z6782 u80 80),Z1823,Z1823⟩,(R u121 Z2949 121),Z4322⟩,⟨⟨Z1044,(R Z5755 u107 107),Z1044,Z1044⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6936 u28 28) u80 80),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3341,(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4979,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1124 u82 82) u118 118),(R Z5845 u48 48),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨Z2160,(R Z7069 u80 80),Z2160,Z2160⟩,Z3422⟩,⟨⟨(R u102 Z291 102),Z5253,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1373,Z6262,Z1373,Z1373⟩,⟨(R u121 Z2542 121),(R Z7590 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3694⟩,⟨⟨Z493,(R Z5403 u90 90),Z493,Z493⟩,⟨(R u65 Z1704 65),Z6718,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2709 120),(R Z7765 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,(R Z4067 u93 93)⟩,⟨⟨Z772,(R Z5579 u93 93),Z772,Z772⟩,⟨Z1852,Z6831,Z1852,Z1852⟩,(R u57 Z3020 57),(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5022 u48 48) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5998,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z7173 u80 80),Z2207,Z2207⟩,Z3472⟩,⟨⟨(R u71 Z328 71),Z5305,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6422,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2607 u118 118),(R Z7618 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3776⟩,⟨⟨(R u76 Z587 76),Z5437,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1752,(R Z6738 u28 28),Z1752,Z1752⟩,⟨(R u62 Z2777 62),Z7830,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z5634 u48 48),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u109 (R u102 Z1902 102) 109),(R Z6851 u104 104),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,(R (R Z3094 u28 28) u64 64),(R Z4614 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5199 u90 90) u107 107),Z88,Z88⟩,⟨Z1210,Z6094,Z1210,Z1210⟩,⟨Z2285,Z7275,Z2285,Z2285⟩,Z3574⟩,⟨⟨(R u7 Z344 7),(R (R Z5334 u90 90) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1585,(R Z6538 u28 28),Z1585,Z1585⟩,⟨Z2647,Z7701,Z2647,Z2647⟩,Z3835⟩,⟨⟨Z652,(R Z5475 u107 107),Z652,Z652⟩,⟨Z1794,Z6757,Z1794,Z1794⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z4285 u48 48) u90 90)⟩,⟨⟨(R u20 (R u18 Z971 18) 20),(R Z5676 u107 107),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨(R u7 Z1993 7),Z6878,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5229 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z6182,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2429 109),(R (R Z7418 u80 80) u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3632⟩,⟨⟨(R u65 Z428 65),(R Z5358 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6642,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u20 Z2670 20),(R Z7744 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3874⟩,⟨⟨(R u7 Z707 7),(R Z5526 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,(R (R Z6788 u80 80) u104 104),Z1827,Z1827⟩,(R u121 Z2955 121),(R Z4383 u93 93)⟩,⟨⟨(R Z1070 u93 93),(R Z5770 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,(R Z6966 u104 104),Z2083,Z2083⟩,Z3355,(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4985,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5864,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2171,Z7121,Z2171,Z2171⟩,Z3428⟩,⟨⟨(R u7 Z310 7),Z5271,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1379,(R (R Z6310 u28 28) u80 80),Z1379,Z1379⟩,⟨(R u121 Z2550 121),(R Z7594 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨(R Z518 u12 12),(R Z5410 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1726,Z6723,Z1726,Z1726⟩,⟨Z2723,(R Z7777 u104 104),Z2723,Z2723⟩,(R Z4086 u107 107)⟩,⟨⟨Z811,(R Z5591 u48 48),Z811,Z811⟩,⟨Z1859,Z6837,Z1859,Z1859⟩,(R u63 (R u57 Z3030 57) 63),Z4506⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5038 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z6014,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z7217 u28 28),Z2213,Z2213⟩,Z3517⟩,⟨⟨(R u71 Z332 71),(R Z5315 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6446,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,Z7629,Z2613,Z2613⟩,Z3787⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5444,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u102 Z1757 102),Z6742,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u63 Z2836 63),(R Z4219 u107 107)⟩,⟨⟨(R u18 Z882 18),Z5641,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6856,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R Z3119 u128 128),(R Z4655 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5206 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1223 120),Z6122,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2289 u107 107),(R (R Z7297 u28 28) u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3589⟩,⟨⟨Z387,(R Z5340 u90 90),Z387,Z387⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6554 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2656,(R Z7718 u104 104),Z2656,Z2656⟩,Z3841⟩,⟨⟨Z657,(R Z5492 u48 48),Z657,Z657⟩,⟨(R Z1815 u107 107),Z6761,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z4289 u90 90)⟩,⟨⟨(R u20 Z977 20),(R Z5689 u48 48),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5235,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6202,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z7457 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3642⟩,⟨⟨Z440,(R Z5376 u90 90),Z440,Z440⟩,⟨Z1659,(R Z6674 u104 104),Z1659,Z1659⟩,⟨Z2680,(R Z7748 u28 28),Z2680,Z2680⟩,Z3878⟩,⟨⟨(R u7 Z716 7),(R Z5545 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z6807,Z1831,Z1831⟩,(R u121 Z2962 121),(R Z4407 u93 93)⟩,⟨⟨(R Z1075 u93 93),Z5781,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6992 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3375,(R Z4957 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4964,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1086,(R (R Z5800 u48 48) u107 107),Z1086,Z1086⟩,⟨Z2136,(R Z7027 u104 104),Z2136,Z2136⟩,Z3385⟩,⟨⟨(R Z269 u38 38),Z5242,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1363 u28 28),Z6226,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3658⟩,⟨⟨(R u76 Z470 76),(R (R Z5385 u90 90) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1672 1),Z6694,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,(R Z7755 u28 28),Z2694,Z2694⟩,Z3883⟩,⟨⟨(R u71 Z742 71),(R (R Z5557 u93 93) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z6812,Z1836,Z1836⟩,(R u62 (R u57 Z2971 57) 62),(R Z4442 u48 48)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4993 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z5966,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),(R Z7147 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3446⟩,⟨⟨(R u71 Z320 71),(R Z5292 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z6342 u80 80),Z1391,Z1391⟩,⟨Z2566,Z7602,Z2566,Z2566⟩,Z3719⟩,⟨⟨(R u76 Z574 76),(R (R Z5424 u48 48) u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1740,Z6729,Z1740,Z1740⟩,⟨(R Z2744 u61 61),(R Z7808 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4102⟩,⟨⟨(R u65 Z851 65),Z5612,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u104 104),(R (R Z6843 u28 28) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 Z3046 121),Z4570⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5049,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u71 Z1175 71),Z6034,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R (R Z7252 u28 28) u104 104),Z2256,Z2256⟩,Z3550⟩,⟨⟨(R u7 Z337 7),(R Z5322 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6486,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2634,Z7659,Z2634,Z2634⟩,Z3806⟩,⟨⟨Z599,(R Z5464 u107 107),Z599,Z599⟩,⟨Z1770,Z6748,Z1770,Z1770⟩,(R u120 Z2852 120),Z4247⟩,⟨⟨Z943,Z5666,Z943,Z943⟩,⟨Z1977,(R Z6864 u104 104),Z1977,Z1977⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4675⟩⟩,⟨⟨⟨Z141,(R Z5215 u48 48),Z141,Z141⟩,⟨(R u57 Z1239 57),Z6146,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z7358 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u1 Z402 1),(R Z5347 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6586,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2662,(R Z7734 u28 28),Z2662,Z2662⟩,Z3861⟩,⟨⟨Z695,(R Z5515 u93 93),Z695,Z695⟩,⟨Z1820,Z6773,Z1820,Z1820⟩,(R u57 Z2946 57),(R Z4300 u90 90)⟩,⟨⟨(R u20 Z989 20),Z5700,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2023 71),(R Z6922 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3333,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4973 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R Z5812 u107 107),Z1105,Z1105⟩,⟨Z2154,Z7046,Z2154,Z2154⟩,Z3413⟩,⟨⟨(R u102 Z288 102),(R Z5249 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1369,Z6246,Z1369,Z1369⟩,⟨(R u121 Z2535 121),Z7586,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩,⟨⟨(R u76 Z481 76),(R (R Z5398 u48 48) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),Z6714,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2703 120),(R (R Z7761 u28 28) u104 104),(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z5570 u48 48) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,(R Z6819 u28 28),Z1846,Z1846⟩,(R u126 (R u121 Z2997 121) 126),Z4447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z5986,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z7157,Z2198,Z2198⟩,Z3469⟩,⟨⟨(R u71 Z325 71),Z5298,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1427,(R Z6409 u28 28),Z1427,Z1427⟩,⟨(R u18 Z2579 18),(R Z7613 u104 104),(R u18 Z2579 18),(R u18 Z2579 18)⟩,Z3754⟩,⟨⟨(R u76 Z581 76),(R Z5429 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u102 Z1749 102),(R Z6733 u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7824 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4116⟩,⟨⟨(R u20 (R u18 Z866 18) 20),(R Z5619 u107 107),(R u20 (R u18 Z866 18) 20),(R u20 (R u18 Z866 18) 20)⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6847 u28 28),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,Z3071,(R (R Z4594 u48 48) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5195 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,Z6074,Z1196,Z1196⟩,⟨(R u76 Z2281 76),Z7265,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3569⟩,⟨⟨(R u7 Z341 7),(R (R Z5330 u90 90) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1558,(R Z6514 u104 104),Z1558,Z1558⟩,⟨Z2643,(R (R Z7692 u28 28) u104 104),Z2643,Z2643⟩,Z3825⟩,⟨⟨(R u109 Z632 109),Z5469,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1787,Z6753,Z1787,Z1787⟩,(R u120 Z2858 120),(R Z4266 u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5673 u48 48) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6869 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4703⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5223 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1250 57),Z6166,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2367 62),(R (R Z7413 u28 28) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3616⟩,⟨⟨(R u65 Z422 65),(R (R Z5354 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z6622,Z1637,Z1637⟩,⟨Z2666,(R Z7740 u28 28),Z2666,Z2666⟩,Z3866⟩,⟨⟨(R Z703 u110 110),(R Z5522 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1824,(R (R Z6783 u28 28) u80 80),Z1824,Z1824⟩,(R u121 Z2951 121),(R Z4334 u107 107)⟩,⟨⟨Z1046,(R Z5759 u107 107),Z1046,Z1046⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R Z6939 u80 80),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,Z3351,(R Z4940 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4981,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5848 u48 48),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2161,(R Z7097 u28 28),Z2161,Z2161⟩,Z3424⟩,⟨⟨(R u102 Z292 102),Z5256,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1374,Z6278,Z1374,Z1374⟩,⟨(R u121 Z2544 121),(R Z7591 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨(R Z514 u12 12),(R Z5404 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,Z6719,Z1712,Z1712⟩,⟨(R Z2716 u84 84),Z7769,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4071⟩,⟨⟨(R Z779 u12 12),(R Z5582 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1853,Z6832,Z1853,Z1853⟩,(R u57 Z3021 57),Z4490⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5027 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6002,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,(R Z7178 u28 28),Z2209,Z2209⟩,Z3473⟩,⟨⟨(R u71 Z329 71),Z5308,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,(R Z6430 u104 104),Z1461,Z1461⟩,⟨(R (R Z2608 u82 82) u118 118),(R Z7623 u104 104),(R (R Z2608 u82 82) u118 118),(R (R Z2608 u82 82) u118 118)⟩,Z3778⟩,⟨⟨(R u76 Z588 76),Z5438,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1753,Z6739,Z1753,Z1753⟩,⟨(R u62 Z2781 62),(R Z7834 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u20 (R u18 Z877 18) 20),(R Z5636 u48 48),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u102 Z1903 102),Z6852,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R Z3097 u28 28) u64 64),(R Z4650 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5201 u48 48) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1212 120),Z6102,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2286 76),(R Z7283 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3575⟩,⟨⟨(R u71 Z361 71),(R (R Z5335 u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1600 u93 93),(R Z6542 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2649,Z7705,Z2649,Z2649⟩,Z3837⟩,⟨⟨Z653,(R Z5488 u48 48),Z653,Z653⟩,⟨Z1797,Z6758,Z1797,Z1797⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4286 u48 48) u90 90)⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z5678 u107 107),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R u7 Z1995 7),Z6879,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R Z3237 u61 61) 63),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5230 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z6186,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2431 109),(R (R Z7446 u28 28) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3633⟩,⟨⟨(R u65 Z430 65),(R Z5359 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6646,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2674,(R Z7745 u28 28),Z2674,Z2674⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R Z5528 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,(R Z6789 u80 80),Z1828,Z1828⟩,(R u121 Z2956 121),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨Z1072,(R Z5772 u48 48),Z1072,Z1072⟩,⟨(R u57 Z2086 57),Z6978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3359,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5954,Z1129,Z1129⟩,⟨Z2177,(R Z7123 u104 104),Z2177,Z2177⟩,Z3430⟩,⟨⟨(R u7 Z316 7),Z5272,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1386,(R Z6314 u80 80),Z1386,Z1386⟩,⟨(R u121 Z2551 121),(R Z7595 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R u76 Z520 76),(R Z5413 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1732,Z6724,Z1732,Z1732⟩,⟨Z2735,Z7778,Z2735,Z2735⟩,(R Z4093 u48 48)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5592,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨Z1860,(R Z6839 u28 28),Z1860,Z1860⟩,(R u63 (R u57 Z3031 57) 63),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5040 u48 48),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u71 Z1169 71),Z6018,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z7218,Z2242,Z2242⟩,Z3519⟩,⟨⟨(R u71 Z333 71),(R Z5317 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6454 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2619,Z7639,Z2619,Z2619⟩,Z3789⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5445 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1758,(R Z6743 u104 104),Z1758,Z1758⟩,(R u63 Z2840 63),(R Z4225 u48 48)⟩,⟨⟨Z917,Z5645,Z917,Z917⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6858 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R Z3120 u128 128),(R Z4659 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1224 120),(R Z6130 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2332 109),(R Z7298 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R Z5342 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1604 u127 127),(R Z6558 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2657,Z7727,Z2657,Z2657⟩,Z3854⟩,⟨⟨Z663,Z5494,Z663,Z663⟩,⟨(R Z1816 u107 107),Z6762,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2939 57),(R Z4291 u90 90)⟩,⟨⟨(R u20 Z980 20),(R Z5691 u48 48),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2018 71),Z6894,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5237,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z6206,Z1341,Z1341⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z7469 u80 80) u104 104),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3645⟩,⟨⟨Z459,(R Z5378 u90 90),Z459,Z459⟩,⟨(R u1 Z1663 1),(R Z6678 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2681 20),(R (R Z7749 u28 28) u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3879⟩,⟨⟨(R u7 Z719 7),(R Z5547 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1832,(R Z6808 u28 28),Z1832,Z1832⟩,(R u121 Z2963 121),(R Z4415 u93 93)⟩,⟨⟨Z1076,Z5784,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6994 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3376,(R Z4959 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4966 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1088 18),(R Z5802 u107 107),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨Z2141,Z7031,Z2141,Z2141⟩,Z3386⟩,⟨⟨(R Z270 u38 38),Z5243,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),Z6230,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),Z7581,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z473,(R (R Z5386 u90 90) u107 107),Z473,Z473⟩,⟨(R u65 Z1689 65),Z6698,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,(R Z7758 u28 28),Z2695,Z2695⟩,Z3884⟩,⟨⟨(R u71 Z745 71),(R (R Z5566 u48 48) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,(R Z6813 u104 104),Z1837,Z1837⟩,(R u62 (R u57 Z2972 57) 62),(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4995 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5970 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),Z7152,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3451⟩,⟨⟨(R u71 Z321 71),(R Z5293 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,(R Z6346 u80 80),Z1392,Z1392⟩,⟨Z2572,Z7603,Z2572,Z2572⟩,Z3721⟩,⟨⟨(R u76 Z575 76),(R Z5425 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u102 Z1743 102),Z6730,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2745 u61 61),(R Z7810 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4107⟩,⟨⟨(R u65 Z853 65),Z5613,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u104 104),(R Z6844 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u121 Z3048 121),Z4571⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5052,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z6042 u80 80),Z1182,Z1182⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7254 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3563⟩,⟨⟨(R u7 Z338 7),(R Z5325 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z6490,Z1553,Z1553⟩,⟨Z2635,Z7671,Z2635,Z2635⟩,Z3809⟩,⟨⟨(R Z621 u45 45),(R Z5466 u48 48),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1773,(R Z6749 u80 80),Z1773,Z1773⟩,(R u120 Z2854 120),(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z958,Z5667,Z958,Z958⟩,⟨(R u7 Z1981 7),Z6865,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3206 126),Z4679⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5216,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),(R Z6150 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z7359 u28 28),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R Z5348 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6602,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2663,(R (R Z7736 u28 28) u104 104),Z2663,Z2663⟩,Z3862⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5516 u93 93),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1821,(R Z6774 u104 104),Z1821,Z1821⟩,(R u57 Z2947 57),(R Z4307 u90 90)⟩,⟨⟨Z1023,Z5703,Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z6925,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3337,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4975 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1110,(R Z5838 u48 48),Z1110,Z1110⟩,⟨Z2157,(R Z7048 u104 104),Z2157,Z2157⟩,Z3415⟩,⟨⟨(R u102 Z289 102),(R Z5251 u48 48),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1370,(R Z6254 u28 28),Z1370,Z1370⟩,⟨(R u121 Z2538 121),(R Z7588 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨Z484,(R (R Z5399 u48 48) u90 90),Z484,Z484⟩,⟨(R u65 Z1700 65),Z6715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R Z7763 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5573 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1847,Z6821,Z1847,Z1847⟩,Z3018,Z4474⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5000,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5990 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,(R Z7165 u104 104),Z2200,Z2200⟩,Z3470⟩,⟨⟨(R u71 Z326 71),Z5299,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u76 Z1430 76),(R Z6410 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2581,Z7614,Z2581,Z2581⟩,Z3756⟩,⟨⟨(R u76 Z582 76),Z5431,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1750 102),Z6735,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7825 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u20 (R u18 Z868 18) 20),(R Z5632 u48 48),(R u20 (R u18 Z868 18) 20),(R u20 (R u18 Z868 18) 20)⟩,⟨(R Z1897 u45 45),Z6848,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z3092 u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5196 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1199 20),(R Z6082 u104 104),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2283 76),(R Z7267 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3570⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1560 63),Z6518,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2645,(R Z7693 u28 28),Z2645,Z2645⟩,Z3830⟩,⟨⟨(R u109 Z638 109),Z5471,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1788,(R Z6754 u28 28),Z1788,Z1788⟩,(R Z2877 u127 127),(R Z4275 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5674 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6874 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4715⟩⟩,⟨⟨⟨Z194,(R Z5225 u93 93),Z194,Z194⟩,⟨(R u57 Z1253 57),Z6170,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R Z7414 u80 80),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u65 Z424 65),(R (R Z5356 u48 48) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1643,(R Z6634 u104 104),Z1643,Z1643⟩,⟨Z2668,(R Z7741 u28 28),Z2668,Z2668⟩,Z3868⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5523 u93 93) u107 107),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1825,(R Z6785 u80 80),Z1825,Z1825⟩,(R u121 Z2952 121),(R Z4342 u48 48)⟩,⟨⟨Z1050,(R Z5768 u48 48),Z1050,Z1050⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6961 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3352,(R (R Z4945 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4982 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),Z5855,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z7100,Z2162,Z2162⟩,Z3425⟩,⟨⟨(R u102 Z293 102),(R Z5268 u107 107),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1375,(R Z6298 u80 80),Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R Z515 u12 12),(R Z5406 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1714,Z6720,Z1714,Z1714⟩,⟨Z2719,(R Z7771 u104 104),Z2719,Z2719⟩,Z4074⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5588,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1854,(R Z6834 u104 104),Z1854,Z1854⟩,(R u57 Z3022 57),Z4494⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5036 u48 48),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u71 Z1163 71),Z6006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z7179,Z2210,Z2210⟩,Z3475⟩,⟨⟨(R u71 Z330 71),(R (R Z5313 u90 90) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6434,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z7625 u104 104),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3782⟩,⟨⟨(R u76 Z592 76),Z5439,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1755 102),Z6740,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 Z2790 62),(R Z7843 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4203⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z5638,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6853,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z3117,(R Z4651 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5202 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1217 120),(R Z6110 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2287 76),Z7290,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3577⟩,⟨⟨(R u71 Z363 71),(R (R Z5336 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6546 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2651,(R Z7707 u104 104),Z2651,Z2651⟩,Z3839⟩,⟨⟨Z654,(R Z5489 u48 48),Z654,Z654⟩,⟨(R Z1813 u107 107),(R Z6759 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4287 u48 48) u90 90)⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z5687 u48 48),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R u7 Z1996 7),Z6880,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5231 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6194 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3635⟩,⟨⟨(R u65 Z431 65),(R Z5361 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6650,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2675 20),(R Z7746 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3876⟩,⟨⟨(R u7 Z713 7),(R Z5530 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1829,(R Z6790 u80 80),Z1829,Z1829⟩,(R u121 Z2957 121),(R Z4399 u93 93)⟩,⟨⟨(R Z1073 u93 93),Z5775,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u57 Z2097 57),(R Z6982 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4987,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z5957,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),(R Z7130 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3441⟩,⟨⟨(R u7 Z317 7),Z5273,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z6322 u80 80),Z1388,Z1388⟩,⟨Z2560,(R Z7596 u28 28),Z2560,Z2560⟩,Z3715⟩,⟨⟨(R u76 Z522 76),(R Z5419 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1734 u38 38),(R Z6726 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2740 u61 61),Z7780,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4094 u48 48)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5608 u107 107),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1864,(R Z6840 u28 28),Z1864,Z1864⟩,(R u57 Z3032 57),(R Z4562 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5042,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z6022,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R Z7222 u104 104),Z2244,Z2244⟩,Z3521⟩,⟨⟨Z334,(R (R Z5318 u90 90) u107 107),Z334,Z334⟩,⟨(R u126 Z1541 126),Z6466,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2620,(R Z7648 u28 28),Z2620,Z2620⟩,Z3792⟩,⟨⟨(R u76 Z596 76),(R Z5447 u48 48),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1762,Z6745,Z1762,Z1762⟩,(R u63 Z2842 63),(R Z4226 u48 48)⟩,⟨⟨(R u20 Z922 20),Z5648,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6859,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,Z3121,(R Z4666 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5210,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 Z1228 120),Z6134,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u109 Z2334 109),(R Z7300 u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R Z5343 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6562 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2658,Z7728,Z2658,Z2658⟩,Z3858⟩,⟨⟨(R Z677 u30 30),Z5495,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1817 u107 107),(R Z6764 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),(R Z4294 u90 90)⟩,⟨⟨(R u20 (R u18 Z982 18) 20),Z5693,(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨(R u71 Z2019 71),(R Z6896 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3324,(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5238 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1353,(R Z6214 u104 104),Z1353,Z1353⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7470 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3647⟩,⟨⟨(R Z462 u12 12),(R Z5380 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1666 1),(R Z6682 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2682 20),(R Z7750 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R Z5549 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,(R (R u121 Z2964 121) u125 125),Z4422⟩,⟨⟨(R u18 Z1077 18),(R (R Z5796 u48 48) u107 107),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u121 Z2119 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4967 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z1095 18),(R Z5805 u107 107),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2143,Z7032,Z2143,Z2143⟩,Z3388⟩,⟨⟨(R u102 Z286 102),Z5245,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1365 u28 28),(R Z6234 u80 80),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),(R Z7583 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u76 Z477 76),(R (R Z5388 u90 90) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1692 65),Z6702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2697 120),(R (R Z7759 u28 28) u104 104),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3886⟩,⟨⟨(R u71 Z746 71),(R (R Z5567 u48 48) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,Z6814,Z1838,Z1838⟩,(R u126 (R u121 Z2992 121) 126),Z4445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4996,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R Z7153 u104 104),Z2194,Z2194⟩,Z3452⟩,⟨⟨(R u71 Z322 71),(R Z5294 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,Z6402,Z1393,Z1393⟩,⟨(R u18 Z2573 18),Z7605,(R u18 Z2573 18),(R u18 Z2573 18)⟩,Z3722⟩,⟨⟨(R u76 Z576 76),(R Z5426 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u102 Z1744 102),Z6731,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2761,Z7813,Z2761,Z2761⟩,Z4114⟩,⟨⟨(R u65 Z856 65),Z5615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u104 104),(R Z6845 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u121 Z3059 121),Z4583⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5193 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1187 20),Z6050,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2279,(R Z7255 u28 28),Z2279,Z2279⟩,Z3564⟩,⟨⟨(R u7 Z339 7),(R (R Z5327 u90 90) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1554,(R Z6494 u28 28),Z1554,Z1554⟩,⟨Z2637,(R Z7688 u28 28),Z2637,Z2637⟩,Z3823⟩,⟨⟨Z626,Z5467,Z626,Z626⟩,⟨Z1779,Z6751,Z1779,Z1779⟩,(R u120 Z2855 120),(R Z4262 u90 90)⟩,⟨⟨Z961,Z5668,Z961,Z961⟩,⟨(R u7 Z1984 7),Z6866,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z4687⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5218,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u57 Z1245 57),Z6154,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7366,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u65 Z418 65),(R Z5350 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1633,(R Z6610 u104 104),Z1633,Z1633⟩,⟨Z2664,(R Z7737 u28 28),Z2664,Z2664⟩,Z3863⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5517 u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1822,(R Z6780 u80 80),Z1822,Z1822⟩,(R (R u57 Z2948 57) u61 61),(R Z4308 u90 90)⟩,⟨⟨Z1032,(R (R Z5754 u48 48) u107 107),Z1032,Z1032⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6933 u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3339,(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4977 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R Z5841 u48 48),Z1116,Z1116⟩,⟨Z2159,Z7055,Z2159,Z2159⟩,Z3420⟩,⟨⟨Z290,Z5252,Z290,Z290⟩,⟨Z1372,Z6258,Z1372,Z1372⟩,⟨(R u121 Z2541 121),(R Z7589 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3692⟩,⟨⟨(R Z491 u90 90),(R (R Z5401 u48 48) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R Z6716 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,(R Z7764 u28 28),Z2706,Z2706⟩,Z4061⟩,⟨⟨(R Z754 u80 80),(R Z5575 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1848,(R Z6829 u28 28),Z1848,Z1848⟩,(R u63 (R u57 Z3019 57) 63),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5019,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z5994,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z7166 u104 104),Z2204,Z2204⟩,Z3471⟩,⟨⟨(R u71 Z327 71),Z5301,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u76 Z1439 76),Z6418,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2589,Z7616,Z2589,Z2589⟩,Z3763⟩,⟨⟨(R u76 Z586 76),(R Z5436 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u102 Z1751 102),Z6737,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7828,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4195⟩,⟨⟨(R u18 Z873 18),(R Z5633 u48 48),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u109 (R u102 Z1899 102) 109),Z6849,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,(R (R Z3093 u28 28) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5198 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1206 u56 56),Z6086,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2284 76),(R Z7273 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3572⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1566 63),(R Z6534 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩,Z3833⟩,⟨⟨(R Z646 u93 93),(R (R Z5474 u48 48) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,Z6756,Z1790,Z1790⟩,(R u120 Z2911 120),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R Z968 u84 84),(R Z5675 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6876 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5228 u48 48) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),(R Z6174 u80 80),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z7416 u80 80),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3620⟩,⟨⟨(R u65 Z427 65),(R Z5357 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u128 128),Z6638,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2669,(R (R Z7743 u28 28) u104 104),Z2669,Z2669⟩,Z3873⟩,⟨⟨Z705,(R (R Z5525 u48 48) u93 93),Z705,Z705⟩,⟨Z1826,(R Z6786 u80 80),Z1826,Z1826⟩,(R u121 Z2953 121),(R Z4374 u93 93)⟩,⟨⟨Z1056,(R Z5769 u48 48),Z1056,Z1056⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6964,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,Z3353,(R Z4946 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4984 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5858,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2164,(R Z7102 u104 104),Z2164,Z2164⟩,Z3427⟩,⟨⟨Z294,(R Z5270 u48 48),Z294,Z294⟩,⟨Z1376,(R Z6302 u80 80),Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R Z517 u12 12),(R Z5408 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1720,(R Z6721 u28 28),Z1720,Z1720⟩,⟨Z2720,Z7772,Z2720,Z2720⟩,Z4082⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5589 u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1858,Z6835,Z1858,Z1858⟩,(R u63 (R u57 Z3029 57) 63),Z4495⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5037 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z6010 u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z7193 u80 80),Z2212,Z2212⟩,Z3505⟩,⟨⟨(R u71 Z331 71),(R Z5314 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2612 u82 82) u118 118),Z7627,(R (R Z2612 u82 82) u118 118),(R (R Z2612 u82 82) u118 118)⟩,Z3783⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5441,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u102 Z1756 102),Z6741,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2825,(R Z7844 u104 104),Z2825,Z2825⟩,Z4206⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z5639,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u102 Z1957 102),Z6854,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3118 u128 128),(R Z4654 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5203 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1222,Z6118,Z1222,Z1222⟩,⟨(R u76 Z2288 76),(R Z7294 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3579⟩,⟨⟨(R u71 Z366 71),(R (R Z5338 u90 90) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6550 u28 28) u104 104),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2652,(R Z7713 u104 104),Z2652,Z2652⟩,Z3840⟩,⟨⟨Z656,(R Z5490 u48 48),Z656,Z656⟩,⟨Z1814,Z6760,Z1814,Z1814⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z4288 u48 48) u90 90)⟩,⟨⟨(R u20 Z976 20),(R Z5688 u48 48),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1997 7),Z6881,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318,Z4925⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5233 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u18 Z1296 18),Z6198,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z7449 u28 28) u80 80),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3641⟩,⟨⟨Z436,(R (R Z5375 u48 48) u90 90),Z436,Z436⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6654 u104 104),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u20 Z2676 20),(R Z7747 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3877⟩,⟨⟨(R u7 Z714 7),(R (R Z5544 u48 48) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,(R Z6791 u80 80),Z1830,Z1830⟩,(R u121 Z2961 121),(R Z4403 u93 93)⟩,⟨⟨(R Z1074 u93 93),Z5777,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 Z2099 57),Z6988,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373,(R Z4952 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4989,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u110 110),(R (R Z7132 u28 28) u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3443⟩,⟨⟨(R u71 Z318 71),Z5275,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R (R Z6330 u80 80) u104 104),Z1389,Z1389⟩,⟨Z2561,Z7598,Z2561,Z2561⟩,Z3716⟩,⟨⟨(R u76 Z525 76),(R Z5421 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1735 u38 38),Z6727,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2741 u61 61),(R Z7787 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4097⟩,⟨⟨(R u1 Z823 1),(R Z5610 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1865 u104 104),(R Z6841 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u57 Z3033 57),(R Z4564 u48 48)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5043,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u71 Z1172 71),Z6026,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z7224,Z2245,Z2245⟩,Z3522⟩,⟨⟨(R u7 Z335 7),(R (R Z5320 u48 48) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),(R Z6474 u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2623,(R Z7651 u28 28),Z2623,Z2623⟩,Z3803⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5448,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,(R u63 Z2843 63),(R Z4227 u48 48)⟩,⟨⟨(R u20 Z926 20),(R Z5663 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6861,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R Z3123 u128 128),(R Z4667 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5212,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),Z6138,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2336 109),(R Z7322 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3594⟩,⟨⟨(R u1 Z396 1),(R (R Z5345 u48 48) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1606,(R Z6566 u28 28),Z1606,Z1606⟩,⟨Z2660,Z7729,Z2660,Z2660⟩,Z3859⟩,⟨⟨Z683,(R Z5509 u93 93),Z683,Z683⟩,⟨Z1818,Z6771,Z1818,Z1818⟩,(R u57 Z2941 57),(R Z4295 u90 90)⟩,⟨⟨(R u20 (R u18 Z983 18) 20),Z5696,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨(R u71 Z2021 71),Z6910,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326,Z4931⟩⟩,⟨⟨⟨Z247,(R Z5240 u48 48),Z247,Z247⟩,⟨Z1355,Z6218,Z1355,Z1355⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z7479 u80 80) u104 104),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3651⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5383 u48 48) u90 90) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u1 Z1668 1),(R Z6686 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u20 Z2686 20),(R Z7751 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z6810,Z1834,Z1834⟩,(R u62 (R u57 Z2966 57) 62),(R Z4434 u107 107)⟩,⟨⟨Z1080,(R (R Z5797 u48 48) u107 107),Z1080,Z1080⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7000 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3382,Z4961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24770 ok24770)
