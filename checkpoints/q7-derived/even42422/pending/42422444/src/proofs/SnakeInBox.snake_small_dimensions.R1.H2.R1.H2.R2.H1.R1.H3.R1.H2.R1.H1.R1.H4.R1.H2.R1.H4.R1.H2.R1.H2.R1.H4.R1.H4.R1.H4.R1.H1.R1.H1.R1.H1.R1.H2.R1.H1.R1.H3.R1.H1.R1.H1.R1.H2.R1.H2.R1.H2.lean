import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37425 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424613) (lf 1044946171204288520) (lf 286725)) (node (lf 57727649128485) (lf 954848888547131420) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323533) (lf 13422362682) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 1130531059751780372) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293082253) (lf 105562444922920) (lf 7674539170375017906196) (lf 95118293082253)) (node (lf 12886352016) (lf 954857684640038952) (lf 12886352016) (lf 12886352016)) (node (lf 1531274456545771540) (lf 9150611986836148224064) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 17114783927) (lf 134701315047462) (lf 17114783927) (lf 17114783927))) (node (node (lf 116558702747794) (lf 475147) (lf 1044957166320730134) (lf 116558702747794)) (node (lf 96114251522628260181950494) (lf 15435874344) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101304989) (lf 981901274113589332) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 1103509465208782916) (lf 3195139) (lf 3195139))) (node (node (lf 6510092319) (lf 1117015861950873696) (lf 1044939579503476798) (lf 6510092319)) (node (lf 7822338331541218279556) (lf 1008906378532044854) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132901) (lf 81372115009544) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473717) (lf 738675003700232200) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3449251) (lf 765688905285681164) (lf 1204363)) (node (lf 11476942986) (lf 864776897476165660) (lf 11476942986) (lf 11476942986)) (node (lf 7449731147) (lf 1144030862041055290) (lf 7449731147) (lf 7449731147)) (node (lf 17047609574) (lf 16844898326) (lf 17047609574) (lf 17047609574))) (node (node (lf 81605370723245044590002182) (lf 139647305891880) (lf 7010555462912068419604) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 12214255656) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745097) (lf 116561655005256) (lf 1745097) (lf 1745097)) (node (lf 1040507) (lf 1130525563669954602) (lf 1040507) (lf 1040507))) (node (node (lf 85231410240267290920763402) (lf 1116998270033264704) (lf 6494019616045590200356) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 918828887084318764) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321375) (lf 136353669906516) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 1130525566220091472) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 1144040758518464614) (lf 1044942872669372484) (lf 11208532131)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777123) (lf 138001460477960) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408193) (lf 999889283538255880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 828755799320117260) (lf 10000375941)) (node (lf 103915728511141) (lf 8412670146501176623132) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396576851988690042896) (lf 15435874362) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 1130514567479771162) (lf 2023669) (lf 2023669))) (node (node (lf 139273) (lf 11543863340) (lf 7674755343157132083220) (lf 139273)) (node (lf 1107989974220161190) (lf 1116998268757737512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 8043735291414593568844) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105565) (lf 1130525564072607792) (lf 2105565) (lf 2105565))) (node (node (lf 1946329101) (lf 1035940073541779532) (lf 8781415882289246978086) (lf 1946329101)) (node (lf 5570650179) (lf 8412634126500250615852) (lf 5570650179) (lf 5570650179)) (node (lf 15101321437) (lf 1144034160576118874) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 855760899175186440) (lf 3293463) (lf 3293463))) (node (node (lf 6778331173) (lf 954848888546983964) (lf 6778331173) (lf 6778331173)) (node (lf 58829979607107) (lf 981884781439172662) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755017) (lf 137998104707084) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195211) (lf 882798990016725000) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 954848888546885643) (lf 747678904554274836) (lf 106507)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 5704933443) (lf 8043735284817523802176) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 1130514568150859812) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 12214951990) (lf 111063023042582) (lf 12013707411)) (node (lf 12953559213) (lf 1144030862041055272) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 1008918473831350348) (lf 6241869909) (lf 6241869909)) (node (lf 14093884496544902398014) (lf 134702925660222) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253979) (lf 1144030862645379156) (lf 8560081977201117233194) (lf 253979)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 15301689444) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457321) (lf 936830091722391560) (lf 3457321) (lf 3457321))) (node (node (lf 88858040197222780681601030) (lf 94568469331996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 1144014369366818870) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355080077512) (lf 1103509461450686476) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391835) (lf 127555697704968) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 1071971067906097160) (lf 548883)) (node (lf 1400875) (lf 1035913683047759900) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1026932871938015290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 137999715434518) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 123154362794024) (lf 7674584206371291693076) (lf 112710479093893)) (node (lf 417811) (lf 94565113888808) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 12885770304) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 1130517866820010022) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 139646432919563) (lf 828755800259641370) (lf 3691175955)) (node (lf 140200551833759) (lf 139646433312808) (lf 140200551833759) (lf 140200551833759)) (node (lf 8265136760400524181660) (lf 8486511196778003169364) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3285391) (lf 134704133701702) (lf 3285391) (lf 3285391))) (node (node (lf 6510092317) (lf 125353654567012) (lf 1044942878038360132) (lf 6510092317)) (node (lf 8412670172896167501956) (lf 12214288438) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074085041039229092) (lf 137999044263944) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 855768595756695560) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3187075) (lf 6272586616372495335436) (lf 1597587)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 14630469690) (lf 14027448523) (lf 14027448523)) (node (lf 139654017630414) (lf 138002668584982) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695889) (lf 900814492802809900) (lf 882806691967041556) (lf 1695889)) (node (lf 11437512784544503578646) (lf 116553870164008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 8412724213885960978504) (lf 2040009) (lf 2040009)) (node (lf 2089211) (lf 134702523875376) (lf 2089211) (lf 2089211))) (node (node (lf 120407194837147) (lf 981894679258415176) (lf 828759099465662500) (lf 120407194837147)) (node (lf 869299194305118384) (lf 1116987273641410604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587355) (lf 8486511200076538052698) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 1103509466953613406) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 136348770959466) (lf 1044946171204288582) (lf 11476983971)) (node (lf 57729259970569) (lf 8412634131997808754742) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526567) (lf 8254963720) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178821) (lf 792724797103849480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 828759097855049740) (lf 13221666949)) (node (lf 103915460010125) (lf 9150539909450900865052) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 16643981370) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007219) (lf 1103475378200330276) (lf 2007219) (lf 2007219))) (node (node (lf 663569) (lf 900819990092513334) (lf 101165404733462) (lf 663569)) (node (lf 136352328261814) (lf 1008918473160097832) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 116561923440716) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007229) (lf 138001461477438) (lf 2007229) (lf 2007229))) (node (node (lf 103914386186389) (lf 13690830859) (lf 101166210400294) (lf 103914386186389)) (node (lf 15235326147) (lf 9371864818334892130348) (lf 15235326147) (lf 15235326147)) (node (lf 17248821457) (lf 125359358771296) (lf 17248821457) (lf 17248821457)) (node (lf 3277083) (lf 936825693675814920) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 85769020833820) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1008906379203444790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738601) (lf 1130494775330652172) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457357) (lf 101166881308680) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155211) (lf 1035913685531148316) (lf 882786895388655636) (lf 1155211)) (node (lf 7449468967) (lf 9371972895929856196636) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 9371900858127027437632) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1130525563267301412) (lf 8523817079) (lf 8523817079))) (node (node (lf 945853788618653843) (lf 105562444922938) (lf 909834881834975254) (lf 945853788618653843)) (node (lf 1564735) (lf 14630469672) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 125358016593996) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 1130517868430622782) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080595991) (lf 119856096428122) (lf 8560172049193664806954) (lf 2080595991)) (node (lf 125907840311491) (lf 9150611975841031946284) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162274341) (lf 15435907174) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244331) (lf 84664140349448) (lf 3244331) (lf 3244331))) (node (node (lf 127005875298467) (lf 7527091322972686172188) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928551710733) (lf 900825483422728250) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564976683) (lf 134700106694676) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342685) (lf 107756837699592) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 6272559594774731063308) (lf 1138821)) (node (lf 58827831861283) (lf 1144000075715264540) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854109071898083468) (lf 1117004865827602490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 138000520839190) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 9329000488) (lf 747678906701889556) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 100059450884136) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 139650862661696) (lf 14832804037) (lf 14832804037)) (node (lf 25233924200) (lf 1130534359494672422) (lf 25233924200) (lf 25233924200))) (node (node (lf 1543675913) (lf 1008911876090232843) (lf 936849887898239002) (lf 1543675913)) (node (lf 1144019871287656606) (lf 7527091331768779194412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913153249393756454942) (lf 1026937270387376212) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 134706147213382) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207314882576) (lf 1144039659006836836) (lf 936859785516154954) (lf 10625756967207314882576)) (node (lf 12027736542807803314182) (lf 7822284278442500816950) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 137999849668616) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 747687700647411720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3416479) (lf 7453178237092054122508) (lf 872488965)) (node (lf 59926672416805) (lf 8265060165114212745244) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 123152416636986) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 138004682096662) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 981879286095626284) (lf 1044936278552674324) (lf 1695879)) (node (lf 105015777091751) (lf 126450682773544) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475966664) (lf 8486529204579442917448) (lf 136354475966664) (lf 136354475966664)) (node (lf 893021) (lf 1103489672657010736) (lf 893021) (lf 893021))) (node (node (lf 981870491076804746) (lf 1035937874518523976) (lf 8560081973902582349860) (lf 981870491076804746)) (node (lf 1153027620231119024) (lf 105564659515436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114587343) (lf 9371954915616207143002) (lf 17114587343) (lf 17114587343)) (node (lf 3162383) (lf 666609712007053320) (lf 3162383) (lf 3162383))) (node (node (lf 15235113123) (lf 17046757502) (lf 8560226109981379395658) (lf 15235113123)) (node (lf 128107132035269) (lf 8265096208204882935862) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166999206) (lf 134704133701640) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 91264163037192) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 909828289194442764) (lf 188423)) (node (lf 8707655931444491223180) (lf 981870487788011548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322191048) (lf 8412616123096857378880) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023603) (lf 134702523777060) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 954863185889493046) (lf 101166210138134) (lf 14027202705)) (node (lf 34638576115755) (lf 1117004865827602472) (lf 34638576115755) (lf 34638576115755)) (node (lf 120410684874907) (lf 8412697194487219961932) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445858999802391134396) (lf 138002266783818) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 121506572181645) (lf 1008922874092453972) (lf 909818389160575014) (lf 121506572181645)) (node (lf 55530236715075) (lf 116559775957036) (lf 55530236715075) (lf 55530236715075)) (node (lf 7181475939) (lf 126458870415456) (lf 7181475939) (lf 7181475939)) (node (lf 3522845) (lf 738671705165299720) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 1026920777712959542) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 1130500272888872972) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 936845484885409800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155085) (lf 10469212171) (lf 999880487445118996) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 1116978477548781596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 9371927879724791709760) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 1130534359360454692) (lf 8523800631) (lf 8523800631))) (node (node (lf 237589) (lf 119856096297018) (lf 114354578571286) (lf 237589)) (node (lf 34638576148527) (lf 15033172008) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 9371981929517390020684) (lf 6241755165) (lf 6241755165)) (node (lf 17249067257) (lf 1130534361105285182) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 1144034161180262490) (lf 882806693846089776) (lf 6375596055)) (node (lf 125908377215173) (lf 1144008871808679980) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568224772871192612) (lf 16643981418) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457325) (lf 12348211208) (lf 3457325) (lf 3457325))) (node (node (lf 126456052375686) (lf 8412535038512355262492) (lf 126456052375686) (lf 126456052375686)) (node (lf 114912724082885) (lf 1026926274868150330) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 1130494775867523092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 1071964470836232200) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 666609715362562060) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 8043645193033766928412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1026937269984591930) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 138001460477974) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 1138728) (lf 6494019607249497178132) (lf 253969)) (node (lf 169328146415636) (lf 981884780365135912) (lf 169328146415636) (lf 169328146415636)) (node (lf 1827027) (lf 8412634141893413404744) (lf 1827027) (lf 1827027)) (node (lf 17249018041) (lf 1130507971483648042) (lf 17249018041) (lf 17249018041))) (node (node (lf 32437539397651) (lf 12886007872) (lf 7674593222366639472676) (lf 32437539397651)) (node (lf 175926223028272) (lf 100067101294636) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 126458065109076) (lf 15101321435) (lf 15101321435)) (node (lf 3547567) (lf 1130525565817438282) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 15435874315) (lf 1071971072872398928) (lf 3422855203)) (node (lf 44535120453701) (lf 864791191127326774) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 138000520839176) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211583) (lf 855774093314916360) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 6493992581253686394892) (lf 2483134469)) (node (lf 11068532859376786243596) (lf 9150503880653881835548) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 125351439925306) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 1130500273828397082) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 7453367392674450538516) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 139646432919592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 126457259802696) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056413) (lf 1103492971191943216) (lf 2056413) (lf 2056413))) (node (node (lf 1946378253) (lf 1117002668079775816) (lf 8560226089090658467876) (lf 1946378253)) (node (lf 5033730115) (lf 9150485875051465343020) (lf 5033730115) (lf 5033730115)) (node (lf 6510338141) (lf 1035947768177016922) (lf 6510338141) (lf 6510338141)) (node (lf 3293455) (lf 747674506507681800) (lf 3293455) (lf 3293455))) (node (node (lf 6778298403) (lf 774704900767809564) (lf 6778298403) (lf 6778298403)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 138004279394312) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1044926379994693640) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 900805696441352220) (lf 7674755338759085572108) (lf 4899020805)) (node (lf 3288719403) (lf 8412724189696705167388) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 8043699256020504772672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 1103489671851704356) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 100062672109575) (lf 909820588183601174) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 1026937269984591912) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 9150566957436944203852) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69826975096895) (lf 134705745166440) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 990895282651873420) (lf 14227767307) (lf 8781559997477323096102) (lf 990895282651873420)) (node (lf 55531042054213) (lf 981879283881033772) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 136354475212896) (lf 15369789635) (lf 15369789635)) (node (lf 3211559) (lf 855765297221763080) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 126456051843126) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 134699570216972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473749) (lf 107764488110088) (lf 3473749) (lf 3473749)))) (node (node (node (lf 81000833945388945089052676) (lf 94560953106443) (lf 6493947549655459119124) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 9372062967922403770396) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 123158187999296) (lf 51132995625029) (lf 51132995625029)) (node (lf 2040055) (lf 138001058676774) (lf 2040055) (lf 2040055))) (node (node (lf 117108525670547) (lf 126453166161978) (lf 999910174259494934) (lf 117108525670547)) (node (lf 69823216672799) (lf 15301640232) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832853197) (lf 136353133035596) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 1103496271069052996) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 1035951068926492768) (lf 1044936280431722544) (lf 14966841503)) (node (lf 117111747289221) (lf 900819985864540214) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 134705744666728) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 111055640641544) (lf 3309873) (lf 3309873))) (node (node (lf 26940786663433) (lf 9371765730346996776988) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 1144019866924613690) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176132714901618730) (lf 1130507970007253012) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 127550328717320) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 1071967769371164680) (lf 548869)) (node (lf 57727112224777) (lf 981870486714007580) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 1144024264971190330) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 1130534358286712852) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479126669) (lf 109960223064104) (lf 6125057704176870785044) (lf 112710479126669)) (node (lf 1466419) (lf 1008900880973791272) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 9371972915721065496640) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023655) (lf 137999849930790) (lf 2023655) (lf 2023655))) (node (node (lf 116558232961156) (lf 1138746) (lf 6493992588950267789338) (lf 116558232961156)) (node (lf 106115691372703) (lf 1144040757645852712) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 119860995244116) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1103512763743715396) (lf 3219847) (lf 3219847))) (node (node (lf 237585) (lf 1144037459110920203) (lf 107764488126532) (lf 237585)) (node (lf 8412634141899923931268) (lf 1026920777309962294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 137998641561608) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506485) (lf 747682203089190920) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3473785) (lf 882782497342144524) (lf 1335435)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1008926169741606970) (lf 6375989319) (lf 6375989319)) (node (lf 16040902862) (lf 134703730999318) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187979) (lf 819749699509993516) (lf 7674638249566820237332) (lf 1187979)) (node (lf 65425170161687) (lf 1144014369366392872) (lf 65425170161687) (lf 65425170161687)) (node (lf 2040021) (lf 9150539933640156676168) (lf 2040021) (lf 2040021)) (node (lf 1007723) (lf 1103509463463952426) (lf 1007723) (lf 1007723))) (node (node (lf 85232590831888008332066826) (lf 918844284475113544) (lf 828755800930730020) (lf 85232590831888008332066826)) (node (lf 141300197744817) (lf 1008900880973905964) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202833862863) (lf 139652204838996) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 1103509466014089296) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1106026) (lf 8560199085085080240196) (lf 11476967587)) (node (lf 57729259986953) (lf 9371846809433940754486) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 134703328296968) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 1044925280483049480) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 7010528436916257636364) (lf 11074117765)) (node (lf 97318390243469) (lf 8486457122796149047324) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 868410) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 1130534358689366042) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 8560226080294565445652) (lf 3288473609)) (node (lf 136902151184567) (lf 13422362664) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 8265096220299510841420) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105533) (lf 1103509463866605616) (lf 2105533) (lf 2105533))) (node (node (lf 6241361941) (lf 112159515033676) (lf 828759099599880230) (lf 6241361941)) (node (lf 6644392003) (lf 918828889097732140) (lf 6644392003) (lf 6644392003)) (node (lf 15101321425) (lf 136354072559706) (lf 15101321425) (lf 15101321425)) (node (lf 3162395) (lf 882782497342062600) (lf 3162395) (lf 3162395))) (node (node (lf 6778363941) (lf 981870486713860124) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 119858981978166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 1103472078054785036) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260747) (lf 93463186325512) (lf 3260747) (lf 3260747)))) (node (node (node (lf 221195) (lf 954848892238331932) (lf 765693303332192276) (lf 221195)) (node (lf 4228243499) (lf 9371954881531346681884) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 8265096213702441074752) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 1103496268921569316) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1116992772206690358) (lf 127555697704982) (lf 14161191059)) (node (lf 12953559197) (lf 1008926169741606952) (lf 12953559197) (lf 12953559197)) (node (lf 6241869901) (lf 123158993305676) (lf 6241869901) (lf 6241869901)) (node (lf 140204310388927) (lf 138001460543550) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253975) (lf 1144030862041055243) (lf 101166478835754) (lf 253975)) (node (lf 117111478853827) (lf 9371954890327439704108) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 1144039658134257764) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 999880487445102600) (lf 3522857) (lf 3522857))) (node (node (lf 88859811084653856798556166) (lf 9371720694350722990108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 136351656640566) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084363) (lf 1044912087619141644) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440987) (lf 130854232637448) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 1071984262045827080) (lf 548899)) (node (lf 58826892337187) (lf 85769020981276) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707800064226900869260) (lf 1035940071326974010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 137999849668630) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 125353654517800) (lf 8560027921910960783380) (lf 112711552835717)) (node (lf 3959873587) (lf 11543085096) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 1116998268758081600) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161192) (lf 1130525563401519142) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3691241495) (lf 139647305891898) (lf 7453250302382673575962) (lf 3691241495)) (node (lf 105565935550622) (lf 16643981352) (lf 105565935550622) (lf 105565935550622)) (node (lf 1826911) (lf 123159530176596) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 138002668585030) (lf 3293443) (lf 3293443))) (node (node (lf 532497) (lf 15301640203) (lf 111063023042630) (lf 532497)) (node (lf 56630151028807) (lf 1116992771199549494) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003056068993060733092) (lf 134701180551176) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 84667093172232) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3219847) (lf 828747003226963980) (lf 1597603)) (node (lf 59926403964965) (lf 109961632350236) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966989007) (lf 1144034160575987770) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 138003608223766) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 918828891312324652) (lf 101165002440724) (lf 1302667)) (node (lf 11437512780695877238806) (lf 119852807700520) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101239497) (lf 1008916274808094792) (lf 15101239497) (lf 15101239497)) (node (lf 2056411) (lf 138001058758704) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 1008916276754251848) (lf 7010555471708161441828) (lf 120407060603027)) (node (lf 9445602264933595545776) (lf 1144008871808286764) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 1008926170412744794) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 1130531064717836382) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 16644104312) (lf 1071967769371164742) (lf 12013854883)) (node (lf 57729796874249) (lf 918834386655871030) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941351) (lf 16844898312) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 101166210138120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 1105931) (lf 8560081960708442816524) (lf 13221798021)) (node (lf 130303739076749) (lf 9371900838335818137628) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 17046683706) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 900819990360948790) (lf 909811792090447894) (lf 5436219409)) (node (lf 16644513974) (lf 1026932871938015272) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 9150539935839179931724) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 134703329247300) (lf 1941725) (lf 1941725))) (node (node (lf 103914386186381) (lf 13691347020) (lf 909828290939273254) (lf 103914386186381)) (node (lf 15235375299) (lf 8043735273822407524396) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 9150612004428334268512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326235) (lf 1071933684510195720) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565637) (lf 10469310492) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 123157516910646) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731139051561) (lf 1103475376589717516) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490125) (lf 855780690384781320) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1269899) (lf 85771235967004) (lf 81368558256148) (lf 1269899)) (node (lf 7449600047) (lf 1035913683316555804) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 8265123235300205346880) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1103509463061299236) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 109960491499578) (lf 936856480001851414) (lf 1220629)) (node (lf 35738356244535) (lf 1144034160575987752) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 9150611993433217990732) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 1130525565012131902) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112411) (lf 14630838362) (lf 1044928579018211370) (lf 4228112411)) (node (lf 125908377182403) (lf 9371972904725949218860) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422340206660) (lf 1144040757645885542) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3260715) (lf 90162369576968) (lf 3260715) (lf 3260715))) (node (node (lf 100066766635142) (lf 7822239228152575868956) (lf 100066766635142) (lf 100066766635142)) (node (lf 44535388872717) (lf 954868679756480570) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 137998641578004) (lf 61030076801099) (lf 61030076801099)) (node (lf 3162463) (lf 909834881834975240) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 828743704692031500) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 7379562406379015110684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1144026463994478650) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 16443179030) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 327687) (lf 7674593213570546450452) (lf 7527046280383705464964)) (node (lf 100067571941522) (lf 900819985864507432) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832803989) (lf 9372062987713613070400) (lf 14832803989) (lf 14832803989)) (node (lf 141303956300009) (lf 1103478677137915946) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 188425) (lf 1008911878976176192) (lf 1044936278955327514) (lf 188425)) (node (lf 139650796011678) (lf 8264961094718503436332) (lf 139650796011678) (lf 139650796011678)) (node (lf 105785658228184424664121374) (lf 125358553464916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3416479) (lf 138004682096710) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 126452897759334) (lf 1044946176573243466) (lf 1335331)) (node (lf 12027736546106405347334) (lf 8043645207327418089526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616135) (lf 134701583253512) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 765702099425329160) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 7674539165976971395084) (lf 2483101701)) (node (lf 59926403915789) (lf 8412634117704157593628) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 15033172026) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 1130493676758532122) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1071957876316946452) (lf 1695903)) (node (lf 135802505339063) (lf 7114014760) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 125357748158536) (lf 1794139) (lf 1794139)) (node (lf 208915397443676) (lf 1130511270421233712) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 981871590588432522) (lf 1035937874786959432) (lf 8781442902787499622436) (lf 981871590588432522)) (node (lf 1153027620096901296) (lf 9150449846254446313516) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114587295) (lf 1026940568922259546) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 76967290437640) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 17046683659) (lf 8781695128555888640080) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 8412670160794827784246) (lf 15638012101) (lf 15638012101)) (node (lf 1108013067185963174) (lf 138002668584968) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3227975) (lf 909818389160312840) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 819740903416971292) (lf 936849886958714892) (lf 319495)) (node (lf 8707709976289488486540) (lf 119857237147676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265082710607389065360) (lf 109964048269376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056419) (lf 138001058660388) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 981884783653765174) (lf 909818389160312854) (lf 1204243)) (node (lf 34638576115739) (lf 1144026463994478632) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 8486484170782192386124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 134704134553680) (lf 2089087) (lf 2089087))) (node (node (lf 846763051944411276) (lf 1035944471588290644) (lf 936839987327451174) (lf 846763051944411276)) (node (lf 55531042021443) (lf 9371900847131911159852) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 15033253984) (lf 6778806339) (lf 6778806339)) (node (lf 3178785) (lf 747678904554258440) (lf 3178785) (lf 3178785))) (node (node (lf 125355399856260) (lf 7527046286976412385308) (lf 125355399856260) (lf 125355399856260)) (node (lf 927853687049044106) (lf 125356540198966) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 134702523580428) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 1044931877552914440) (lf 3375445) (lf 3375445)))) (node (node (node (lf 42333143932933) (lf 10470121500) (lf 1044916484389912596) (lf 42333143932933)) (node (lf 11215841098488869093392) (lf 1144000075715657756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8412724209487914467392) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1130496976098770982) (lf 7986798647) (lf 7986798647))) (node (node (lf 5704491029) (lf 123154631229498) (lf 122052099489814) (lf 5704491029)) (node (lf 69823216705591) (lf 1117015860944044072) (lf 69823216705591) (lf 69823216705591)) (node (lf 105180088500219139439820828) (lf 13691076684) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249067233) (lf 134703328313412) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 101166881488944) (lf 6375858207)) (node (lf 117111478853765) (lf 136350985551916) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134568226422339960868) (lf 17046683754) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3178801) (lf 104457765568520) (lf 3178801) (lf 3178801))) (node (node (lf 26940786663461) (lf 819740901202378780) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 105560230330426) (lf 130306155323595) (lf 130306155323595)) (node (lf 109412288176133265261609034) (lf 1103478675661520916) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 111055641034760) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 7453151215494289850380) (lf 1204359)) (node (lf 94569476931722) (lf 8265006121918684200988) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 116555346772026) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 134703328296982) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647179) (lf 136348502523944) (lf 828755799856988180) (lf 647179)) (node (lf 20669825044) (lf 1026920777309929512) (lf 20669825044) (lf 20669825044)) (node (lf 2023647) (lf 112163608428616) (lf 2023647) (lf 2023647)) (node (lf 16712016057) (lf 138000118366250) (lf 16712016057) (lf 16712016057))) (node (node (lf 50029725442067) (lf 12885426187) (lf 8191102056431446442020) (lf 50029725442067)) (node (lf 106115691421881) (lf 9150404810258172526636) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862875) (lf 9371981933915436531796) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 1103509465611436106) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 15436177510) (lf 1044957171689521246) (lf 2886000675)) (node (lf 57729259987013) (lf 105565330604086) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 16443179016) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 90164651393032) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 828752500785184780) (lf 4630618117)) (node (lf 97318390292645) (lf 9371864809538799108124) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 15301640250) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 138001058578458) (lf 811059) (lf 811059))) (node (node (lf 139277) (lf 94567328989228) (lf 7674728321559367811092) (lf 139277)) (node (lf 1107989974287311026) (lf 954868679756480552) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909905995) (lf 13422641224) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056381) (lf 1130514568956166192) (lf 2056381) (lf 2056381))) (node (node (lf 6241361947) (lf 954875280517398604) (lf 8781695104366632828964) (lf 6241361947)) (node (lf 5033746499) (lf 7822338316140471222316) (lf 5033746499) (lf 5033746499)) (node (lf 6510338129) (lf 126458467762266) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 765688905285599240) (lf 3326223) (lf 3326223))) (node (node (lf 3020234789) (lf 819740897712603164) (lf 3020234789) (lf 3020234789)) (node (lf 50032947060803) (lf 8265123229802647207990) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 134706147213320) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457353) (lf 1071947978161569800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899282953) (lf 900805696709787676) (lf 8191264172823892541452) (lf 4899282953)) (node (lf 3288719399) (lf 8486511165991677591580) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229187940496) (lf 8265060184905422045248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 134701180829732) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 100062672109579) (lf 909823886718533654) (lf 3422773267)) (node (lf 11585104751532957909018) (lf 116555346772008) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 9371927886321861476428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69826438225983) (lf 127555697860712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414155484147122316) (lf 14228217940) (lf 8560226090190170095654) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 119858310889516) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 139653010145376) (lf 15369789603) (lf 15369789603)) (node (lf 3227943) (lf 882786895388639240) (lf 3227943) (lf 3227943))) (node (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 9371981917422762115126) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 137998105100300) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490133) (lf 12348604424) (lf 3490133) (lf 3490133)))) (node (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 828747003763834900) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 819749693805658152) (lf 105564995944592) (lf 105564995944592)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 1130507971215212582) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 9060565050) (lf 1044946171204288534) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 1117018059967332392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 139651667968076) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 1130517868833275972) (lf 17248821441) (lf 17248821441))) (node (node (lf 253981) (lf 15033491552) (lf 8781695110963702595632) (lf 253981)) (node (lf 125907840311429) (lf 918834384642457654) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497681093) (lf 134699569741832) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375413) (lf 114354578178056) (lf 3375413) (lf 3375413))) (node (node (lf 57727649128487) (lf 864776894657544220) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 1008916274136809530) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 134700107087892) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 130849266253832) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548871) (lf 3506533) (lf 999913472794427400) (lf 548871)) (node (lf 57727649128457) (lf 1008892084880883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 981896874993221690) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 137999044263958) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552868493) (lf 112159246352424) (lf 6493992585651732906004) (lf 112711552868493)) (node (lf 450611) (lf 1026915279751708712) (lf 450611) (lf 450611)) (node (lf 12544200348022960848916) (lf 1035933474525855808) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 1130514568285077542) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 136348502523962) (lf 828753601236353050) (lf 954848892909928580)) (node (lf 140200686117047) (lf 868392) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 1130534361507938372) (lf 3227907) (lf 3227907))) (node (node (lf 532509) (lf 1144037459983581280) (lf 909834889216999492) (lf 532509)) (node (lf 8412670170696942895236) (lf 1035927976698921014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 16441851912) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 765696601867108360) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3506553) (lf 909804095509020684) (lf 1597579)) (node (lf 26941055131685) (lf 9150449837458353291292) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1035947767908483130) (lf 7449731143) (lf 7449731143)) (node (lf 17047609550) (lf 138002265882646) (lf 17047609550) (lf 17047609550))) (node (node (lf 1187975) (lf 94567328596012) (lf 8560081965106489327636) (lf 1187975)) (node (lf 65424633159703) (lf 105557411708968) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 8265123239698251857992) (lf 1843401) (lf 1843401)) (node (lf 1007707) (lf 1130531061228175402) (lf 1007707) (lf 1007707))) (node (node (lf 85232590957989897477251082) (lf 954873081225707592) (lf 7674611236765148987428) (lf 85232590957989897477251082)) (node (lf 106115557171377) (lf 94565114003500) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862815) (lf 9372062998708729348180) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326217) (lf 1103512764549021776) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 868363) (lf 8560226106682844512324) (lf 12013838499)) (node (lf 57729796874309) (lf 8043699250522946633782) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726957799) (lf 138001863180296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522881) (lf 1071946878649925640) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 85770966892555) (lf 7453250294686092181516) (lf 13221601413)) (node (lf 130304007577765) (lf 954848890023739420) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502259728) (lf 136347495776314) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 1103473179177041956) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 1144008871808172043) (lf 8560289130689348747284) (lf 5435957257)) (node (lf 12886417590) (lf 954875276826345512) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357961242) (lf 8412670172889455689804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007277) (lf 1103512762401538096) (lf 2007277) (lf 2007277))) (node (node (lf 10478164980977407000588) (lf 13690830855) (lf 792724798580326438) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 112161729380396) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 139652607492186) (lf 17248821471) (lf 17248821471)) (node (lf 3195163) (lf 76970511663112) (lf 3195163) (lf 3195163))) (node (node (lf 6778298373) (lf 1008892084880736284) (lf 6778298373) (lf 6778298373)) (node (lf 99740291179273090748661770) (lf 9371927874227233570870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273269289) (lf 1130493675819008012) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293515) (lf 909820588183601160) (lf 3293515) (lf 3293515)))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 792714901499068436) (lf 352267)) (node (lf 7449468971) (lf 1026906484061798428) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 116561118134336) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 1130517866685792292) (lf 2007253) (lf 2007253))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 909831583300042774) (lf 12013756563)) (node (lf 12684992669) (lf 1035947767908483112) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 9371954907919625748556) (lf 6241869853) (lf 6241869853)) (node (lf 140203773386943) (lf 1130514569895690302) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 516127) (lf 1008926169741606923) (lf 909828291207708714) (lf 516127)) (node (lf 125907571876035) (lf 1026915280154820652) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430971973) (lf 136354743648356) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162411) (lf 1044916484389896200) (lf 3162411) (lf 3162411))) (node (node (lf 88859811120685952419553286) (lf 819740897981153308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710789) (lf 139650191573046) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084331) (lf 1103512759985618956) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 104458302767112) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 666609712141336588) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 10469457948) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 112157300195386) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 138000118136854) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 126452897726504) (lf 6494001592850987663380) (lf 112711552966797)) (node (lf 3959840787) (lf 1116987273641295912) (lf 3959840787) (lf 3959840787)) (node (lf 121510330785989) (lf 1144019866924957760) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307161192) (lf 1103509463195516966) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10256632915856606773254) (lf 900825487650652224) (lf 7674611231267590848538) (lf 10256632915856606773254)) (node (lf 139650863194294) (lf 17046683688) (lf 139650863194294) (lf 139650863194294)) (node (lf 69825498701915) (lf 9150593983432754987092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 138003608223814) (lf 3318163) (lf 3318163))) (node (node (lf 794641) (lf 15301959780) (lf 114361557975110) (lf 794641)) (node (lf 12027628456416746422278) (lf 1144014369366425654) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003074083391570215076) (lf 137999715434504) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 909811792090447880) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7010456379322219577356) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 7822338307344378200092) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040730831) (lf 1026943867054456890) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 134705744510998) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 954857688331354156) (lf 936849887495585812) (lf 1695883)) (node (lf 105015777091763) (lf 123151745237032) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950549) (lf 123158724870216) (lf 16711950549) (lf 16711950549)) (node (lf 1007725) (lf 1103486374122078256) (lf 1007725) (lf 1007725))) (node (node (lf 711654513434574986) (lf 1008916277022687304) (lf 792723699068698660) (lf 711654513434574986)) (node (lf 1153027620231151800) (lf 8043645201829859950636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202699612367) (lf 123159932829786) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293453) (lf 1130534363252768862) (lf 3293453) (lf 3293453))) (node (node (lf 15235080355) (lf 16643981323) (lf 1044949469739221062) (lf 15235080355)) (node (lf 12101532530700077006856) (lf 112162400469046) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1108016365787996386) (lf 134703730999304) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3227973) (lf 855775192826560520) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 136348770959367) (lf 882806691430170636) (lf 1105927)) (node (lf 6936768500368374268044) (lf 8265123215508996046876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724066449) (lf 1144050653250650170) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 792723697592205334) (lf 11879456909)) (node (lf 136352328261814) (lf 112157300195368) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 9371900864724097204300) (lf 122610245066907) (lf 122610245066907)) (node (lf 1941693) (lf 16443179078) (lf 1941693) (lf 1941693))) (node (node (lf 121506572230797) (lf 981901273039798283) (lf 1044936279760633894) (lf 121506572230797)) (node (lf 1017928978064244931) (lf 8412670155297269645356) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 9371972933313251541088) (lf 1859683) (lf 1859683)) (node (lf 3473693) (lf 81365337014280) (lf 3473693) (lf 3473693))) (node (node (lf 94569074278532) (lf 1116978477548240924) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 9371954895824997842998) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500509225) (lf 1130496974353940492) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 96761721257992) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1400971) (lf 10469212167) (lf 909808493555531796) (lf 1400971)) (node (lf 1450033) (lf 126454307012636) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 119859653066816) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 1044925281758674980) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329107) (lf 116557292929082) (lf 1044942872669356054) (lf 1946329107)) (node (lf 69823350956091) (lf 1026943867054456872) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 9371972922318135263308) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1103509464806129726) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375596059) (lf 14630871130) (lf 1071950177185087530) (lf 6375596059)) (node (lf 117111747322053) (lf 126455380754476) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134568226422340206628) (lf 136354877866086) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309867) (lf 91262015422472) (lf 3309867) (lf 3309867))) (node (node (lf 126455045701766) (lf 8043600157037493141532) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 981890277923356730) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076801067) (lf 1130488178797658132) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211615) (lf 936856480001851400) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7010429357724455305228) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 7527136358968959959068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 981901273039798330) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 16845832214) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980976582794) (lf 1105960) (lf 8191102047635353419796) (lf 7527046286980976582794)) (node (lf 20669939748) (lf 918834384642424872) (lf 20669939748) (lf 20669939748)) (node (lf 14295802005) (lf 7822338331533634011208) (lf 14295802005) (lf 14295802005)) (node (lf 136905775456441) (lf 1130500274902138922) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 172041) (lf 1026926277485690944) (lf 6494001601647080685604) (lf 172041)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 12913288357932668928030) (lf 9150611997831264501844) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3449251) (lf 1103496271471706186) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 126453166194790) (lf 999913478834339920) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 8265006136212335362102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616103) (lf 138000118136840) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506491) (lf 792723697592205320) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 8191048000041778364428) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 918820093004709916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071978771065200842) (lf 1117015860944044090) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1007699) (lf 1130494776270176282) (lf 1007699) (lf 1007699))) (node (node (lf 927828394321723526) (lf 1008900883859898412) (lf 855765297758978068) (lf 927828394321723526)) (node (lf 135802102669479) (lf 475176) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 9150611991234194735176) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105595) (lf 134701986136112) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 13422878792) (lf 936849888569327652) (lf 1286173)) (node (lf 1597507) (lf 9371810775139363586092) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161129118) (lf 125358956118106) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244303) (lf 693631310173929480) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 17046790270) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 954863183674900534) (lf 15638077641) (lf 15638077641)) (node (lf 1108016365787996326) (lf 138003608223752) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260743) (lf 936839987327189000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 85771235573788) (lf 1044936278015803404) (lf 581639)) (node (lf 8707709974640019669132) (lf 9150566931048665137180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 941365585509941392) (lf 9371846814931498893376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056403) (lf 1103486373316771876) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1008906381418037302) (lf 936839987327189014) (lf 1543675923)) (node (lf 34638576050203) (lf 981901273039798312) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 981896876067078220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69826975227999) (lf 138002669437008) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 990878240020267148) (lf 116557561544788) (lf 1044926379994955814) (lf 990878240020267148)) (node (lf 46734412161093) (lf 8265123224305089069100) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1117015860944126048) (lf 7181492323) (lf 7181492323)) (node (lf 3178789) (lf 792714901499052040) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 9371972910223507357750) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835899593) (lf 1103486371706159116) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391829) (lf 1071953475719790600) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 6051225691885624573972) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 136349911810076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 8486511185782886891584) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1103478676869480486) (lf 17114800375) (lf 17114800375))) (node (node (lf 696341) (lf 125353654517818) (lf 127550328717334) (lf 696341)) (node (lf 69823216705583) (lf 1144037459110920232) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305051) (lf 1117004865827848268) (lf 15101305051) (lf 15101305051)) (node (lf 17249067201) (lf 138001863196740) (lf 17249067201) (lf 17249067201))) (node (node (lf 12819095707) (lf 1144034161448697946) (lf 909828291610361904) (lf 12819095707)) (node (lf 125907571875973) (lf 139649520484396) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132963) (lf 1144050653250650218) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211569) (lf 107756703105032) (lf 3211569) (lf 3211569))) (node (node (lf 22542605918217) (lf 100066027552796) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 12885426234) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609002) (lf 134702523645972) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 114354578571272) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 7674512144379207122956) (lf 1335431)) (node (lf 11544125578) (lf 8412580074508629049372) (lf 11544125578) (lf 11544125578)) (node (lf 5302214727) (lf 14227767354) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 138001863180310) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253959) (lf 136348770959400) (lf 8560054943508725055508) (lf 253959)) (node (lf 1499191) (lf 1035927976698888232) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 9150503904843137646664) (lf 16510599378) (lf 16510599378)) (node (lf 9445854497302812360888) (lf 1130514568553513002) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 12886040640) (lf 8560036937906308562980) (lf 50031738724379)) (node (lf 106115691421873) (lf 9371765739143089799212) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321423) (lf 14227947604) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 1103512764146368586) (lf 3178761) (lf 3178761))) (node (node (lf 3422904355) (lf 1117019160485757030) (lf 1071984267011932264) (lf 3422904355)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 16845832200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277119) (lf 909817289648668680) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 8560027917512914272268) (lf 2483200005)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 1144039658134208570) (lf 53331750363153) (lf 53331750363153)) (node (lf 679987) (lf 1130507970409906202) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 11543830572) (lf 936830091722801172) (lf 3288473613)) (node (lf 1107986675685277862) (lf 1008911876090232872) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909905947) (lf 136352864600136) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105589) (lf 1103496269726875696) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 981896878281670732) (lf 828755801064947750) (lf 15944730714125)) (node (lf 5570617411) (lf 8043699245025388494892) (lf 5570617411) (lf 5570617411)) (node (lf 6510321745) (lf 9371981937213971415130) (lf 6510321745) (lf 6510321745)) (node (lf 3227927) (lf 792710503452475400) (lf 3227927) (lf 3227927))) (node (node (lf 55528357437477) (lf 864776894657396764) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 8412697182392592056374) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498697) (lf 138004682096648) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490121) (lf 792726996127137800) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760605864921497911300) (lf 954848888546885639) (lf 693635708220522516) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 1008892085552283676) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 112163071557696) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 137999715713060) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 100064887128118) (lf 104465953177622) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 14227767336) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 8412724216084984234060) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 1103489673596534846) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 990895282651824268) (lf 1117009264881107028) (lf 8781695105466144456742) (lf 990895282651824268)) (node (lf 55531042021381) (lf 9371927868729675431980) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 9372063005305799114848) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 81368558239752) (lf 3260711) (lf 3260711))) (node (node (lf 56628540137507) (lf 8486276978811053899804) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 12214681654) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 1130517865075179532) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539285) (lf 111063023042568) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81000834017453136398098442) (lf 9328607272) (lf 7010456383720266088468) (lf 81000834017453136398098442)) (node (lf 12886352044) (lf 94561892663336) (lf 12886352044) (lf 12886352044)) (node (lf 51132995510293) (lf 9371954901322555981888) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 1103489671985922086) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 9329000506) (lf 1071967769371164694) (lf 85771907383428)) (node (lf 96114251527134608856825886) (lf 1144039658134208552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305045) (lf 8265123246295321624660) (lf 15101305045) (lf 15101305045)) (node (lf 1157564758855778496) (lf 1103503967650562116) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 532511) (lf 15033171979) (lf 882809992917844030) (lf 532511)) (node (lf 125908377182341) (lf 954863182198292534) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 137998104625160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391797) (lf 122052099096584) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 900805692213379100) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 1026930672914726970) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742821) (lf 1130517865612050452) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 936859778536783880) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 1044949469739221000) (lf 286739)) (node (lf 10920940892388331913224) (lf 1026906483658801180) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8707854109071898132676) (lf 1008918473160097850) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 134701180551190) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 116557292929064) (lf 7231862348601457147924) (lf 95118293049477)) (node (lf 483379) (lf 1035922479140667432) (lf 483379) (lf 483379)) (node (lf 1531274456545656852) (lf 126456722931776) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2023607) (lf 1103496269055787046) (lf 2023607) (lf 2023607))) (node (node (lf 116558702747780) (lf 136348770959418) (lf 747682205236772890) (lf 116558702747780)) (node (lf 140200686117023) (lf 136347495776296) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832738461) (lf 8412724220483030745172) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 138002265882694) (lf 3252619) (lf 3252619))) (node (node (lf 794653) (lf 1035953267949748324) (lf 936856486981271620) (lf 794653)) (node (lf 8412670172895966150788) (lf 100062672142390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229124) (lf 16844505096) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 101165404733448) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3539321) (lf 936825693675896844) (lf 1335443)) (node (lf 26941055131661) (lf 9371810766343270563868) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 119853881704506) (lf 7449862223) (lf 7449862223)) (node (lf 139654017630414) (lf 134704133701654) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1302673) (lf 864785690750451723) (lf 855785094202769428) (lf 1302673)) (node (lf 11437512784544503578662) (lf 112155286781992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040033) (lf 119860189937736) (lf 2040033) (lf 2040033)) (node (lf 1007675) (lf 1130534359763107882) (lf 1007675) (lf 1007675))) (node (node (lf 85232590957989897410068490) (lf 954873081494143048) (lf 8560054952304818077732) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 11543199788) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 8412724223781565628506) (lf 14967070927) (lf 14967070927)) (node (lf 3178765) (lf 1130534362313244752) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 1138794) (lf 8781695121958818873412) (lf 15235063971)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 16442245128) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 765703198936973320) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 8560054939110678544396) (lf 11074183301)) (node (lf 130304007577741) (lf 116558702215196) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 139646433312826) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 1130494776941264932) (lf 2007251) (lf 2007251))) (node (node (lf 401425) (lf 100064886734902) (lf 765696601867108374) (lf 401425)) (node (lf 136352328261814) (lf 981896874993221672) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 954875278302806092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007261) (lf 1130534360165761072) (lf 2007261) (lf 2007261))) (node (node (lf 86322065875085) (lf 13691314252) (lf 8560081975002093977638) (lf 86322065875085)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 1026943867457142880) (lf 15101305041) (lf 15101305041)) (node (lf 3244315) (lf 909804095508938760) (lf 3244315) (lf 3244315))) (node (node (lf 88255274378863047984037892) (lf 1026906483658653724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 8412724203990356328502) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500738633) (lf 1103473177566429196) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342667) (lf 1044928579017981960) (lf 3342667) (lf 3342667)))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 101165002047508) (lf 614411)) (node (lf 4228243495) (lf 125354795368476) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 1103503965503078436) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 105557411708939) (lf 107756837699606) (lf 14161240211)) (node (lf 105565801250972) (lf 119853881704488) (lf 105565801250972) (lf 105565801250972)) (node (lf 6510321749) (lf 1026932872340865100) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 1103496270666399806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 778271) (lf 1008926172627337306) (lf 1044936280029069354) (lf 778271)) (node (lf 117111747289283) (lf 125355869110316) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 139653278580836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195179) (lf 1071938082556772360) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 7084369465202851627036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 9372062982216054931510) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930565173291) (lf 1130534357749841932) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539291) (lf 909831583300042760) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 6051198665889813790732) (lf 1106053)) (node (lf 58827831894059) (lf 1116978477548388380) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 13690830906) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307430383788) (lf 134701985955862) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6346382602072256233604) (lf 126453166161960) (lf 7010510426915794632724) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 1144008871808172072) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 136352327729216) (lf 117112149942421) (lf 117112149942421)) (node (lf 25233924214) (lf 1103512761730449446) (lf 25233924214) (lf 25233924214))) (node (node (lf 188437) (lf 1008911876090232839) (lf 8191120065332397817882) (lf 188437)) (node (lf 139650863194270) (lf 819749694074175532) (lf 139650863194270) (lf 139650863194270)) (node (lf 69825364451407) (lf 9371954912317672259668) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326211) (lf 134705744511046) (lf 3326211) (lf 3326211))) (node (node (lf 794689) (lf 1117018061242564708) (lf 127555697705030) (lf 794689)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 134701314785288) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 936833390257324040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3391869) (lf 693631313126834188) (lf 1089541)) (node (lf 26941055082509) (lf 8043699236229295472668) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1035951066443415610) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 134706147213334) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 981879282806915079) (lf 999900282278887444) (lf 1302663)) (node (lf 101717107957927) (lf 125351036928040) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950537) (lf 9371954905720602493000) (lf 16711950537) (lf 16711950537)) (node (lf 1007709) (lf 1130507971886301232) (lf 1007709) (lf 1007709))) (node (node (lf 981871590655615114) (lf 1026930675263766600) (lf 7453277329477995986980) (lf 981871590655615114)) (node (lf 1153027620231151792) (lf 864785693569187884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202699612319) (lf 9150593986731289870426) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326221) (lf 1103512766159634536) (lf 3326221) (lf 3326221))) (node (node (lf 12013887651) (lf 16644137080) (lf 1071984262045827142) (lf 12013887651)) (node (lf 14027399365) (lf 8043735279319965663286) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 138002265882632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 882796790993436680) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 85771235426332) (lf 101164465569804) (lf 73735)) (node (lf 8707709976289488486564) (lf 8412697168098940895260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556881) (lf 8265042170506912530496) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 909817289648668694) (lf 14026940557)) (node (lf 16644571321) (lf 13690830888) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 8265123241897275113548) (lf 122610245001371) (lf 122610245001371)) (node (lf 1810621) (lf 16845832262) (lf 1810621) (lf 1810621))) (node (node (lf 103914386137229) (lf 981901276328181844) (lf 1071957877524906022) (lf 103914386137229)) (node (lf 1613893) (lf 954857686116761644) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 1035951066711900256) (lf 6913040483) (lf 6913040483)) (node (lf 3490077) (lf 693635708220506120) (lf 3490077) (lf 3490077))) (node (node (lf 125355869642914) (lf 6715389547731715719196) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300482) (lf 8486529194683838267446) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835916005) (lf 1103478675124649996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 909823886718533640) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1663115) (lf 10470088732) (lf 936830091722407956) (lf 1663115)) (node (lf 35737416605737) (lf 10469851164) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 9150566950839874437184) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 1103512761596231716) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704425491) (lf 119852807700491) (lf 111055641034774) (lf 5704425491)) (node (lf 69823350956087) (lf 123152416636968) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 126457528238156) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 1130531062570352702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 8560226092389193351210) (lf 4228112407)) (node (lf 125907840344261) (lf 11543593004) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 139653412798566) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391789) (lf 96760244649992) (lf 3391789) (lf 3391789))) (node (node (lf 1035927981061849222) (lf 8264961085922410414108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114897932) (lf 1008911876090232890) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076604459) (lf 1103473178103300116) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 1044942872669356040) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 7231790286609372577804) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 7822284264148849655836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 1008922871206674490) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 134702925594646) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 327691) (lf 8560036929110215540756) (lf 7527046286980775231620)) (node (lf 20669939732) (lf 954863182198259752) (lf 20669939732) (lf 20669939732)) (node (lf 9003002017000365523092) (lf 8265060189303468556360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 138001058709546) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 1035933476740448320) (lf 828753601907441700) (lf 1269787)) (node (lf 4362592305) (lf 819749697295401004) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357382577569822) (lf 9371972926716181774420) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3514795) (lf 1130517869235929162) (lf 3514795) (lf 3514795))) (node (node (lf 2885984291) (lf 15436144742) (lf 1044949475108126800) (lf 2885984291)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 134701985955848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522875) (lf 101166075904008) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 8781343810401557757964) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 112160655638556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712209) (lf 1144037459110920250) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 1130496975293464602) (lf 1007667) (lf 1007667))) (node (node (lf 1187857) (lf 1026915282100977708) (lf 882786895523250196) (lf 1187857)) (node (lf 855785096552530086) (lf 136347495383080) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52233044189211) (lf 9371972920119112007752) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056429) (lf 138000521019440) (lf 2056429) (lf 2056429))) (node (node (lf 1946378261) (lf 13422911560) (lf 1044936279626416164) (lf 1946378261)) (node (lf 4765294659) (lf 109962706092076) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 738667307118723080) (lf 3260687) (lf 3260687))) (node (node (lf 2751766563) (lf 1144050653854679160) (lf 2751766563) (lf 2751766563)) (node (lf 127557309112516) (lf 116560447045686) (lf 127557309112516) (lf 127557309112516)) (node (lf 1108016365720846502) (lf 134705744510984) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293511) (lf 999890383049900040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 864776899690758172) (lf 7453340366678639755276) (lf 1368199)) (node (lf 8707709976289488437388) (lf 9371927859933582409756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322190992) (lf 7822338327135587500096) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 1130507971080994852) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 1026920779927552054) (lf 999890383049900054) (lf 1812111379)) (node (lf 32439015923739) (lf 1008922871206674472) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 119860458373196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227967) (lf 138003608961118) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 990895282651873428) (lf 14228185172) (lf 1071947978161831974) (lf 990895282651873428)) (node (lf 55530505183301) (lf 8486484153190006341676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 1144037459111002208) (lf 15504023779) (lf 15504023779)) (node (lf 3162407) (lf 101165002031112) (lf 3162407) (lf 3162407))) (node (node (lf 125355869642884) (lf 8043555121041219354652) (lf 125355869642884) (lf 125355869642884)) (node (lf 981896882577490058) (lf 1035927976967716918) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129425608) (lf 1130507969470382092) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 104465953177608) (lf 3424597) (lf 3424597)))) (node (node (node (lf 80999653353768227677749252) (lf 1144000076588236828) (lf 6272586620770541846548) (lf 80999653353768227677749252)) (node (lf 11215908654132681310224) (lf 139648446742556) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 1008911876761583680) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 126452897726522) (lf 936859778536783894) (lf 5704491029)) (node (lf 69823216672815) (lf 1035953265466703912) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853205) (lf 1144026463994724428) (lf 14832853205) (lf 14832853205)) (node (lf 17249018081) (lf 1103492972534120516) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579355) (lf 1035951068658057312) (lf 936849889374634032) (lf 14966579355)) (node (lf 125908377247941) (lf 864791188308705334) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 139654620758136) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244337) (lf 4697800712) (lf 3244337) (lf 3244337))) (node (node (lf 57727112241189) (lf 9150404801462079504412) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1116998268757737530) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 138001058529300) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 122052099489800) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 693631310174011404) (lf 1597575)) (node (lf 94569476931722) (lf 8486367050803601473564) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 1117009263874179130) (lf 6375989323) (lf 6375989323)) (node (lf 139654017630414) (lf 16442245142) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 385055) (lf 139646432772107) (lf 828759098391920660) (lf 385055)) (node (lf 30239992635415) (lf 100062672109608) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843413) (lf 8265096218100487585864) (lf 1843413) (lf 1843413)) (node (lf 2056315) (lf 1130517867088445482) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 1116998268757737479) (lf 8781397866791225835556) (lf 50031738740763)) (node (lf 106115691389105) (lf 864785690750566444) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 1144030862041235540) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 1130534361910591562) (lf 3211529) (lf 3211529))) (node (node (lf 6644129827) (lf 1117019160754192486) (lf 936856480001867844) (lf 6644129827)) (node (lf 57729796874311) (lf 8412616117599299239990) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 134702925594632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 936838887815544840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 747674508655378444) (lf 4630814725)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 126450951569466) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13651140118577370775602) (lf 137999044624410) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5435957261) (lf 11543085067) (lf 1044916484390305812) (lf 5435957261)) (node (lf 1107989974287311014) (lf 12885426216) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232909840411) (lf 139651399532616) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 1130517867491098672) (lf 2105581) (lf 2105581))) (node (node (lf 51129237069845) (lf 1008918476045942860) (lf 765703200816054310) (lf 51129237069845)) (node (lf 6644359235) (lf 8265060173910305767468) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457348688) (lf 14630600794) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277079) (lf 101164465094664) (lf 3277079) (lf 3277079))) (node (node (lf 2751766533) (lf 918820090991149084) (lf 2751766533) (lf 2751766533)) (node (lf 58829979639883) (lf 8486484158687564480566) (lf 58829979639883) (lf 58829979639883)) (node (lf 57731273498665) (lf 134699569823756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162443) (lf 855777391849848840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 954848891969896476) (lf 738671705165316116) (lf 1138699)) (node (lf 7449485359) (lf 123155772080156) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1103492970386636836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 12214919222) (lf 12348604438) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1117009263874179112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 8486511192379956658252) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902529086) (lf 1130511271360757822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 1144030862041055239) (lf 828759099868315690) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 126459138850916) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 909808493555515400) (lf 3309863) (lf 3309863))) (node (node (lf 56628540203047) (lf 774704904928591900) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140427) (lf 1116992771199942710) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080093896) (lf 1130525561656688652) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359067) (lf 114361557975048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 86321394720901) (lf 105557411561483) (lf 693635711173345300) (lf 86321394720901)) (node (lf 11879678096) (lf 918828887084204072) (lf 11879678096) (lf 11879678096)) (node (lf 1531274456545771588) (lf 125357211287616) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2089207) (lf 1130511269750145062) (lf 2089207) (lf 2089207))) (node (node (lf 954848892909928580) (lf 1105978) (lf 1044949469739221014) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 126450951569448) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305037) (lf 8412697198885266473044) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 1130525565414785092) (lf 3187075) (lf 3187075))) (node (node (lf 794655) (lf 15033524320) (lf 104465953243198) (lf 794655)) (node (lf 8412670172896167502018) (lf 981884780365168694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132933) (lf 134700106678280) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 127550328324104) (lf 3424565) (lf 3424565))) (node (node (lf 26940786647049) (lf 918820090991296540) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 109958276907066) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742797) (lf 1103509461987557396) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 999910174259494920) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p37425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172955c0a1071e1cd4954c8190f654a9e3af87f30f6d4a9602980551d054a8e032825f0d564a8c20d8d691a76310410682730ee61bfc398875701424a7c08f8e34a5473a24785929f084a1d7c38687b707254a860c98220a53f066c0f1529d8b364912930c0690d56498294ac20d1881491619d83949d57009c1104e4b80a6078492a819304423a52543c6a916da2dbc3098b748e13491c3848a8725313746582820d15692c2694a841b1b652a264158774950f49ec93180570d761ae435586a905620c3418981eb062a02ac059815f02f205d40158193034205641ec8a87151238e46e88e4f1d2a3b0475d8139097e08a44eb4a8980a22a245848eab044a089c6e24b0980a239849228b0895131aec35c81590d5637347258e371d3a3a841178139097e275a543c0ab24c62a24706470980ae1c240d08a8725314a6e40c8734a53338540898d9ca52f028439a87070e7a043294ac25f0e264a4e050873904ea1de63868778a507000c1c74ab180c6019471b47138196030c6d947098d761ad435492830e12015c948871303d60ac455852919c12044c6c647138e26394e70881131b311c4e923806925161c24389817902be015c1128a87018e09940328e530ee61bfc3988e151dae014421380a09ca709941394a9f80ae2a1e15881ea8e27015c0f582b11d2d1c2635d86b700d24a2c12792470d560054013802b24d21c4c72980a70166057c0bc8093011e0f641ed8135150e009c934819300ca099454f80510e12491471c8ec11d76036421384bf0bde0f1c9378122a51f203c3a4524583fe08946d78eab84ca019421085ef042a1d9c3818733018e0282384ce4f1c6639a473080d9018e1c22729c6a906260ac47298ab19d5607fc6ce4a9f8d761adc945824f0d522a2418982b11c292a26013926900561aac059817907b238447048e051c4a38ac11285ef097e2d62543d28f1c191c4e35d86b700d24a2c12792470e260ac40f488af160a3a5c354820d1572184c55848af8d522a245478613150d1c4e01392690056005435d86b700d24a2c12781d90d561aa4174830d248a0c4c18a8093011e02cc0af817907b604d41ec87131c2238347158e091c0a389412f8065018e109c25f8225115e494a389c6bb0d6e093c028928f161217bc3898a9e961309940328ebb1cc23c6411280c7084e494a389c6ab0d521a7c2f78a8915662b9c584828b0ce20a9c3c487130f220b6c25f8e69044a3b02947ce951c6e3a8474e80c704be018c06c8709884e12fc384528d849e4a2e0d48220a5131aa418f82b1061948169028270a50f096c02986a90142494c39a83150e0e0c343ad829d03c14a1618a829d06194a0e189830f05620cca933d2670ead4a06138920503c149fe4148756a4fb20ac3a2527b8d761adc93cc25324ef095c939c06d034608828f3c3db0d561aa41fb83f51e263c147938055082e0cdc1cc92731e5a10bc29a853723cd49d641487aea4e7105c02a816d01421cd4938c7070f660e323e1c82b0e651c2609187450e921c0c38487330f86028400283c2a4df1d2440787c2a4db01ac097524fa49e04e40348de6a493195c3258057057a4922935c1131c6149a60ba92368e7f1cfc407875ca4cf20a438e526585620c4a931c06d043949861fa83d4a3eb01bc8fa525f8e1a1d7a92ec1790939496e41f880b9062202a92cc0cd04fd495e3af80a10e1a1ce20e7c1cf002a075a04ec09f013a49560cd81e0a4a709c4928c0a10ee620a4398524f826a04dc09c8e031bce4936020808ea497108c78952498d5202bc18952479c62044c6de52458d52490e0538312a483015c91fc1a103d548f624a8102a477015c0d081eca473005c01581cc8e3720ec38d882d905a1aca91bc6ab238301ac099478d8cd2470238cc7190f1948d616d878f0f221c6c389877b10361e2414a868d03ee0a9a911d2230f1d48ce0d581ad0cbd484e1718507242548c624087db0d1e1c5e38b8824a45f020c208522d8cd2489290ed21d0f1d48ae40e877d90621df238ac81f0e2a1e8c18c5229834e00b2913c6710dc11e1e41e8786a44b1a843705223907a1dea8fcc2970eff1acc8fc877e8faf20843eb52218d5219d4374521f8fca1ff43ca47df907a1f7a90ec83d1035486e38a878b055148662808158a42b485432f521790421dfa90ac02700521582909c08302b14766329864523b1484617186d0a41f140c3048377080d116e29f881f10421fe2228c4510152116a906c6f10d39482e00980290701482607080fca40f03f401381d2a40b1d5c901c8290ee5480635486f523ff0b8436851fd901e1cfa8fdc0ad016200b28fcc8211065069e0d281a70cbd47de0378db523eb10bc1ec51f38d3612c28f8c433016947be27f840c8fd720a43f551ed89fe10428f5c42b08b147a63548c46a3cf0e3421f87af10521f328f2cdaf097e36d28f1c06f068a0fc421483d0a3c31acc18c882f10621e828efc60d0caa191c8eec50705ca1b428edc6550c8e476617191d78a0e1b428eac4e30d4a0ef42ff91d389861acc3ef91d1907a20b210dc1a90435473e346856d239b20743ffc8310ffd472e32a86470c1a472627f86d0a38f1a9427183bd0991471607191c381ce055a8e0c68d0dbe46fe40d91bd907a20ea8ddc66d0d1d46e6234846b005946de3008b04a36b1a9c14582eb05b1) (ReplayFast.packedGroup 6 0x1ac35d86b90d56004c023804302ba04c2918c2ed063137ae42191e91bd6210a71dc83f0f2320c43c84e39901e1daa6f5d23701be044c08a8dea978305d41874bab814e0a025ccc7d111b71e7c39748d98eda1fcc3964711819a090c13d470b80d2033412192c4837f1c443e841b781e203d45224099908602649188c43160a06dc0df81131b0506fe5828099188648c408781b78d524a345f082f50d562f040db81bf02ee38ac36d850d1c7638c20dfc6b50d762e6498a82e91b3a0cba0dbc6ab1782236c3548be111b201ac35a86bb17324c54174832f0d7238240db81bf03762c5c71c812f246e0574046802901a608f45d583d71c1a389410a83bb0eda00343f9870a9c731aa471c468d8d1a4c46359881d106220ba946c2f30d5235ca91ac7810ec3204c3b052319086037c91b91e982ee3b2271dce3b17913b263258655093938ee35c86a90d6a4c042a54e39816605dc71586db1c671894718478f88be138491847178e2e1f6a04cc78f0132386471e8ec91c66043c6fc4e338d56309c8f480df246e05dc775850d186237b625382ca81331e3c47d88fd160a1aa404c930b0d761ae46f6815701e2282a04cc6bb0d6e076471d8bdf1c7248d471981bb03e602649468e34a46b07645ef8e39247e48d471a4bdf8d520c7c186478f8f1e1aa49858843a62238123c7cec910861aa45f08b050c86194c34f86b7050e0b6c3c7883d0ef6206c14a81b503822f442c485b925a61a6c5ef52d38cd21a32421c69f0516210c0da92d2a46b07e46c44d9d80d61aac099812f0d761ae4013801301be0734121815c8fc320c43f04843a46a19c41458b050d3e0b6c3c787930f2e20f441087a70ef61e2c4218295054e07040fa81db26360b2c6ce531b8d3e489c32186530d6e4c7498d86ab1a7214342538d4ea63b1aac699850d094e351a98dc5cf0b1148d61458b050d3e1aa498d8d750cda48d298dc28b0d522c1434f82db0f1e20f43bd931b1d924c2c71d531b8c86194c35486b7052a06d40e08d630d36162240fc821103d4c6639c80a08fab20c43ea5317821e0a5a989c287052d480e1ec8ee497330c545cc931323d11d963b2920304e12cbe3548b2516e20bb4597531597e62e663548b9905d60bcc6464b998d522f841768b98a6270bbc5c3461fa53e164430f531182263622987c28705294c36035821ca61705d418953098326087a983c06b0d56037c0a38130a60b0a2c17982daa6071aa4980c42d0c4920ee41e883b24594bee97d8a8aa5ff0a1c16d878f107a206c34652fb84da4bec38480991cf207e46ce52fda3ca362297dc64b0caa127497cc6a925ef10cc31252ef885a02d2926c25904b639ca04cc099249a0ac496b524d813209b496d86a916bb48141894b398d5218920ecc0df24d1075e0d081cc813b029c055924c813302640ec9263018e075c009926915624a1c04e81f925ba361c0238879821e360a0ebd26310f249a455881d9018e026430882e90d561a7c3549287013a07e40fd92dd1b0e36246dc810f1b061a6c08181d7092a369495c8b390c4a1e34218843323ca2d7295cc6a90c412ce635485d1167236ac3128399085a36ca943d2eb1b290276354819b013a4a1a43cc1d90d5221e4902c0b30c4921e601381d9018e026412d80530d520c3c18a81cd25ba21e4929809d8826189204cc25b24c61aa40af8099250a0c4c187829d062a4ae491b80270026073496e9205013922be14392d283b31bfc0af924703b2194c32592b9246e009c00981cd25ba22ba95cc16302c23812942c1631c1922be2db88ae8dff09b437f4b09842a2a1e05087c30ecd1c1e41487648e07150c29a46ffa48e4b6c37f8703084a36aa381d24725b61bfc063805304be1c249778d9500ca028439987350e061c1c3b3875b16122a1c329864b1b5616dc2cd92b8950f194c32585b7150d2c260cd806500a6097c354822324f608542f78daf1b5649842cd8b09250a079a977c06d043a0884111927b047e009c0c992dd24d24a1c0318d888dff031c0fc86ff00da0874110927b003a009c015926925de4bb403181131c094bbe35584130836108421383d91e2e3c64067817901691bfe97786ff25eb109497852f382263892978c1131c414bbe03292ea8dff07e406386ff25d7044c70646ff80a6097c05087350e0e1d6c39886ff0ee64baa976c06d043a08841118193250d4bae3549255053a0c34974c31504ed4b9e0cd859b03cd4b96029925503ca166c74d52e3a5364952970c8190eb54b7e06c9296a5bb07cc0fc8d8c8e43206439052db8e124b5e96b8e0aa5b30a7494b52d78226364296ac5ef1d094a5e0289296a5a70a5491182daa5a320f43c74713818602f438992611af94b3e0598312a59b1aac03783d51bb60fd478552cb852a4b26915868c95131d9c5448272a4a33a142cd8f068e5320ac39451d1a4a209ca38dc63f0d66474440a46e18e361b82963c0cf258b010c04752c3853a0c4a960c06500a6066c94f8215257f1d6495ec82b0ecd4a6e94d875aa577014c94f52b9a52a35a295bc1610272028403c92b58e6220a4393526188524982959c421084a3c1a941c7b90e230284388873a8e1b1d5c3af86ff0e1a1c743db9282a5631cd405052af8e26097c3558ab11c6e3a6c6ca84251a76310408f92ad81421cc439a86ff0e0e1c743d99283a506)) (q (ReplayFast.packedGroup 6 0x3b5a9afc5910c411c8639080a0a6bb1f3422052f580da088400e86bb0d6e01b410e8221016a068c97a535b80120e3299fc04f0326002c0cd838f267e3a129acc01f01694d2e11292faa68710c4312533188622ce297ac0cf04ad4bae036822100561aac21883d8a55b013c74e8f17018201b4945822107423a140d182671cc202840fa80330e431cd4390805c9bbf377c9308f20a4af379c9308f26813b030404e4ef19c623bc406c924f85aa049a8f4cf131b82106c09c92cc9dbf4a2474b4e1da6423a5a70acef1249e0b541118127000e084a702c73b014137e6623821704320f1436b92568c2f185c1318ee28c2f4c8474d413ba66a387204ed2f11bd64d0c9a5813b26421aac04e8e05184e3b240bc8e991de237e42f78ee4813b02749a192f5269647a409d93211562057c0278e050c2e028476f8ec88c2f4d0c30b91e902764c84558815f0e6620ac3a2812301b24ab470c4e05a5ea4d2c8f4813b26422ac40af804f1c0a38540504edf82f2387674c82651de1385609d9321248e09949754e05a68638540bc8e049c2b044c97a813b016602bc05586ab1c5612fc71283d926620d1470e4df9a3d204ec9908ab125ea057c027934326963bc474c8265014202cc05780ab0d5604661ec9331068a3b7a04ec119013a185c09d8dd1a512044c70a409d826a4d0c97a934b0c2e47a409d93211562057c0278e991de2099409b8139014237e46eb87330e1602744158e5704461c043b38dd0a6af1b6c28b53558db614ec2895353892a12c29a8c3db07a94d3e1ed8187087d4d0e9a1934b1bd647a409d932115624bd40af804f266a0284399882b0ece0b549a8821304464d3a9a8d34b1bd60b548f4813b26422ac497a815f009e4cd40508737101e1e7430b80a7015e064c990933503d60a7499e82faa69f185c9a4c0a704fd4d160f8827b053a0c5417d5339809e028439b880f0f3a1cd440c87b30e6620ac3b3839d066e0e3c2c881ed03e2064c14e821326720bea1e4c5ef07914d0e09d932125d54cde35586a90db612fc52b533584c64d12999c50b1d914cc639a88190f660cd4015804f073a4cfc1c752f5a696109493552b3a5123b5a956d2891c294a6e09c89fca4af067c0ce86070e350f0613182d50012002c09383c10431185e30b81131c21480e10283a31c67013c9564e0ba5060e4a704d2df1c19374609d93211d3247a455880b30156013c3558033032e003410a83350bde480a30bc6b50d7604ec05986a90c4a1c2419793210c2e37445fa8c89041a4baa6e8d321062e09bc6e88e988c2f04ec99080b30d521894384875f0d6a1aec19791e902be013c7048ab10d524a4c6488bf51912185c9988ef09c130c5c702c1131c3137069598f13083a3c7a3cdc73101411d7e9a3825d1d311d5e16a8c228dab1b54134826b1cf51b5674882671de10d0e35586a91d323a7436d84bf1a7904ee3ab811323d2057c055804f1c0a382c71580630f364cd409d8e0d0442068c70481f5269638c41348dc10682030c05c93371c210d0692b81e28277044c05986a91c66044c70582610eae38ac99a879b23d23814031815f009e1aac34f86a90ebe389425f85ef1a82309c36a82d701820284399882b0e8a1d9c3e08215078e0f24303800906820d0c38d813b02451d7e8f48e0500c6057c05980ab009e1aac1ec8e21066a0d142cd8e1d073a0e3c3d988190e6a4d0a3abc11323d2195c32586a902f20b0470c8e051c161d5c0fc81f51c22382411d8e0d05aa4d2c718875f03b62e343098b868ebf044c705875703f238449a591e91c0a05e470c81f51c1208ec70682d51882194c32585b68eaf044c70581791c3202cc35487571c661e6c8f48e0500c6099c060815f009e4a6c3af87f30e724bd4050529b84ce1aa40f082eb05de2ae23abc1131c161e6c0bc8e1904ce02cc02786a90eae078c2c886291c6237062cd8e208f3702ac0c9819b044238323abc04f022605e470c91e91c0a382c060929b04ce1d5c41487730f3609dc999479b822603048f48e0500c6382c0bc8e1904ce057c027875f0fe61ce4050875b10321e6c3b4872d01661aa46e08e0d03360b5417e82190c2e38ca6e0d1e91c0a018c06080ab043a4c9c11193491b814a6e031826702be02cc05586ab0d524a6c3af875b0fe6206439c879b01420bec16a8e0d044200ac1ec8e25084238ca40bc831102e18fa3a0c75f0fe61d040864c7183360b54111821296ff1aac3548b7f05d60bbc6154b938d561aa45c98c7105e62fb29a6c2d505f54d2e0598b38a69300c409c80769ce33a9c11d8e70a68f098c12c8eaea68b09ac7535343818202829a0c31704ed48fe057923ea67f16440f6533d862a0a0294dc0ab24aa07849508e0ca497109c92541e5a53607925bfc6ab0d522f141768b7ea677203c3ce5339862a088c13d5337a64e370299ac4231c414cce75782a11c211f0e00680a10f861c023b6c7f30ed9393e72792731d294cc69988e428477068c11d533185aa3a9a3d6c8190f594cbe0d18252a65b0cbc167532b8f3e1ee2994c31f05014c9e034823d04394ad695a80a0a64b010c11f81a303994c8e39980a0a64301b4945423b80da08ec10f531f863e0b0254fc1a1153d075e02381d6a63b0b54109531b80ca084a097c06b0d761ae4355827b014e03340979315a46e4b1606f815ca51b) (q (ReplayFast.packedGroup 6 0x67c10e82231826047c77f8c409827302c031804f1b8a3aec74281f923a1302e12f82691ced067e0278e951ce607e42cd92ae8237067408d93211dbe3a6208dcec90866491c217842b0826018c02786530c9616dc74b819f1816046c9938e7304d24a7494292828237058408d4c0b8d721adc03883e3081a1aa46068c130c26302a74bc19d0826018c04e86a9023e047492b91e902364c9c74c830f063e3a5a08dcec90866491c21784131b9a046c6e452579d9210cc923842f08263a74742811b84d2046a8f4c03106760f8c03c872b10321ecc935419d818206728f3c2a10bde2e1a1dfc42b1e1509ce02b80b4833b09cc16a819d077e479c764842f167210bc08b86bb0d723c4c20d92cd00e247a40ac8a0ca3cf0efc764819d04e60b541318425082e479c2178b38a3cf01bc3558ec9085e0f641a286a9013a14d41ea8063022e1aec35c8f0523ce495c793839d0896056494d43bf8d563b24354809d033a10bc29a853700de0f641a2833507aa0f6c139826302d6018c02780a10e621cd441488190e4e1f343d983bf1dea00d49c38eb727124b34113807aa7130e9c21f538780de1aac1ec8345003e0f5435b936b016a03348f64df99cd238821dfc04f24d60e341ce85431df50676764819d1bf23c1c139819d05aa0efc6214bf3862e2fca6fcc6ab0d5202742098535083a105c8ea419d84e6098c0b58063009e0284399882b0e8a1d9c3e0819d270e37e47835387833a4e1c7644e6982d6018c7345387a3a64e0e59c8f12a3a710cc789419d84e6098c031816b009e028439a88190f661ccc41587c10ece1d1416a8ec90a160274355869f0d524e0c6fc819d0a6a4cfc8e9838ca67f0e848eac5431e2d474e3b3874500c60024005833d0242086427285e523a50676139826300c605ac02780a10e6620ac3a287670f824e0c6fc819d00ae1cd440c87b30e6220a43e682d51d92142c2158f1707424cfc10c8eff071e110419e91d4a70b02a413f4df985aa098c0b580630d3e1aa426084b9078217bc6fc419da7061844139826300c605ac02780a10e6620ac3e087670e8a0b54329864b0b6e06740cfd25118810676308864b0ca616dc16a826302d6018c34f84c109720f042f783c5043230fc10b8607033e06742cc871aa7073b24354938325ee3c7a9c1c27304c6018c0b5804f01421cd440c87b30e6620ac3b387451d920f049359381813a013c35586a9266a14d41ca85910c524dce2a18f26a66b10ac2198f26a4d7013c9b9427382d63b2403186ab04e601bc21783d9005649ac1108e9b084a4cc4753526b8d5610bc03783d900560884355842f00de0f6419a804f1d364e043d988190e6a0284998933484e73b2497c8dc124d609ac0b58ec900c6013c050873510321ecc13993211d3a3a6c9bfd321009e0cec9bf9381813a013c35586a90a6a0e341d08f2aa6ff10ac74f937387420e32139d26b04d605ac959811b26e605ac0318e8304d6013c050806d043a088c39888290ee609ac75b81f904e54dce135806302d6013c050873510321d6c3d98dc51d0a494475d81f903c6002c1ca4dc580c6013c050833b1b8a37c473b4e7f8a863a226f8c06d0e6620ac380873110521c74031804f0442005401381930346391c01981ff001a017406b839d1be248f473f4dc58676013c1ddc0a10e6a20643d99372823701b4031804f014208ec993821d0442088c0c9811b1e0e1ccc41587010e6220a43938063009e39746ed80330775046e031804f01421ccc41587010e6220a43938dc500664dfc7428dc90676046a9bfc04f0b3607d41a04dc58e6620ac380873110521c9c031804f1cc2371419d80310237046c03b52b384d6018c0b592b31ce54a76027929ca4d73b2497c926a9c6305ac0318e691c614df621587029ce31cd440c875b1d4e01b49458e9105d21b540278e7103ea06540f082a11c614dee9bd8f07082a4c0c785537b883a105c9818f16a6f309741338e76a56739a470652ad809e3a0c74d8eb700da08840fc819303c53cae2a18e9e9daf4c0c9564e6981b20a8494b4ddf9e5a4acc132842500c6013c0cd8ed70b364dec1a043019bbe018c0b582d50601377e05c80c51bbd0c06796826526f23c34212804f01421cd440c87b326fa0c047608e691dff1aa46258613188539a602780a10e6a20643d9873310561d9c719838f240607fc00583371e5639a41098eff0342160c025822303a10c069bc8f2d1e1a1094132804f01421cc4414873510321ecc9be80570e6e203c3ce873310561d9c3e6809d26d63c849bf93630b2207b40f88193053a08643098300a6ff01bc355833507ae0f6c220537d9e5a3c34212804f1d16166c1c9537b83f23b029bcc6ab1e1a0e741d08eff23c63c829bbc5ef05aa310a959ce8b25661c2276bc09d0d523b5c187537582c202829b9c59b07290eee39c80770776046e08d800ca6e3089c9a88738a6df3b8c187831f1d9d4db604e86a91cf339ec73c830ea6d701bc355842901a24d669ac83d89cf30c7c73c533d809e3a447898ec71e0a07e401a839d00b90bf699e82fc8e7300c403d461b81421ce43f988110c354da639b880f0f3a3c7c132816d05aa1b6c17e831526ce0c5c75d536781520a029b2c04f24aa07e4768831f1d754d8620a804f06764d829b1c04f26c30e841c7470da4aa4d7c3864ed7863e) (ReplayFast.packedGroup 6 0x28439a88190f661ce46fc8e8287ab01bc1ea4739809e0e8439c48db82d610d4031804f086610bc36a80a10e6a20643d988db1d06304c74248db80c605ac02780a10e6620ac3e087670e6220a4393842f015a046c46d83a123a63c1c63883c7078617bc0018dc491b7018c0b5804f01421ccc41587c10ece1d1439888290e3a10cc217811b1bb63c1c63888db0785376e031816b009e028439a88190f661ccc41587450236376c16a935b024d376e031816b009e028439a88190f6639c4959859b047638cc9b081f51cc110d621a8ddb1dc53b7e20c8f0c9bb7376c21a811b16723b5e35586a91e1a3c4c36d8d449d2f013c050873110521c7402e80010681376e21a8ddb1dc50f7e1ef871a9cbb0f241e18e9907c64c9c6eb4ddb886a013c08d8ddb0826018c0b586d501423c4c39b880f0fe239740b584131cd24d5c7154e5d82d6104c710ce8b26ae3a42705c11b0d561aa47868e831e261b6c61582d51d3608ec72e81f515d5376e0b58413015a018c2188f071d06099c05087310e6620a441587270e8a1d9c3e08c710786000c1e08dc59d364c9c10e8ddb044601ea638c267015202b403183db07ba0f8c77a8ddb264e011474d8c710125236e0b58063009e000c1e0805d1d3607d411d8e5c886b018c0278417074210d459c86d51b8a3bac0b688da9b8b10d459c86d50742105c031804f02d6236e050873510321ecc39c4757886e1ad435c854b02361aac7968e710a761d5a39cc38d07260cd419d8ed124a23c7a21ac3a1082e018c02784351dd639ec0b68739248e1b542cd8e0a8e73105c08d8063009e1aa42188ee506761ce43dcd35f26c11ce63d887b3105620643e08735078602841f182611bae4c9c74c4435882e10dc031804f02d61ce436a843501421cd440c87b30e6620ac3a2873110521f340b580ad0742105c08d8063009e1aac1c6833500120f5c9a781228e7310c40b580ad0742105c031804f079e028413182671dae39cc19d9327043a0e346e482230f720f8c46d8738879f013c3998735105620643a287b3071a06760b5811b00c6002419d812705aa3b5a08dc0c1033a0f3c3558ec90d52027408d87d18a6a150c785419d82361aa404e83cf0fa22ce4923841b2642018c0ce8313053a058474d8e2104ca4b7a3e8c3cf013a1f44923819d1b8a1666329864b0d523a0c2cc8eb69b8b1aa432b864b0e770c3c189831f057906761e7819d1dc50f3e76486ab0d52027408d8535033a37141e78e9716721c2439d4e97879e371408d8ec900c6013c3e89247084a39fc6058ede8fa31aa408d86248e77150c77443cf9b8a1aac76486a9013a046c29a8537033a018c027841707420f3c9908b39248e1c2474c8265088a1f3c3e888190f3e1ecc39d83930142047c77f4dc58d563b24354809d023614d4031804f1d2e4e1c6e28b39248e3704795826502c202848ea85ef0676015c04e804f0e661cd441588190f821ecc1e2838d072a0f6c1cb839d0b2207b400a8023005609cc0688efb093e0e02795d3210d561aa479585349b8b3a5c04e86ab1d921aa408d8535270e4c840ce8063082e2ce49238dc51dca3a741898265053a058496f8e249cf3164473c4e9782363b24031809d009e2ce49238425079e3a5c73f8edf8f66206439a93749cff109435586a9013a14d40278e7f066a0cec7689251267e0e4a768c6ab07b301bc1ec4e978d52099413486d5061e39cc744831f00da034492480b49cff109435586a9013a14d402783950b3639fa1e7c11b1672491c21286ab1d921aa404e85350a6e018c02783a11b8a0f3c74b8ed104ca4dd274bc04f02363b2435586a9013a14d429b8b39248e0e8474b4ed18d5649442cd806f07b239cc01582209d2f109473cc19f07250f3e21286ab0e621cd441488190f9a1ecc21f838d07260f6c19a83cf24a137161d0811b1672491c21286ab1d921aa404e85350a6e013c19d838d033f1ebc41487cd0889046e0ce8ec90ca6192c3548433248e046c771819f1d6e1c2474185998b6e07e41f0cb01160a184c586419f813a1aa40ce936f023706747648433248e10ac329864b02363ba40cf8ebf0e123a242db859b03f22c020cfc09d0d520674764842b02363ba4187831f1da9046e0ce8ec90866491c21784130a16018c027869f0d520e8408d8265033e37143848ee5097217bc6218d73023e02843988735105220643e687b308824d841f085990dc1371676484330856067c923811b04ca0e84217841300c6045c02786530c9616dc73c85ef1b8a028408f8c429cf3013c75d8e8524a207e49514dc58e6a20643d98c138742013c609419f833a3b24217819f1b8a3b949448ed09b8b37140cf8ec90866491c08d82650742104c05480b100c6013c19d85ef1cf207b40c9821924e21da273cc59126c21ec413f882b04461d9c10b4dc59d9210bc979841300c63b24219924702360994027811f187f028439a88190f660e84609c33b0719067e0ce8ec9023610bc04e86a9033e304c772830f063e3b42609cec90866192c32985b7033a491c04e86a90bde30fc2cd8e78833f06747648433248e046c132842f0826018c04e804f0d52047c050873510321ecc3ad936d0336166c9b081e725863b9208dcec90866067408d819f26421c2474c419f9d9210cc215811b0742491c2178413015a045c329864b0b6e)))) (q (q (ReplayFast.packedGroup 6 0x2b473b8e4f03ea392a1e7c6a91d2a39cc12d81f926be3a5a1dfc2d51555067621880ad07420464031804f033a0f3c11081a3077e39ec7578e5704b607e40198720877f0e8408c8063009e4de41df419d88620464031804f0d524d1c0ce80a0879f10c408c8063009e3a5474c825d077f0f3c0504119813a046420983bf0e7a2ce492587578fa23c3239ec3bf08261074211873d26d62ce46e0473d8d561aa47908f17270e14d21dfc4130d561aa420b84151dbe14d49c38f068233058408c92f0833f0efc74d819f1dc63c3430bc6ab0d520b5436d8c2a833f3c4c2168f0a823304640cf932100c60274354861706260a7439e8b39248e1d5c06c93331bbe3cac13292968e7b185c0cf81192642046c031804f1dae491c9998ddf085610bc74f8f1704ca1cf239dc73b01411d5e0cf809d02324c8408d8063009e38a4706936b04ca389439ec0a107921cee6e287328c2f04640cf93210236018c04e804f0d561aa430b8b39027602843998735105620643e087b30e7a1cec70e83010a6a4e1c730933f06760f249c0473b80c6013c0cf93210232185c59c813b0142015c08d809d0d561aa471982d5185623c436d80b501a23c9a30bc119033e4c84031804f0c2e1cec09d80a10eae3ba42158eea8eaf1ccc41587c102321cec0cf93210236018c7388301085610bc99a83c91e2d1cee219842d1e41185e08c819f2642046c031809d009e185c09d80a10e6620ac3e0873b0e7b3a64774924726d60f24772473b80c6013c050873310561f043b38745015204640cf805702361aac34f86a91c660b546138c2b2672049c09286db0db23c14004800701ba036c79391e304264da430085f11c160f0a30bc0630d561a7c3548431085a3c5c7748e9f0676098c16a80a1184e30ac39985e90be21b6441587450f82049c46d81248233058408c8dd1033d046639d819f0232185c59c8ee32642046c04e86ab0d523c3429a8f13270e3a6c16a8c270bde3c1a30bc063009e067c08c861701421cf43ab8ee282331cec0cf93210236018c04e804f0d561aa41d08119167204ec050873310561f0470e8e99248e3bac1e48535270e3b9270ec73510321ecc399882b0f821d140cf93210236018c04e804f0d561aa41808535270e0e347308009249d0c0608d80631e5a3a8418083c91e31046639d819f2642015c08d8063009e1aac39e813b01421ccc41587c10eae3a6492383c91dca01bc08c47578e6e203c3f8850b02364d543ab473d96721cee0cf873b25123b3c39d819f013a1aa4189829d02c24c84031804f07423b5c92393331bbe10bc70e826501421cd440c87b30e7a3bd21e4c33b07913bd61c68009067604347124e1d833e4a2470e4ddf9bbe3a8276bc6550c9610cc24e473b8e763b8c0cf93210e76046c3558e5d9d360b54614473b8e7638660b581691c311cee0cf93210e7604ec08d8063009e0284999873310561f0476b8eeb248e10bc772833b1cb93b5e0cf93210e7604ec031804f01421cdc407879d0e6a20643d9873310561d9c3a293330152015c08d8e7105aa049c004800726c6084c2c88223268939c69908ea1085e398639a88190f664c849bf8e9c9c671cdc40787f102364d5c738473b833e4c8408d8063009e1aac34f86a9086610c44b8873b1dc63a6c7868f0705aa098c6138c2b014217a42f886d90e6620ac3a287670f82049409383c111b7236c1e1497182d605b4775473b886210cc21b819f2642046c031804f0d721ad42a5873b014225c429d8eeb04c63a824b8c6ab0d52308c6988d2b041e0bd474c473b8d5206769af873510321ecc399882b0e8a4d849b1819d1dc9067e04e86570c961aa439d819e83cb0794050473984c249520cfc7390236067c59c89711dc5382e278871a92e3491c73d86ab0ca6192c4b8419f833e1ce47748e7b02361aac329864b085a3b8c2db8e15248d1ce60cf811b0e72104c7058b391c661f4635584130d5202743e84e338d56104c354809d0a6a10949b94e0b92ea492c79684251dad25d62098b388e7305ac0cf8063009e1ce44ba8b390daa028439a88190f66382c73f8e830e72067c4ba809d16721b5435586a90a6a39a42a18e289c171aac354809d26e614d24bac11b0d56194c325842b08664cd41df8e8912e316dc70a4739833e046c04e86ab0d521ce459c8e0b1d163a2474886db01a225c44ba80b49c1705ac031804f0e722ce436a8e0b0141388609c93369c171b540cf811b0d56194c32585b71dae382c70ac59b1a75382e399882b0ece1d140b5811b00c63c9c73880d105aa38540924739833e1ce436a8e0b02d6018c02780a10e6e203c3f8811b0ca6192c2db8e2102d6018c02780a10e6a20643ad80ad02361aac3548e330b36309469e82d505e61b6c75092a103cd38ce0b58063009e0284399882b0f821d9c3a2811b0d561a7c3548f2d1e4e39c4214936905aa0f046138df99856049409383c30bd217c436c88db89e2037406d871a8e7305ac0cf8063009e10c42168f171d123c2c19d826701421cd440c87b3072a10d6354935e833f304c46d8e7b086a027435586a91bf214d459c85371dc60e840cf87389bf3046c0318433085e3b8c9238ee50b360cec9b08e5d1bb71ec46e2c82b0f81236e46d8c138826105c20d938291b7236c59c86d5182531c603680b498272ce4031816b009e) (ReplayFast.packedGroup 6 0x1aa406e809f013a0c4c1df812504b24c0414e80631c5203640b49296824b0efc04f80dd260602743548313053a0c3c18a804f1d3e01b4945926304423a24111819303f2096c94040dd8236067c06e81e51dc503760cf8125013e0584031804f077e046406e93210ebe0284399882b0f821cc4414872702361aac1098ee9248e0f24772806f24c210a49b88dd684271ee40cf41e585aa1eba0cfc0dd26423a640b083bf02321d7c08d86bb0d6a067c5bf832f1725067e9908063053a3822092c09f02c2018c02783bf02320374990875f01421ccc41587670e8a1aa40cf81251dd210b431485910b4e3b8c9018eee824b027c08d80630d560b544788127024a001c06b81350426088c1138225260637f46ee8e651672011c054808e833f4c843548e9f085a18a42c885a71d36480c75240dd82c20efc031804f01ba1b5405087310e661cd4414882b10321dcc3a287670eb60c040f28ee30236027c104819f0daa058403186ab05aa309c09380070426089c966827725aa3a4213bc16100c6046c16a86ab0d5230ac02781f9253e09dc77841e586023b8c1808e8302c2018c02780dd0daa028439888290ee60efc08d86ab0d5207e41a181e51c622bac13bc6ab0c26309c1768276868703749598ea683cb01b4050873110521dcc0f28341053a064c5bf821f044609c2180c09f02c2018c02780dd0daa028439a88190eb61ccc41587670e8a1cc4414871d077e046c1ef830106860b5473d924703f2166c94f43438c96194c2db81190236018c35586a9184e30ac4788127024a309400380d7026a184c1098e03267a088c11380491bce033c047430181ba1b540b083bf00c6013c1808e7b1d32491c0fc806d0b361c32180c11b013e03741ef816100c6013c36a80a10e6e203c3f8873510321ecc1df83011d2239cc1a18e7f26ae3a2a1a1c4291be20cec74243018236046404f80dd07be192c32985b702c2018c02786d501421cd440c875b077e02740fc830125ea1aac3548ea725ca166c61282f31a790c0608d809f01ba0f7c32586530b6e0584031804f0daa0284399882b0f820efc056842b08520c0411083cf04390c0675383010b360d0a1efc64b0ca616dc3558e891c2a3c9a06ec16107be037408c9347077e046c031804f0d560284399882b0e8a1d9c2cc8e7b05aa23c40938125000e04d41098223044e08946e492c71c8d166639a88190eb610b402786a903f2187a06ec3bf013e046c3558e8901ba3ba21efc6a926020efc04f8e891d3e3ba4133806d044208740b583cf8326088c1ef43bf813e046408d8ebf079e0efc75b87091cee3b1c35d86ab0ca6192c35b859b0b6e34e46128ae503ea393c10485ef041a3aec5ab926104a50f3e08c8eb702323abc0b58063009e0efc763826b01421cd440c87b30e6620ac3e0809f1d7e046c04e86ab0d5216649908e95079e4df418045999d8e3afc46d842b1cfd0efe08c809f26063afa04fcc13013d03760fc83be81b707e496d409f813e046406d80dd0e12166492340dd813e046c35580dd2642397477140dd9c32027c06e8ee28e1b47441a082232611037606d86d500c6013c050873110521dcc06e809f02361aac3548d4518520bb413b81f91d050f7e031804f01421cd440c875b023607e492981e1053a2dfa06ec119013e3ada06dc09f013a1aa406d831301ba0ac476740dd82323adc59c809d0d520c4c14e8063009e10cc7418f0d03f2096c0b692ed01424b8c74d40db813e046408d8063009e1aac34f86a90e1a1cf49908b390ebe10cc21889711e0e3c347718e9b01420b543998c27185620ac2f485f10db21d143b387c10782049c1e180dd01b60f7a39ec6a9013e1c34312811900c6013c354843312e23a0c771826703f2028439a88190eb64d7c741804f253e4ab2386c1191d6d027e08c811b0ca6192c3e8809f0e121cf204fc7d1013e0e8408d809d009e1aac3548aab12e2491c29a870d0a6e39e2555c7d115564c8409d811b013e0e84031804f0d5602843988733105220ac3e687c11816491c74c83c912da11049a88ee498171f4455593210276018c02780a10e6220a43e6811b013e0e8404e8c0b0f730b543dc4c0b8d561aa47538d45088a1b6c29b85351d412aae3e8811b0ca6192c39e48db8c96194c2db86ab0d523abc73b8ec71d821b6c2cd8d3c8fa32ce404fc11902361aac04f93211dae1c243e8816b12e2491c74c842f1dca17bc69f47d18236046404f93211dae1c2409d83a100c6013c35586a901421cd440c87b3248e351469f861307251ee608d87af8d5630a204fc11b0ca6192c04f873d8b6e491c386c6ab0d52351469f86131a750f3e75786171d8d06766059246813f0e8408c809d009e1aa4219819d013e05b44b88e8b1d820c3c18981f9062a0a741e7870d1d410f3e0568221043a064c1119280833b04641e78209033a49341308e76833b0f3c04e86a9033a0c4c14e830f0862018c02780a10e6a20643ad873d26ca3a1239ec063009e30fa1e7c6a9033a10c405683a10232018c02783cf0442068c39e87d104b63a14723803303fe017438e88290f5e1ee23e8c119009e39dc75d8e4f067600cc0fa805d0e3a20a43d7838c8e7b02b41d0809d0d520c3c18a83cf043a088c218804f01421cd440c87b30eb61cf495c92530b2207e49b08e848e7b02743548313053a)) (q (ReplayFast.packedGroup 6 0x198c2c441eb80ae07aa1e9c06f07a50f5e03783d683df015c0f741ed80ae07b20f8c05703e1086e036821a843f01b410f46ef8d521bba376c6a90dd91ba635486e88dcf1aa437346eb8d521baa26ac6ab09a9135e35584d689b31aac26c44d38d56134a048c0690121023e034808e812b01a404a45878cc6161a2c7c6630b1d162e331858a8b1b198c2c644978cca125a34ec6610d3904b6035812c826301ac09844db8d56136a39bc3b90249088603682208e6b02746da4733813a36ca398c09d1b551c4604e8da48e1b02746c34703813a360a36cc09d1af91b5e04e8db88dab1004368469f8de61b4230fc7650429185e30486d08243018c06b8137024117c61fe84548bd71e040aac8130ee1054e0aa86cf02a51666306824e84e30974063831704e10cc6032816b05aa0cc40904213842613067f384bb82264392109c21309733ecc08990d28427099c10982a12196436c7bc90d900c607e406182d5033608643b3882b0eea4d02109c213096b3e3421ac1132195084e133805300c605ac1e482d5033608643b48767103220ac3ad879924aa4d34109831505890f2686c81131f890cc61988218877f14d423684d8866338e43a443298d821b3c1954213a2ea07e47ee419386621b0c19441338f3e1f1a092d29901321aa418f8bab061d027e414874281334a6404e8da1013a36bc04c812526421ad435d832f013e02746cc8d87062e21e404e8d951b321aec355869f0d521adc98380df1afa094c91b8227165e2cb40bb8b35163e17a42f882131b69049632b864b05821ad435d8099065e0b1204cc0990601028606682808133027c08b80a10132064c990809f013a36bc6ca81250bde36f2097c029070d02860c99321013e02746d78d95024a36f409780d105021084131809d1b0e01440b280670266028408780bb1b064c1c6be42ff80d605dc0cf412f813a4c846ca85ef0842098c6c3805102ca019c6d9827701421ccc41587670f8204cc0978223042a002c0cb83c51b1a0f8c3888d7c82671cdc407879d0e6620ac3808263013a361c028816500ce0a7403586ab062a0bfc36d8db502ee04cc6ce8dab01a6037c6c6833b1b06065c01e800c824b0594033932100ae01ac35586a92606049425a85910c5207b405980270265064e180809f0cae192c1608192843b07048e74193822e0264035809d0d561aa46c88daf1b0e014c133806702ca0a840c98dbd084217bc6ca930d04764c9c11082231b1a35f401380bb00720b4c91b83bd02ee2f1436d8db48327019c029809d260636cc13b841501421cd440c875b086a079c0c9819b0442365204fc09f1085049635485a70c41027e04e8da10d6a1aec1df832f024a4c8404f8ebb1d3a0c5c10e409f824a0efc35a86bb065e027a168c1a103a5027e990809d1b32027c97c82d0877f0c041a18125077e02746de809d26420f221dfd2f9077d12d604e8d9504ee36cc6d58db904c6105402a833b073e4aaa1dfc09d077e36821e0c0a10e6e203c3f88510877f0d0c1df83c087bf2a1c10c43bf824a4c84981809d1b2a0b541df41259086049418043c9a6ee3652092c09d024a36ba10ec2d517e90496092821d1ca64de404e8d91248e031c210809d1cd2361a168c09d1b7a36542f782d517e5087609282d100da087411081a3044625d49bc816b00c6394c04e8d91018e4b74029831724a50b463549205013a36bc168842d0d561aa438183c8879f1cdc05043c98d6a1aec092832f013f02743558d951b324bf416a809e85a304949bc816b00c602746c88db31b2a366402980cb082a028439b880f0f3a05ac04e8317269a0a846c34125813a362404e8da1013a36bc09286d50d761ae432b864b05820b4411d932702b2018c04e86ab1b22361c6de8d8d1afa014c1508421007204e405d89f3256e0ef44f642d18cae192c160812505a10f0604e86bb0d7236f497e8db50c2e365499381591c4235f21dfc6b50d72152c04e86ab25fa36d46d9853b18450b4604e8d9505aa0b42180c09d1b41067e068842b0169049604e8d89013a3684031819f26060494036821d04464c9c11d92a526f602746d7809d1b2236cc6c68d7d04ce00e41f180bf05a74ad403d4125824a3864421419f833e38f497c80dc833f4be44b84125813a0c04421819f1b42195c32582c1024a1aa416a82d31d0a389478f8053033603641508b8d170e184c3a081e685a70b5432b864b05820b4604e8d911b0e479c6de419f8602210c32b864b05823a6474e8e731c1a0a8475386ab0ca6192c34f86a91d3616dc0cf8b85177e2f6c5eb82d3098212e436b85eb0bc61c6a109c6d905a2084a180cb39013a3624219809d06860c046da4343813a36ba180d2a508264a1c0928ab1068620ac39987b10fda028425f92a508264c0c04e8db31b560cec18085108687104c3e087670e8a12fc04e86ab0d3e1aa46c88da103360b541e08df904310c0621e838c84ef02740648db2824b049413182611cf504960928e98842712ec25a871a83cb4d1c3af8e94833f3a9c2cd8e72813b02746f5412584ce39ca08dd2750e3904660358eab026503760b781731c55036e027806725064d8204ec0c10139027e18b8bec813b027404f80db2496491c212875681b725d404ec11902360efc06e809d248e1c2406d86ab0ca6192c3548aeb15ce184c2db8ae4813b) (q (ReplayFast.packedGroup 6 0x22be1a4838090f3040c28281589073034414048358f8220be01380fc90270c94368480f8cfe1bcc28f86ea8833106c20c480189be1c123ccc6f50dd1130628186d0896b05e48f843ff866e0e32190c433100104360868fdd02264382086c799021a12e425a83ff06421302396c28705b10c8612d819b0e5a00c4190472d822640921ffc3ff1f891a56987922305b10ffe7bc83ff005e066c0b08063018e096c029810f1e8e3d7c1138139007608547f592bd0eda1254991872d020601f401483db07020ebc5448ffc87ff066c12d8f470643031c09c8227101d0436086879884a3069c0e942138d361782086c3c90686084c25c8251019e04340f981f903f63e746d6900100862a1c1ff8695029e1a6c16783211069204612582490da10ffe067815107fe0242086c10d09691b56968882c821b094406780c7086e12e4109810d11b60104089881121f60ed434d88130446023c049814f02a21b54415c321059d204e30f87ca902301040678437105e088c0478093029e05441fe86d521d2204401a83a910f1187e2c885de84a312e41a182130c3e09440f981f903f63e746d69001008627cc7af86950102053c0a8869b039e0b3c2c0880d86421b42400c6e50c4d094625a861f09720d0c109810d016e066c12c88db0082044c71190f7101a433c41782231026053c0a8882b21d200d440083a700ba43ec38e869b24fe09441654801816e029c12c83ab10020172415c4950206009c07180e103aa15f42c2865f0da20acc408480380560e0a400c71d10721c8a30fc4b90336014c12c80650686187c0f981f903f63e746d68f8d1ffa4004021816101962a243cd93190ea61db410a822304de023c049813507b6064446c85370a760e5c7ff869b0962483c232849b115d187e25a84b90686084c086861f0082236a30fc0c703360964032882b11b6044c711869b101a433c40082cf029e054418a83211006187a415c82b022643ea415c161018e066c029825900ca044c87b83ab1056088c04983db11b22aae20b90ee91b70454089906c91b31e6c9ae48318a861162086c4b90426043405380cf1ffa031c0b0819b00a609640328a892632497c3bc81e1053a4ba4185410d842612e454380c702c2236c7fe8f7901b236b41a1804104b220c47ce8801029e0544417822301261004368810d10212006020819b011e2364111829d1002085246dcdad068601040cd805304b20194544931924be1db40f08215053a088c112808f01263e740a7815111b52a2620b8ff28833106480186e51ffd20e63bc92e910712a1e7af89f3821e3de24b8c01d039920e60cd8838821b0a74086873891b720443688609039d236602188130122041c12582490a06204436848af834e075243cc29d00ba20f69338738907349fc0f0829d061520064008768906b20d43684837866e0e3a41ac24b0802024a419c67f0dcd094614e81e0849b0944366824c9063066c406c259044a20323e6c7cd087d20be0cd882b84b22032414c02703a91b567128e230daa43da410c5830709206629b84b08d2b1f4439e80fd0af2038c32f82b30d2a0b2a40ac0cf07fa024a409c041020e03f40478097004e033c90781d490230c8416486f10619203e03b88d904292036544821486930d241a3865e90131bcc33f851f0dcd200e36882230b02073a3aec7450f6614fa086c75d23fa0432400d2e10e71084e10987999f9e044c86d421384260f22260c11321b10c5e34d85de857f1a1c16042138972084c260819b04b60a7415f81f91f1a0c5c16a816b04324af43cc42bf8336096c14e87390eb24af410c82d509690ade15b8651057d1ff6953838e8ff70364086461f84b2187a169c06105a50d0602983408dc31a8437047f58cda4bfa3f9c0bb256d036e20e80da8663098c19847f180ca4c723f4c2671cd11f9602a92e68fb7107c92247d1808e481a3e5c26125811f2635388ae8f8f1a9c98247c1808e07323c6c6a10f191efe35092268f7b1aac8fb47bb813a479202ec04f00b917e635185f88bef1a8c2fb45f58d4617d22f9c6a30be5131e35284c689871a9426141e180a6078203dc06100f5085603282148247018c091412780c6049a1c8c05507210e3e02a838e80ef018403b43c580ce0f121c6c05507190e5602a8394872701541c941e780a6079a0f1c05303c50436028810c8787019c1e143c780ce0f1a03cc06100f101f6030807c8433019410c46dd8d421b7216cc6a705b1132635284c8898b1a9426242df8d4e0b7a16ec6a705b90b6e35382da8dbf1a8436f421780ca085a3c5c8210f151ee641088008e8720c43a1476f90621dba380c8190e011e6e414879a8f4f20a43df47a58f4e1e923cbc7a70f2d1e163d387848ec71e9c3b147518f4e1d423d9c7fd0ff51ebe3fe87e48f571ff43ed479f8ffa1f2a3cec7fd0f791d3e3fe874e8eeb204c4064773902620223b8c8130f911d9e40987ba8ecb204c401463f907a18fa279c79f09e51d7e3cf87f48eb71fcc4084757901e1fc217dc82b05f51d2641587aa8d6720e43594745906e1aca3a1c82f0d651c3e41a86b28e0b20cc359463f902a18fa279c7e909e50036387800c8e031c1400642fb8e0200320b5c2d502d6098c17d473980a61ce2090c16102411d06330920c8e7b011c90443d180de0f4204bc069012d024e03480928b13) (ReplayFast.packedGroup 6 0xcc44c2866d0d4e01a4036886309ce1a3c40e877d0e864c3c119822b2081403e3038942930b14dc42982e31309400e08e82da9fff41ec09c9012916b21440c388b49fbb20743be93129f9f3cb414b4fc580d20044036802303a609527ced30f1e5b1e14413868e9e5701a40368253049a182c74e4f278eca1e02790c28501e20a5a78fc285052d34e6171806900d648624c2c6a71d1223544c293131a721e1446886b3118e137c4694f1980da01ac435820d218e043c83b4f178272403a789c2f30f193c363bf930e86630cc41654f0b918e25b2783c81d1e0b1df4987488b8376070c4454efb8aa215b277ac86512d20834753cea702723a9c034806d026e404276bc0ab00de1aa418980989a73139c3a287050f5634e24a1c60112850cc61988e5d85c621e24c2c06900d603ac07a815b0a0a2342198c4a30661231e037806b09ee3b5a198ce5d130a231c42988d1050e0a5c27787830f561204037845f11a60cc4778c18711a93bae19888d29cbb03c407a8862930b01bc72e898509de138427388650662219a72ec863030e129c4a849858042004407e802303d602ac036806b130a215414582970ef61e0c3c387ab1cba3d4c7a682a11eb21204189845f1d32219272ec28b02263974154862f090126164c28285052e1e0c3d58eeb00de0cc44788eef88be1202775c18711e52616010801101fa01a40358985094e3bac777811d02263d3a777c18712cd3bae82e81392019397683182d520b9261673f8021002203f427a81871d3202ac189898505e63972774c4e90e093b962408ee3852e3b7e3c287dc90f301a4010801100d621e40a94ed788ce1362767c01100460732763c6f50dd53b06140824c8b43168432f4ebb823a25b236ac6a70daa0b7a757c2e100d20044036802324022b9c12a4eab8e1e1d942b54ea780d201b40359029028241da752c2531d43028c1404e9f8aae197a74ec0110046074a74dc20d181617d274cc06f00d611b429484da9d2f1a9c3a14e95934e18044604e918d4e392a730c98d0bfa269a72ec06900d639747304841a4362102745c06900d640ac0a0907a8e331c644134e898c022372742c45908193a0e14391f89cff01bc0358e7b88da136238bc717090139e60a08137206539ce051827e9ce3117c6c1cd830e0939a66dc847e9ccb1b3c1994e61a0fa05048164e5d826e04e480a4e57835207b2727c0450125392e300820d105a4b4416c41af835e06c432f4e479b920b940484e3d82ea04b271cc66f0dbd38ce8f184d50922151c25842d78d4e0b5c40b4e31a0aa00dc8584e2b8b8e32e2714c5c10b7632ca41dc83b1035389622f84c49c4747343454e218aa215c270ec3e307ba405a70cd31123753856099800c963f105c1d08b1f07252dfe25f83c28433011c081400b8bde0f12002c4210bde099405f83e300f21c9c38387a7078a0f1c002800b16fe047c10c4e0d88023722705c0e52381382637986e68ff31574342865e8fef1634304860b012d1d36273853f0fee1fe43ea881f090e12041cd862f0d150fbe278807507de1d340a24e03893e12941c04dfd848e37e606680928f47485c3d14df185e646ec8df92249bd7141c6f3c08d02b9377e2a7856c9bbb1be43684dd78cd21e3a083c0df02590406083801302013746067845687130a6431d857086ff0dfc00b83889b93033c0494dc1808a0fdc6dec345070136e63d587449b6b1f543ff856b0c7211fa6d9c467092d36be17682dc9b5b0ddc24b4dab8d0e127215dc6870575369614282ef0551368638787750bed0d1e32c85890b0e012c1a383809b3b0ddc2c64d998f26485c9894d958a1613526c8c7d70f2536362ad802c9b1314342634d878fc6360e3eb84809afb19a43474d3d903a1a3a69cc81f090218bc3474c3f8ab615640164c2788da13523b8c4e10ee1309607b8144982719fc3754c0b8eea1c3a5f9c6b30c561a3a5f6c82d050e4b4416f4bd7850e0b7a5e2c1a3043d2efe033806517092e4e988868e971b207c3474b858aa217da3b8c45f09911d363b8874c96ff019c210879a96af004c0e64b398a0e484c17180b500d2056259ac4f909b12cbe0228090965b011c0e94b1f82360172575c14100ed2b9e33181d295cb00d4061820507520172555c3e700760b4a543c50102b9236e21686228973149c21ac46d09a50f7e306840e879302a4312433188da13d428c84d285fb02fc01d83eb00f505ae096926d01ce134a086c3c905fa03047c684b9021a0cc40b58fdc86630bf40648ffc85fb0cc421a83310972043454382fd0226236c87042fd89720cc417e83de95130ed418b476b81a209fa25dc03300b90f7e0b0819b00a612ec1ef811321f2108c87742fd82c2043425c8331150e066c029842b05fa12ec1ef81130a6643bc212862521f90bf60b080d1013a09840cd84bb05aa08643b5933b05fa150c21580d10a6a0efc27c8456950f2a24130819b00a601940b08a8726321db410a82230226438418f827c9513066c25d816100a60f7c543c113155643da4f9c5610cbd0cc625c810d1fba3e34198816b81a205ac9948fe68833141436842fd8da60bf2198cfdd1ffa05ac7f3826102c2019418f8f7901b24ca4053830b061e0a7420c929682d73de40cd826105aa08643b5933b01b20a84198818502d50f7e032826305aa0f7a46dc31f1071))))) (q (q (q (ReplayFast.packedGroup 6 0x247634086e8899b13348e048e1a46607aa3fdc1690ff5237e237834b0cbd214e13081e6897313e41e584b88f5f0df4023858c87cb19ac33686f3101e202428f83e50f5e127c620890311fe2e2460e861d061202d462184a51802214c7638c0e90a718bc31584ed0bfe214a3d7c4dd09fe13d43088c0f18523a2c62143e58cd6237c6b4880f0cda202446f8bdd06123aec74482e90c6218bc315861d1a7e2384537811d05b61e4c3ca87970fae1ebc35984c9123a13f427f8d1d07ca33ca48ec9a3134e02d428f86f30c5e127c68e83e51d8e33ca1f2c3e508fd2386404861d1346269c05a851f0de618bc3158501093e152c68e84a5089e403c65d8cf316de0d543038e6891bf3aec744880f10121844174851f0de619ac33686310c56392c48e8bd911c2237c5e18b190c3a3a2c5d684ff1dae0c1c0ba8b9b030a27d404682e502b13b5e27f8ed6923b3aec74488090c223bac27e84ff0a0224747854eeb9012147c3798eeb085a152a775c49f101e0c24318862b05d23a247258ebb1012184428f86f30d5218bc7758ef10022009403488c112da256c745894b0a960f7c306844b069e0e1433186d108fe0b943e9887325a2400a778c6f3101e147c4048ebb06120c14318862b05d23a2472586111de23c642a588090c22404424f8f0b201e2472808c9471d1625aa807c0b5019e3bd278ccb5b1d162d12785cd031d16332277ac2e502b22a1c6c8c0df2381247640486110cd619b4318862f1dea03cc0c284811b22247277aca531d1628da778c6670a96113c05a8919117a12748ef818510dd3bae03783d907aa007c76bc0b51d8f113c2a54e899012203c28f866b0cda127c7448ebb8cce11b428f849c9d4f10c41a583d29d131bcc74484e309c213946648bb712b6255c68c8a4706121874466844f01693a263798bc31a7625ac681896d0612187427784ed016a294c7448cd69d1718ac31683bd0bfe321e38787750be52476407851f05d2247464388bb17862e2427a8c27022e0b6a643c80f05d2147c63684f5184e045c16d8bf4923b203c40482e91d4e2464643891d1736187418480b519122fd416c82db041a045c08e8b311d16288a753c80f10120ba428f88bb060e2f6447088df1712187416c82db016a2f741068117023a2c644fa8e8b85ca020490c4e89889e23326dec0f101ea29024a8c0f101ea217a4a7c05703da008c05a4943903a1ffc2b5493b8cfa1b9a496c4650fb31a1c32f44838df647fa1c4c3590712120c31c863d0ae23c9c14b43898fb21f743b28785071124a631d829891bb0d6446ac5510ad5234e31786311dc92336280854a91771a041828ec6916b11b424e42a18aae0a82458c5890b0e012c6de48ad85ca1834046825291570d941ba802c825f004c09748a9808a025a451c02303d60cc4056806f00da188c47088991336269c0ed913d229617bc8a748778aae16ca433c6770e8b1be434e46d581d60a622e9c705242e0a52119c4eb17250436481810d094e08cc4d742a18ba2161a116c22f2081043611989af066202b40518069004a004437c810d045a128c33c88a309521a7446a845307020a844a8892d12ce24fc270845f06aa11fc82687d30fbe130c1f1918685430cc437c84a9021a08b42518025002219e434e88d5070202b4051845311460b8c33086a71dae1b542e988dd1156250c150893c8ba722a449485d30543117c15046d5915a249c4a7893b0ba610ec26f875c8ba717ec8eb900e8543139c034806b0e8a1eac0a980eb090108b625188730662008400888a301fe3aec745410d91460a84198822d0ba625a4468806f00d601b40868021002212fc25180ff1d163c6442845d38cf2174c25188b50df20a2c106850b0042004407f8ea710ce137c28688770dd60ba474845d38042004445884a301fe3bd2116c33111a20a842e984dd1d2a08b44b688c1051601bc036820d22ca083425f86d4845b01bc034806d004601ac45d8969021a12fc11645d385c60cc437c86790d3a142c034806b0ba6056a38dc54f0e35174e37c8ed70cc21b4419880ad0156028c2e986230dce0c4c46945d3815a028c03780690b9e174c3078459119a12542044e7180de01ac27d84d69cbb397481383dd204539761f183e721d5235628388cc91a709fc19548d1804607aa466c06f00d223341da83b30811233605680a300de01a40128011119a0e1422c8408919b02b4051806f00d21824742485386aa39a2150c23306622394150885311a6228e37c8331015639fc74c86cf10cb0c4c196485389463bc442988a311a20b8c46a80ad0146009400884a91196219428388cd08a60e0446ec43b06aa461a432c4df1d121a9c034806b02b603ac73842a18662219469c8853023a0a84451486580de3baa119c23311c10a86036806b2212083446e42338662230411988651cba21cc785806900da008c03584e5023a08b614586a7221240ac864822d0d661e5c16d82a103d6441272ec8c104660cc443288731cba256c1068601051601a4010801100da13bc36a9041027a03fc84d4e5d92aa08cc43288730d4e13bc3368e95172526163d5847e90d701a4010801100d6040c0ad48659a7225fa119c8c1030e261411988c70d4e397443284df237620743a1860110d53976034806b05c614140ad80eb1fba46ea119ce5d0465218e283840c8467) (ReplayFast.packedGroup 6 0x4aa41ca8009067e0cf494b82a503190a7e2cd826925624aa41ca8009067e0cf494b82a5053e0636345863f1035026e29b82310776026c4108f60813714dc1dd8231072e02c4052809b08b23fd204dc09b077608c41cb86971f1e16043e088490b3606323e0c61100ae16e42c985b1133a17344464581872e1a5c05880a50036003c00e84591b623e7c804821926a6124c7f6839b200e074c3e082cf0b0248043124fd387363fb26d6cdad0da1212605880a500ae11647da418d8c221a5c11883bb01360e5c05880a500ae003c00e8269031a11648028f9f03a6177c24d85790b6d063621286110d2e0eec1cb8057009a3dfc2d8816326a621247f7818d066e434a7e8c5510bfa15b27c7c0b1014a0e5c1dd823108b23f7a04dc3bb072e02c405284590135226e2ab858883c33f4c7dc409b846240140da83970d2e4d4c7f68337007e0e6c80381e101363f443ac88458bc2177c2ab858c8eb302942f0860b04fd026e7bd816300ae3ed40ca81f3018e026c08441e180c2018c7a48f8f030e051c422410984b6013498c925f0212078204dc0571f6a096c7bd80af009a006c04d838b083a078c7fe875905f603647c784cf23810eee11883970d2e0eec9a9889b073a3a26725811321d51fce03187f29b5b03f46d4c2e3059d226e05880a508b216d608990f0877708c41cb80b1014a0eec2da83a3110b1164861474d8efa0a6a2dac231072e02c4052874c8b6316d432685b0877708c41cb80b1014a0eec3a6c45921790eee1188397073a392c85d83bb0e9a1a5c2f0474d80ae424c2dc869706ee160c84481f51136221434884e908b50eee1cb839d1c9642ec02b90930d2e1d3484481f5077526c68c68887873a461a410c3971c951d3600f800f10410eee44d874d110d053e0a7808e84630e5c34b83bb04623f6c4cb89b126a642aa4d8c3bb04623f6c08890de928f160c74448bd828204dc817423184620e9c1dd83970d2e22f49a989198226439a45ec23107760454437c11320d5212e23285031b5914f633486dc84630e5c34b83bb1eee08c47fc83a51fd24d4c0878f5c846316e429e83970d2e0eec2588da91eee369c21d8437216e26ac4a386910a06043c0c3818f103a3d7443789190efa12541718439117a1d0c14d85fb04621b441938fcc887318340468410877710e421e8697073e0e841cc89ab0d22207440d87d5237a433c4ab84e7090e11fc317846108be25ac087884b00ae01347be8f6d0a5226c491286dd02ca099c1dd50d3a5060e52867d0cf073e10ec4a3839907420e5c34b90d521a63dd286ac69713561a4440e877d021e4c4c47f50d386ee1782867c697073e0e641d0839720da3fbc9a99076a1970bb491650c986760f0a863c0af00364702188c0af06360c4285bc0b1015e1aa435585350e6941f640e90158efa0a527eec1c1261d3bae7ee86909daf050409b8f349d17070c30285728d2f3bac34b90150d3641f425180a500ae3b5c8a4889505023a2a76bc397014a015c00f800f07420e647d58fd9070a22542c182811dad42564cb8fdaa0fb12a434b890ca02b1a5c77584a90946006c0078103121a4054836810f20f73d941cf8f5ca0db3dfc1cf8f76a02b0eac1d089308e8319d43a046978036003c34b869b09463aee0818f708217042c1d083a7216d042e7ae83991eb5042608581090f85265e1d083a72305232600f800f0afe0e1234bc74509521a5a441c60b24011d1633d82c30e891a5e37c8eeb0036003c44188c920da0e841cf86970946040c80a88868d2f41b41d0839f1efe0e647f78697003e003c4cb8ebb070a125483bc10f1ec9265e836839f00ae0e847dc801b001e265c0ed84a302064054467506d8d2e015c007801d20da3ec47fc90770b8a07dc7cd81d31d76265a83bc01b001e128c081888701ea3d72836c3ab1263044c87a48c98cf21a72441c883119124be0e989258c161b42441c92f00ae006c00786790946249408180f511064182497c0570036003c33c84a3124a040c07a888302263d4a441c883001e00740ed89311d7624bc0e981c11ea207f4845506381ea121a820cf270529409e07a8886a02f18942da4eeb89463bac8118f71a02e3d5c0878f70a02f044c08a90669dd712a405890410936128c052902308b21a6c77590171ef6043c7b050238036003c08150178226409c4864eeb8d360b0c77590172046220a820c4a3095241047259194a08312a434d90410036003c0819063022641b2831d0631ef941b688090f3074607f44415063821e3d8a820c0570036003c7db90d70222040c84a4fd383e63f4a6f5c2e51bd524ae3be8296921b24ac0c7890ca067044c08a906ea04f43c41d190fea047006c0078887020603d485e83a32185405e4418057003e003c7fa90071f6a0e6c2cb8fed0946223475d8384a02b03d47b250138b2e3d4a775c057001e007477581d31d76404c7fa90071f6a165c4cb501380ae016c464893103b6044c86a5011814a0a02807d0852116400e1028f50916f06ec0e088b691db03d44764f1989f61b42785d0a51eaa07f48464ef19dbe4c4a775c0571dd63bc488c81fd1f3d3bc602b81f704063ed2775c057200e456c0fa91389daf3e5c0f98fc89d77015c43b4e8b9fb607e48b94e89801e00740e94e4b8162029422c434184b60d024d1c4fb02b904f606b813d0245)) (q (ReplayFast.packedGroup 6 0x467c1d591a0854b0ea47794171800e04540b8414f8a6e053a133c4f9081908c6057801b029604b20f1c00f12e10776409827a837f15243684171800e043c7bb414f8a7608c2085c06503360bea07fc01f001e13f41c5409b8cb2125a003c3970162029407f8459000d0166281800988ca125a003c09b000e00247ed8fd907323f7a004c0070136002402c8fe91fea0e947fc4059864a3fbc1cc900680130024285809b000e042c07f83970d3647cc245805881ff06fc29b809b000e00241cb816701fe4a646cd8f571fb63f642118399066e3f7c2a3817103ba3cfc0a781e283bb1cbc05880a5009a006c03080bb0076381413384551fae0f6c03c8135027238f47c341719fb6108c058932b0ebe0e5428a85910b361b4c3138fe281ff06fc04d800700120e5c18880ff03ba3fa47ae82a51ff2142c0b841e38a92078c36842a58e620e5c1d28ff50a920a947a281e30da2053e7a4814e854b0e947fa85490e62059c1cb80bb00760fcc15286d087e702c4052804d003a11541ed860d07e6087c7f98fc3083e0984169822704fe3f320eec49f03b9078e05880a5080211520eec0090a16001c04d80ff03ba0e5c8118f5b07363d9425381e281ff006c007854709fa140407f810a87773dd41cc8f7a864b0e7c7e941dd8012001c04d83112666077436885490a8a042e0858f608623006c0078665020635fa0f1c6bf0d96078c2a5429f872e1c346c28f7507320e6c7bd8f7f0a8e152434d829e83bb07741cd8f5b054b110c192902283bb0a940ee86cf0d921aec366800f003a1a6c0e68483059d0a96366839703ba1a6c42241dd8a8a3d920dfc09b00ae15147a9409b8012142c1cb8057037e07741d4809b229242440b89154853f078c368409b83ba0ea40df809b053e0a9418883ba8887006c00780fc8777044c86f43118a92151c04e801b001e0c4478790bf0da2408c07e8325895a36a2188c5490a8e21bc34d809d0036003c4238dac854b208414fc1dd07520e9c0df80090a160e5c8c690bd235a05c634d801b001e040c24585df0d06127204dc29f03ba00d41d381bf000e00241cb80b1014a013400e89b121be026c0b8845523160f6c3068401083e030410f904f22c60984169822704fe45ca14fc1dd075206fc49881dd074e06fc1cb869b0b6a078e05880a50a81077600381bf123107464118690837f0e7400381bf022641a20dfc54507420e7400383971d11001e1cb80b1014a007c0078311000e0e0424a81bf03ba0e841d181d1218507761cb801f001e0e0424a80b1014a41ec7b081d19c06114a0dfc00f072e007c0038f8f0d360e0424480090a16016624e86870595001e00d800f247a00241888f8f037e001c02c81d1022605c429b84230162015c0268f611ea640147b283f107fa165c7af8f310fb602ec3da92a90eae4ac428a82690da618947b341d19f1e06fc1a785b90d3607441d6876710461a444d541d19f1e002418881bf000e044c02c41098eb2221202cc4ff0e060f6c2118397111a41bc44483fd0a924034368816700b20c9483240599e9a02e401883a320e6015c830804d001e00740fc825b03c60b4c0e8905e800f06fc38180090622108c7c78397111a015c14f83a3054a392c837909302e20eec80e840307ee1014860833b110a428c033825b03f2030c02692b100b24aa40848395000e077494b43bb8e060e5c4468e4b0d360f6c1dd90a30eb2110c442d01110270c9c4094443892247ca1ddc0b90062015c849804d001e00740fc825b03c60b4c84481d18446160c0e842a581620294442429f8162029414f41bf80120c442118f8f072e0e841cf8f6507760ddc0df853723e506fe80282a51e9a05c41ed804d019206fc221500580c2019c79883f71ebd0eee18883a11f1e0e7c7b2869b07753ff632c85818c9a1272188c58106213e7e3c2829a9f1f3dc48118f8f072e02c4052849f08b13e3e7c784951eae42ac1d090ac9f1f3e3c2c090ac9f1f3e7c1d08f8e9f3f16048554f8fa0463d5a7b1c65d0ca212727a7c68b24560a5a7a4c01b001e0b9407e4f2d84c24aea444c0b1014a2222777c83b25a50e2e27f838083c7096c0ca822f03c5053e052800f029d078e169807b07161cac97081e29b030c2c7f2498180720b4a192c32510710d060f9834092ef20c472948c9a5923c7a446c01f001e1994331838491130fec22a4849a6964a1a423c01b001e199408148318162007c76881248fd33ff41f38f488f831384777409b816202941f98454801300242a2809a8c3f3cb49894581892a408a2a2c49f2045150622a86090bc1026e04d897a87770e5c2f0433f8c620a5a19ec81d0efa3c7a004c009062321bc7ae4009872e02c4052800907420e8c18890c310624312188c00901360e5c1888e4b073a0e8485d833d128e422219ec057212607d4444431180120e84188811320e10c462a1903280130024253869680133d8c04d8008853f11647b0400980ae3d4c7a68d7f1eae1c0c1cb84990936002428f8519093e15042a185451ec2058c064810b20f6105c15288c9218e1b447a7806301b21fa494b8f59053a0c42004c397130220847b0907b082e0e7c14f80c90c3e211c0048976853f058c7a640099eae0a946c080571ea63d346bf8703009a0a7c0048f6705061682152c0571ea60294133825b1eb24ca47aa4009a562) (q (ReplayFast.packedGroup 6 0x163c2c4837b1b19462e0e08a809d3f1a1c74f507da0fa46ea46ec5c711b9460e33a86e6a1fb19ac87e51758086025a8b2c1c322ab0a1414a4f9f9f3e1aca8a7c70f0eea2d92673c5fd229d2d962aa86130be52d0e5b286050c062d0a5b2cb650c0e339a8a7c6010bfe2d028a5c0f720bd452689e9149145a13a451f514989d613c4661513d89da139c2778a30a213010c0484c5798ae13c450b4807900a201c3c287ab22120a6288cc26d049d417e469905ea21318f42425105869615826efc1c11bbd440621483d2a1fb16ec3454da19b4212126dccdb9090d43ee2fe8742a0fb0a1483e4c878d4615442fe8c86a1f3155c6c4c6830cbd262e6c4898aa1cb1aa487250f588521162879d313052e0a145c14af78b9a170457b4b87850a2e1a878cfd30d1d43be9158690a1d70f642148410a1cf061c50e50e58cfe197a870c02907b12e363c986691719437e1708ddc9c531bc471450db908a163a86cc027044141a60599068a1af045c5eb50d58052005c08150d381d60a5a867c2850531431e07a8296a18b19a43c750bf8cc21bdc368478f81ea1e3a5c2c5fd170942f6075811702b542de1a583d8a15f1bd437350a38d0616da0c6c6a30aaa19ac0c650938d021bba848d2230e5942263538e82a0f70bb4969921d0e5941de90f8770a0e31eac402506fa62648ac969506d886241a2835c34b068a161a0d8c1b103461622834c22100560f62830c36f0541417e347904f903a36a63be87d51b5140ce31e8480a05f41f43485027903a1a4219fc7430e0a207490b833f0d15408e21888df07b140462e785570cee16b2804c613197140163098d509fc7184c68c4fd38e9a20727c7c4710cbd3e360e08e369f0f196424e4f7f81ee29427bec4711b553dee309878c9ef311c407448d98196236210ec5510b9208727bac01703a53d9e32086d09ec300741104f5f84f2095a6eec6611bb93d6e5eb9223261d20ee41d868e9e9b0dbc2c6433d867a46ea7a4c7dd0f0a3c7a79fc37b1e67072c2c64ef594ea03dc6904e898f26392e90b82969c8f0bb43e44e438d421d0c40e92d29c8320743454e3fa15a14ec8574e3d81ee38da42cc00710b138de2438e359dbe0a6a719c5b70bb138ae0538221004e04b2714c6750dd538860c48c8e9be329bc2fe8a66985f30bc3098c369b5b17f46a44d898d4617f46c44da98902368631e829697db1a9c5f64d898aa23682658c6a1181719a45c94bbfa6221a4258fc5011de92bae3388df08feb1a9c3fa40378b7600da1f7c60707dd2ac60628b1e81b7031406d4541886e1502085c05302150c961d1832491bb17f446e492d8cca24b24edc5bb1c5526e626f8d888fe3098c3f847e584ca1f920b8c17702e110e62838438936317f4710499985de1efa3dec09d0f79247603180671c8238fc0328e37264238d49758e430ca6192c48e49778d5604c4014926d01660f640ba8098803f0074110801b015e48dc558870d10860364398801f0d5602c41ec8343083a25dc02b92d704b61aa40b48099018e4b6418949198dea24621ddc177077525c63789220928f0f541e98467068a125a498c06300ca2f5a11bc237134924762cd85b7133108de48e86a30bf622fc387806100ca055411b81bb112d247635185fb0c16262c6058bbe92330c1448e488d804e004c0e947998cfe1e62444c1a103dd221632d85b290df0a5431e847e87230cdc1c84853844a09c2423c4310c4520c621981790dca14d2410c19b10a51f6e2948c268ecf1bcc375475f808e04122a3c4e10a8d1d5e3ab8d610c0633ca3abc5ff0bfa33a22a3c4ef09da28ba2a0c3a105f5145634285570b59133683b8f7e888732d47148cb08777039c266438b88ce1352188c177020d0a7e05f841b05a508c632f834903c7157c01641dd81ce13448e04171885e133c29a414f829e06ec0e089da829f26e40e189c6827b1a0c2d64109a46607b207fc337082e0bf439592a90719027e301856a806f19ac2a789430d15001e0038115006d0136283815c806f1d5c01b88211ef6053c4bd4037800e045407f85430eae1c342218171000e0e5c6c28f7d02ce04240df804d0a8200dc799404d88460294007838b1c8e08c47ba83db07ea3da419b8f7901ae04dc25f83c324de048a01bc7570e1a03fc6c28171088604240df85431efa059c2118547000e0e5c057801b006e02ec0a0804d1efe0e6c7ba81dd04460b945758951025a1c9c24484ad1ed2027c719813d097e3de20eec75700ae3db40b88597084636143868443014a078c7b5834103ba3dba026c0571eda013428a8f6f04b64c8c394831100ee3dac11181e282130e5c3668889053d03fe3ab875f1ef641b40b883bb01fe251c7b540ff8eae1d7c7bd839708861c340b883bb111a03fc836869b000e04247b780571eda07cc24f90268ebf05c400380eb074240ca1ddc3bb073a0e8487547598a06125a3abc10f000d1cbe270845f08fd122e270845f091517c636e91bf0d1d0d060ca83408b6b204c16745458c8e190424e41bf8a8e06fa2a0c06300c20194057801b003a150479a8f3b043e0b94096454180c6019c052800f0462391c1fa8f8c8a2b20c405880a50d3620e43ac84590bc209fc2a386630905122e3ea847e8887001c1f9c0eb1ee10e2e05880a50be10c4611780768013141400442fb85f60e9c1d491ac85f7) (ReplayFast.packedGroup 6 0x89c943534b8cb606949a553f182ea47029f7c20d1eb52d5e0138b56a7db007c0ac815d00d64f9406f81d9009202649f5c34500594fa61eb8559068a1632424d26310914f9e2f78214a7cb00ac01386ab238249a405993e39da2026225ec791102e12f416d4ac1958206ec59953e18ce236929d6cc4d05d62f9a3d1d2e30f464c3a23ac4fb08ea04ac9d693dfa60e13629d6c4fb275a13541e9812b23f54f7609484d4956300cc55853c98d0a4f3c32f53b5a76a4f225bcc2ed16f14f6e0dd8f5a9d230a1c74853d983764c3a9ebc39f07563f6a9eac6871f1d4f4e5ed8b92a79f0a3c9e753a580ae4e9240ac04510294f4623693aca79f0a4401651bf8cd246fa2f8c6690be14f36273930f0bfe1dfa9e5c2cf25314f265fb82f3173930be6178c30875b10ec1d653c79fc24f168bc81f922994f0e45588318d0e11c4148865e857f20c415f53c1850e40ba9dfd30f18414ef60468862a7770bb416c53b985260d229dbc04902054ed617782ed171542fe28090bea7670384071865ea73f4e7c8a181fd1f914ec60bb8158a75f141c1ef53ad89f6134a9d5c46f06994ea6143828517014c2678392d2a60b4c242739304a74f1a6c8c353a5815e0c3c15b53a3810205629d0c0b501022c7a9cfc1fb040a3eaa9cec2e5010209e4129539b88e60f4a9ccc6690cda2f92933c1c324cd17de10483b90bed4e5e16782b68be715442f9535988624d629cac5bd1ad94e4e2e385c915854e463348d448b5f1a142d74d1f8d421a8c68f538f9a06138c6644c9d86b632728c5c1c323154e362708b5a9a0b172c5744cd999b213842718cca99b334142768cd8993b0d6464e444f889e111c05a538ba67e12729c4c4e319c1495e92b856ca70f1a0c32f81e38aba078a9c1c367092d20ee334883a83a307442b6504189ce2b524d8d04113614e061dc8e7aa6ff11b459a537d88de15746c4537b8cb604f20e8c76503a14de6065825f23a134f63368d3ca6ef3b7c2425339a6721dea9bac35b06b2326a9b9cac909c62b8a9acc06f26b140168028d5aa18f0a148635371822e055a414c04710514dbe07a90338e0a47e43eb9032a6db139c07a8f9ea4d749ac30085fd16cd3bee0e08efaa63b139c98e536b89ce137c67f536983822a2a9b2c3590e5d4d8e2518d029df745547938efaa6bf070c9aed0411df534ce35286a31a654d6e35286a31a7d4d5e0ed859e99cf070c2e94b4399ce2d0a9aac15702b24d460208102a69f0a14771534d81ea46529a5c587009607328dfc68f237e1b7a9a3c0b308a54d1623790e4a683001c49a533f885e0f5299ec46f0cbd4cee21483d4a6731f7c26253378876328299ac04502b53b8e07a8ee30f814cce4558586a6530d3c397531d89be340a98cc3750b154c2668584ed19c54c1e21783d2a60b13a466452ff8aae04f297ec0f50f814be614291f8a5eb155c2c552f3898a474e28586ea99fb474c67e52f188b61a3a59dcb3b0c0e17fc5a74b3b998e180459d51c788be471a956c01500560e0267eccfd09d2137c6604cfd9986138c67e448b89164ab274fc62f1cd1327e3318e9e992b32542748c9e9a831a8c6a04bf397e61e1414a86370c622e4a976d28125994bae9598742a5d334743008b509a031a943518d00a5cf2bc42e68cac8113141c304801701120dec87552e5850a19b41534d2f89ce138469752e384de0c62742c06900de028c0568e84a5bf137c6824bdb8cd219b43358bdaa5b70f5496cc42f0862460a96ac46521c92fce4138bf2a59b1a4440f902f0c6e1c12963c4e909be2e92875d0eb081d4b0e1bb92c1868a0f4a95dc6691f9d4ae695c85ff0c022d2295ccb710c0e33da95bcd730c022dd295ac62f09914a0694085ff0c022d12959cd3f0c022d6a957cd710c022dca956d2810bfe335a953c60116314a7e22e863d253d46663109198a54706ec14a52a18c022d82830c60920c14a7e8698496a53b2eec2718ba6a53706d4965528b834e0732944c1170991350635086a51a814a160dd9154a3bf1a948ef528199e6181c5b7527189d613a451a526f868a0f5a8c1c6f123052f86334866d17c149ae6b0860516dd392e725862b0c6e3f3a933d2d324b7473c40e863b2029495e31890409fa73f4c348525589d2137c66a525189d22e4a917c1bb245d493e0e181c11505478e28691e2a49b1a142af865ea493070c0e08a8c99cb051c24b4cdb99ca137c2748cdaa48b0a147e74bbd978e137c5de4ce599ca138c6984c5b887614fa62ccc5918b6138c6354c5989be13a462c523d9432137c50d522f8cd243c2916c049070548ae0758f1e9c972e4c38286311c95489e34781b51fa533c6334866b19e148960dd8aeca4430a148174341818e0d0290cd21909d213ac519521f89d213ac50a521b89e2271290cccdd09e22962906d20d19ca13c4531520d89d213ac51d520989ee119c903c04b008e125a901d20309be139451f520399fa13ac51e47158e2a1a2a8ffc5fd1c4623525b2cb6524b6478a4c2c6050e8520164c28804a3cf13bc8f351f78a0e48ba8f9c4e109da33423adc75b0f6d47a607a8480a3ab1e148ea51e789c2139c52651e583d616ca8f1c6130cde1b728efc45f1cd134f614288171a79475e1ad8db4a3ab18c414a51d389c213b42738ccea39b03d482f51a189de452a8cfc1bb15b1465677184869b1b)))) (q (q (ReplayFast.packedGroup 6 0x11cc59a945b09a552c663184eb142d388e2e38e22a95f29242738a60a9371ac48a9c5c922a54e26172949a9a6334c427284e1140134c650184ef18291a7e354869e984734c461184eb140534c627284df1409295e52b84eb1a6148f691e84eb09ca31aa92ac4e909e22812695d255271234aa799c60b06fa3ccaa56c2550123033404848338ab607246ce42898a5220ca076c28901da0a5aa55c4eb0e8552a61ad88d4a94f36dc79194a587423c3a80ac7ff202a18ec2b754a38c062102927c0c501863af2912d24f244a2d7aa50c63b0529527e33186610bb1527633186610bc1526ea1f832ea9330fd4067842908a94e9e30293a68f5349d43d4549787ee0e1aa4ac6630cc216eaa49c68505815246143820d05bd523e0e09308a6af19cc9ab511985d646d418c82092231523627791f8883319941728418a91703ac77553d58622134a9d3c1c31081455e9d391a49b6b36d47204803802a200a8a9c1c11081451e3059238a28b182c2c4511da7aa00b281fc67f0a661baa38cc2f30cda170c153871925a50a9e0ed82a683c340fc0f08fa2a07f40fc0fc81f5226140fe88e81ff228d00068a99157228a000481f4f77809e3dda415c6bb0d6e093c42446998d3220aa7bbc05100aa3ddaa44c53b0321521e36586cd02b152160d08b2ca4cf19a430292668a7b143429e54838d961b3c1295481a7c60d1404c4e239c462372a3fc2f305160b62a3ec6090b1d51e606f80e309a940ae282849682830504815547781720172702c165019238128d5c6210c4610cc3755143a28644dc8bc81f32299450e8d5820103ee450a8d5d12903f6445a8acc6f528621baa8a8c4ef0e8541fe83f91510b26456283fc5970b2a46aa80cd019027241fa815c137205516ee2dd9477161516eea3c85bb15f151ee0e081bb162916ee2dd8b00a8f3170c2e48d5ea8ef35942df8d6ca8eb172c6b2547391a202d215ac1f103da0ad4919547189c6294aa37d3b301f951b61718158a8d706bc10f4ff79fee12fc7f941d58b060752a34c6890bc1519e4bb8842a8cb0cec20e838ea8c7029c0598454a8c304b49e2c0132789517e14582daa8bb4c4c593545b82ee04b27b7d0651ede3d52911d22305b540a6032806320514f160148382a77300ac01493b8a647182c2c3527d8aae173c2c441a9835207aa63ec2031ea51d6e3ad8c7d030e289a3adc18f030a298a18bc3b3062d18661a29306872b164c1ca875b0c31496e213841b0a7d0aae02880530555495e27a851b09a9374627b87da9083210431692569083496c34547c589de417a0eac04b03a91e9e32c84d509b20d2c983476d885e0f42288c511024649f43f6472789ca1d0a383c3f51ba10f1e29493d0842f4e7c9e24215960a01f62ff8ace800b19c442087be80070cec20e805500ce05a4702932302664af439483c32636047403e40018bde097c21083e3000a089c0018001078a08543b687c4800b0f8c11385ef04be032c210800500f61c9c38387a7042e04741e34721809e1c82a2cd23303dd515e0368069049a21eaa2ac41d06760e32832c115022641921c5c4f70715514e18282caa3a70ba48e95451818601724d8c1c11361513e273905ea16b0a1c95d508f85d625aa4dbc4e90e85077e0ef859e91f71a9c35188fa933b03dc78f496b850e0b6a153c28b054d257608b87c691ff0e748d248e38a0a4842467c8cf000e128449a48cf8cfe1a0c3438679119e26744ae801b001e040c07a88e3136e02bc02b890506264c4c179877b211e42d48de859b1c71233e4bd868711fe233c4b0c4e7239923fe333868f103a1e443be944f11fe25ac40e87d525fa255a47fc49b0cfe13ec613811711fe4c4c3e380f512c1513e4a88f1ea89b19fca25c46d0a521272a24c4ef090d511e32d864d057951163be86a7050e18fc3a184dd253d1c5e38b868aa8871a14a0c865b05815106305809b0b19504e0d78220a75f02349d745f38bfa17ca901c6fb1199479e8f392029e7f183479f48d58bfa23526cec6091b39502e27a940aa80f182ca09440b8d42501a204c40b0d961022a1fc279016950f6379851f0a9550ee2718704a85f1bcc27a942e8ddb236c376543981ee4c4aa1bc287286b03c47e754338796134aa18c307016950be28d854aa85b1734582542b9ae217fc67c542984420952a13c50d0f7d3d7e0408f5ea84b01a4037840ea84701ac03784d8a7ab4f3c9ea54218ab20dac2c3541f8b1e16242ac8380a3bf13848ef4f6f822a043c7b7540f89f6503a2d5c5ab0cbd50761718a86891720742458b3aa83705e41874c95992a139c2768c96a8331a142d9446b88ce11ac8e05417861e05d40ac541587ae0262a09c55b039216220d8c1b1044150460ae815901be0862a07ce7f08ea00b29d6d3ad1925503605983d501314cf6343933c846b083411a540b8a32309a97dce5325f61b629fdc28727f51e8e0dd87a2a813089418c54078d4e1a8c6234c2b8d4a1a9c615540586d611a424b5403a806308c2718c06a807137c2748c04a80308243964f8f8d063e3a9ffc6c302b9457e17692e2845b457c1169122a7d701bc9f553fd89ce2b829fac6ab27e94fee17682da9093394c04c884925212a9e55384ed15514fe6051827aa7ef0b3c15c53f5a79e1f6623687d8a62b1b4498a8158a7e70efc26b5347814e4d1a97dd26325f6) (ReplayFast.packedGroup 6 0x44c86e40198b720e8c17d40018002028c4d78073024600641408f2a8033226400c8073014609ec1018205009e01bc034805f002201b4011806b039a02f4894912f220644b481c912103da0ac420e833b074602e42c890cd22560e3c0b482632505048e44c8203040a006433d807301460044036802300d616e4361869d0246049c13d81cd017a440c89082b105aa44aa093c20505ca049c1208011004203f483241278022008407e820300d201ac093885701e23c5c83a4127830a016c254885a8247048c17288e9030a2152091c203040a013c051806f00d2017c008806d004601ac13d81cd017a440c8969039224244bc158841d067602e401890cd225623f40b480d9114a098c10587c28033006403982c4817b028c008802304f607340014019803202ac05680a328e601cc2dc80a30502085c44c40738b721d1419888671145000e0fe820504064452000c211004607b4001812700d20084008806b135e000425784ad0206266c0a980bd0b6100060568623004607b40348021002201b400083952906141c28181cd020a01cc09188b8872b182428b4001804607b405680a308ae266c00083951f75145e742836f28490006036851700de41fc034806b0b2a164c00091068a2f145c2ca8593227d145e8b6859722810e562cb8ffa80070e5400143c385ca21e205ec06900d63b5c80980bc872b028c2dc82810e8a26ba108c003024e16e42ab8515283226bc05686250d521a142dc87410de20ac415786eb0932327a001c1270b720f0c001412380d201b40358211072a165c7e18f9b02463d721cac06900da01ac7d38f911ea6048e1148ed710a1000e4518ea1000502f645e90188007000c05e812284233d142cb8f38824702ac451830a817b000c09380230b7207ac05588770cfa0c4a039c06900da3cb40398f37044a3cf2039c22704523e52001c12700de01a402f806d00d6145c1ca884d11ca26a449089070b7a0bac7c48fbf1e823f9c7e58f73041e083410880bd083a0cec0b480d900060f3c3e183bd251e01cc0914395824e008c2dc83950cea18a42ab91e48c5325c40568622872b049c37b899b015a18a401181ef072a52ea37bc0ad0c4a40422dec06d00d63f0c6c08f8a872b165c1ca45b1909e21a42e2885a8a2f01a4036810d0c160b8412943c38146006405580ad28e6155c2d885b30cfa18921dfc0ab021a0c2a1c6c6511109049e43d8127077e02ac2dc838d133e268447c8745061e245c1768011004607b444781d31f5a07dc7cc438d824e0efc37b85b90b2e0e342df889d0156008c3a2830f03da228443e88811f590e360558023131e264447a8745061e245417681ed1f59049e1df86f7024e0e542cb899f071a02b43134395815a189c01181ef0785049e01181ef024e0e541e1cfbb0b26266a1cac597133e0e362cb806f004a004403684a9094624cc1c2839b1f823fac7f88261083a0cec2f78394824f049c2cb8987133e12a41e14127804607bc093838d133d0f0e49985cb111d0e3601280110952128c499838507363eba093c02303de3db401181ef0da60f0c7db86e500da3e9c0358f831f5a0b54131816901b201bc7d9841d00d23ce402a805f024e0e341cb9455255202ec958438d804a00441c685bd0736263c7d784a307090e3649c88cb09464d3c493412780de3ecc19d841d00d63e0c0128011024e1d1c3a592a902660e321e1c06b1f0605a40378fb3067610740128011097e145c3f787ed255237141c6c38d07860e5c1cd83db07063eba1dfc0ab10f6222c1df868506250efe1df88c10b721fc47c385ac8fe321ec47943bf80de01aca5f887b1116242c2dc88eb0d561bdc05680ab014601bc03583bf0d8213e4341898d08ae189419285b112721fc434e490b80de01ac2dc84f509b2193c32c85ad11e702b431248eb918e01bc012801100d64dfc1c348c190f623044d7488b90f6222c4d748d1a6563812460c0ad0156129c29a488b8b72222c33b80ad11a2405a445c5b90e8a2304485888111ea21f447485cb11d612bc0c788f29103004401181d300da01ac176891511162202485c0110046074c036806b1322242c450888b8382222a460c0110046074c03680691e823efc7cc822911823e64051820105023f2a460c0a30502515a445cf8105aa3e4a43dc9af0b721d0479d80a300d20044036802303a60a0412688c11f263ef4445820110f53ec6968896a9e770b0c19848c180d201b412688c091232244a2b820d10f9230646089a7041a240a796cf3b1f2608bc7de498d815a028c012801109ea231c27c8457070e0eda37bc98d0dee26ba6c0c2d51fc91fc605592648def01ac7c5806d1f8601bc7f98731015a02ac2dc86770fe21d0434e86c10dee18941df8ffb1fee135ca5e47f180d2028c008806d004616e43f8874503a63e6c76080691e8a01b47e1822927f221ec1008fcc8fe31644198802303d63ec400894b700da3f0c0fb87f1257e3cb23f8c06d1f86066c0358f8b00d23d1405582290fe236024c6d4b9131a16fc44c54bf88da136aa5ec5ef12d152ee7fd85951f6152e64478011004607b47d881f7296f074c7cd4d8d8c123632a5ac02b00520a4aa59c6090b0d026e281837701363672a2dc6a30bfe13c43a14efb8bfa3bea638c2551ec231c259acb35140a139c5004b3589d613bc60b44738052)) (q (ReplayFast.packedGroup 6 0x140c9c15117a4f64bea88ac03128ed1c1e21487069d8f13fc7634f978de63e5a814c0612051441e354864b0ca616cc31044bd8d4e12f207fc39901fd440e14882bca1fb0b84a1450e98bfa4d72868c41b26f111d60098474a19b1aec9f650c18c024d7a3ecc6ab0fb142ee147924c9d8f1bec76347eb808e48a21fbc045068a0fdc1c1431d863a0c8c36845138a261fac3a9461b82e61b6c30d5095a12a463283fc4ff0c12112c83ac36f080d41960c3818f144136d6274835b1b69412e33c944aa08f158c2ec42a78ce60a9a81ec1ed2476156c2c446778cee21dc920889a92871a343458633128540e62ab92f70b5940760f481b28d3f13fc34f501b8c1a106280cc0eb26e1405e2ab8d9ca027504412b501189da475a079c0f30e2d24963318924a01b03dca244037806e0d3c87e881d288a206a7ffcd6d0c2635c2039c0731fad3fee27c8609079a0da42074ff7885a11622cfc5550c26167a55dcc6901ee289a552c52b1101157e2af8220937b2aec552899b13793e0e24a8f82961301945844ff396ae1d7a7f8c049092a482c0814feb850e0a627f3c10905793eae86881131f553f96336868c8ddf0ba43774fcd83821d927e5c6a70516205a7e1c5391ddd110620b84408ecb1c3c35987650f0a3efa7e0c60503861ffc3be8fbfa94215b241fc2ed107e32c26d2c2ed107f14e441d4005800a20fc3be810f26251e2633882850d421d0c8fc8789021e3692783cf071af93ef62738b929f77139c9b74fb3822e52427d7d37519420d5c6644fad89d2316a7d4c6e525ed3e9e07880f5142d3e86987829b1f3703c407a8a009f33169c0f84f978cfa148c7cac61d0dcd3e4e1b7947c9f231bd41964e1d885e38727c5c12d026205dc269400b8842002a7c4cfed07c63faa7c3ce5d21d13e0e02490d507093e0603882270459214607888509c7b13bc71e4f79882213e41ec84089ee719f43754f5d86161baa62ac2eb05e631525bfc41f16fd3d160ac804102ad3d06023804302b53cf638286330ad53cee2c3855921d53ce69ea8e7a97cf4ed45f3444388863ce457bc5c715ed3ce69ca8d6492171904325890a8adf07042b7829a9e6f1a9c5c94f31987e162a1a5c34b07ad24a63ff877d125215b2796c1c11e2f0a1c96547ed8fda457489d81f520151fb63f68fbb0406447a785d11b03fa3e824d8c35b13611d661ad809e86f30de43ac4ed78c66473a750c5570ba24c62747c2e502ad15be793856e9b8b37149c84e4ba302459c16a91129c3b0d141ec4dc587ca34b26c4c029002e03f26c3c0f501e2291a6c0c0f501e228f21fac42907ea0f5249cc939209640f411290469a5f03c453a432b8d7e1b341954c83889647b25f8ccd70c0634d25cbc17723812de66218a6f286e35c2579c6fb05c60cb24edd2f7248d26d606891ea9343119c3348497069e47fa4cfc2852869266e27780f71de2121a4c8c5eb0529263e305858c8eff1dfc942498d818e47424c3c20d28fd25fea5784ef09d634324b8cd2f25be34324b6c0cf011d259e30693bc92b7196c32682b8927f0fdc937493d85c60cba49cc93922c208a48984939845e089c89343398d824ffa005c3390015110e22189db197924ce25482ce91cb10a447249278446086a48ac45511f21164485c60d090523961d888e4906f105c1cc883691f3115427f845891eb034497745ab85223de22d4c5a90b5523ce05a8281086622ea478c1f928a123ae13293e691d30e641ff48cb91963cc2472c3f108a91cfe27e849683cf079c39f87fa9197044c80648c182ca09743cd45a59b3225aa2d0c5a50b4122f6172808102b922e63028603169105060a08ffe914b2f5464182eb187922864508b9705e62fc2450c2ef05da2e0a44cd3b52759223e8dd8bd49117319c07b8a24910b03c407a89d4910313ec9ee487d8a0e101a43dce1d217521ce43990c107ce4072439c3eb07ba406a168c66305a11ff602286630cca1ff2082c04902091ff61a294968fcb10943f2859b0ff9219e0e08af28b27164c2ca85971e21164e74785931d01216e5cc844090af19841678d9a90ab215489b914d03ea3f8242ac85503fa07dc7cb4855a22e080c7d5485181ea290a427d39f278d21369a581ce8fdb07dc0fe8fa48987117c6c384c28f8b1f140c7818713791f1655e81851389082e29a82110169078678581e11eca07e484b40e581ca04b20f0c20b03f63d4a001c1e10fda000c3e281e10fda000c7ca47f185de2de23f7cbb918420bac63447ed83c2080410181f71f511f160fd8f908e970e841cc8fee8e8f005401583848def11946c4462989da2e4a2dec6a70d4623f22d8c0f729190bee30482fa8a2f117c0798480895f46ec90e91b4895b01a4035850528d90f0e0788e4a85f7140c1bb942480030bec00084af095a0f0a17dc06900d603ac0a982fa895b231c4b6806900d6137427284e310e6252ca438153092a50921e1c001095e12b43bd878525a2209c6be89b512060a1c28b83c31d2a392a28bc8c712da21cc08e82db030e0ba4407897e895f01a4010801100d6040c4ad815301ea1f1443944ada626240a1c7c5010d3d0bee078887284f71a9435388f084c7098c49f84df1279098e27184e912cd085e1438ee284231aac05680ab00de01ac9f9420b83fa08148464127860a203a091c60d23b902f6170810c80e7) (q (ReplayFast.packedGroup 6 0xbb452d8a5d200a46f471c40e596ca129c33c82e500e612a445a852b0816128c23686c90d76045c2678abb01ca197c17082e50492063c2c0424985ca0b8436786cd04920f7c133834f0afa26f44da847284930b84172878b00e20924628947d142e0d3c7d38db898a31e2c359875101e205125cec65b1fcd2d9617284a30202314255dc0e5242a04b2521c287038243a250fca4516ca290a458ca0b16ca28223f7c4ef01ee3a0a3c5d4b109de139c50d46979a46139c6ad458198f2061452f40738d2e12a403942a38cb60a449994073854601cc2c082e5157511ce1268e5700050a8e1728697173a1464151868700e611b417086c90d761b3450f878b0bb20dbc239858d0cb622c2239c69706de1aec36486cf05ca11cc5ce85270d861b3440883b51ef11e2e36482e105ca01cc1518b9d0a3214ac34b8a1f0d9e11b435d86cd18b61fbc73d83f10f16161c32d868711630b3c45847ef8d0e0b3c3f74c5b85c20b940398b9d0a321a5c3c586cf0d921aec36186cd06de3e4c4088410943f41843c547ef81ca3f9a3c5c7ef18b51a5e34b8b9d0a320b9403982e118b617f465d81b71a3a0d642fe86b11f1a1e2a34bcb9d0a3201cc34b84b08be3289c51085f1143d35d651d91a1199922c664f8fe68d2f1b3c172807308da1b34080869700521564239912718a222c234bc2e500e604045ce85190a161a5c36782a30d0e160423694230d921aec36186cd1aea4f3c9fa8c3f193e3f9c074869b099e36b4408857d081e22926d6c6cd0b1e0d3c17282e11b5a37468b08a229b5b06145fa899b18c935d636782e5173a0a8c343846d0d921aec36680130396449c93e8d750cb63f9c983869b06f651f26bac2e500e60404366858918a31a6c7b84b9d85462e462368daa971b2e349fd478b8f162b6c4cd89c895771ac46c38cc920be33e23f7c5fd228235c23c5caaf0bfa2aca24dc46d09350a8e17086cf0d860a8c29490dd0fb50a8e03986b105ca0b841518abb0f160bac17689f90fde03dc82f8be7094e1d6a3c5c2e105ca01cc186878b094e0b2408090648f170b84172875b15760b84172807305461b3c0c78287172200142858c27022e423c3c992170f160a5c08793e0972306144f7495d8ce20bcc367883b0d1e142c40e8c270f22257255dc2e105ca01cc15186b108da1b3c5ce8abb13ce452c5c84b9d85c20b946288b9d13ce129c0c38b9498a30b841728073054635d46d684a719264ed46284dad85ca01cc17082a3061a1d6c17282e105e6040416290649aeb0b94039810105c20a8c1868519058a1d6c179906498a30b8403982e511162e7414386cf184e045c744945e957719b4347861f103a206c55d8791237a0bcc3e38c510f7d0a8e1518bf916ee19c44fd8285286a2fdc253818717dd0a8e35882a3170d2f865088c21234231325c3c18f030a2812151c30d094e0b241518b7d171626667cd905e854704041428f9b20ce429c15182ef1f9e3132002c2eb051600144cc4b799b321f1a450cd730bfa359a163cbd30bfa2f72039c4a308da01cc163849b8a5236aa163c2e105ca126c24f8b790bfa36b40c78c7e80e70b8416382e10d863744186849b05ca01cc45085fd1aea2f845c380f114e627248908a0a970f3f3c30f8b869aeb4ed46ba4dd18a52374486ec67f0dd63d760ba8f5ca0cb429c5fec10f21b92de66b88d730cd22de2452cce3030e28da444c4a30bc1126e24d84a3092a22222f8c6130be12226170884f859e3dc224dc46d05ca1b3c24b884f0c9a126c89f484f8d9e1284251846d092e127c427888905ca1b2435d8f3328dd22262ab85de909f0b94170846d0d921aec366858f0b0e090439e864d0aae0b3c7f38889109e1f122c0c46d05ca1b3c36683db17fa22948b6942120ca125c2c38f39260e1602832cbfd114a45b424a837d0d9a508436784a3289a0b8436486bb23020b3c8e74c77a0ca31dc0c28a5ca39f1a1c2369423274a4fd49e785571fcd460617091cea2db1b3c5fe88a509465134236942305c21b248b68497280a0df42bb9181239f0b247b85181a7ea0b3c9d2516d914a128ca26849f0b720b8407582e50eb638848b6906f186538866ac8e2114e945b62ff82e505c2419289fcf3328f203f2509ca13031e28a2452c2e50bfe44fc62184a9114945860c78a5e914b32ec4528d1c9c8f06d4723515da2962832452c8a514dd453675384d2a27f44fc2ff82e5228334748d08a6ea27f0f6ca1551319dbe0a62897c2ed107544b60ba80e4a1cf518c0964c818a32152a5fecbfd0c061ac41728c811b2b299c689914b1ac932063018bfd05ca12a45338c3b1a2632cc452c3551335228645088a498b731fc0c78d4897fb0b9417086cf17f9314608b8d9497fb127c5fe944d0eb52ff625184a1093e180c640866918a22ff42858c27022e180c6be881d0f22316c9fd8187140d316e30190e698a330b4a1b8a5897fb180c358883b1afa20943d98bfd18b60bb46284bfd8c061ac45fe8c5b18593206640818f1a9544ae32886490cae1974a0951279f161362808c2f30f7d19be30190108a2f138428b459f8cde167a261c4e109851d2e1cf874a8def199437b4473879a11ca11ac601046944862e4948e88eb009c23a4f5f85c63d7a612c4ef1849432620e90c8921713fc48549db8d52276a474c41711d1447e29b8dc4a237) (ReplayFast.packedGroup 6 0x353434386eb0a16131422f84a11a0d17c62f885fd00e6354a2f8c345050e1a9c1888073000a0b948fc91e7094228a42728ca4868b01cc61982e117ea0b9403981890689179e318892a87871fc4601431185c20b941e183108a73174444d45179a3a17fc664450f8ba21b2435d86cd280e0a842ab93c2893717344e243c3831e01cc17280f114bd0d160c78a04862303c451142f581ea03c452542ef988617fc60742d3981e180c61d42c9a80e4cca124c11d26724c4a0c1c421252d01ce00282e50446129c24f8073030609241648a551dea29240728a0e859319a4347881d0efa3e841648d3113322802164c6690d1e209c3d2881d0f221df414382ed26262e34897923105b246fc07a8d81023e062c28784b704be065c42e84bd1962179c5844249830a01ca0c1c073030a129c172849f000a060c5258a011492361c1f2861e830714dc0c18a5514063714119c0f50c3d060e27081831332283a0c1c0e503063bd2072cef10f8101ce24f84a7000a0b94170807301ca286450b8a25030713848e640e5893e1b0c07291a118c231a45f580f10cfe147c3758287023a4c4c174922282f7142c60940e5893e129c3618c6f18ce3bd46498bf70f8219fc28f86eb023a1f4c1748fb080e70b84172822300e61a840728c6f18ce3bd45fb891f09c2047422f85171b061f4c3ee817b03061f7c96887510f0a1324262896b184a3fac20f82f507d22602072c0730da619a4072414381760b4a072c0f10466187c358905f17d501ce50c8a17218a2892002c2e505c201cc0728249000a127c0a182c9144e28944fd82871f4e4aea164c49f049208ce11982c909de2fac63380f121690b263508705242e32c41a2423398d22f9c27783c28287001424f940b022e0b841728249028608cc0c28f9b01ea2e34525423385ca0b8412480052816045c0a181850a3208cc508861f0cda2e444fc4233a5762e341428b9113c9050e17280e5000a127c28c82e1049201cc2368be71b56040418682c9276a4192002c2e105ca039403981430cce1a0c3438311000a1e4c350849b0a7208cc41f89e514120bbc70c8fc30b8212844fe453989361e4c17082e500e603940a18687000a199c350853916ee27ec2758e188a7325744f384eb1e6d126e3c982e105ca01cc07281430d0e00143418c79030a1e2c50240058492126c45886a1000a28945fb84eb050e2aea002c189000a14e44fb431182861a1c341866701ca0b8417280730be2092418886dd0dc225fc512878913ed1b8635086e109ce4f4a370ca01107e285a36ec6a104921b3c275882d25a22164370850b184e045c9e986dc90b31a849e993b48be3050c34382e101ca0b9403982490cce1a0c18886a1275217c450285b1182d17c60a1868727520b8407282e500e60924333868306221a842f885b114c21e2e52d89ef0e3227122f8c1430d0e0b8407282e500e609243338683062234346848bb10e322b5a188c31114c630dc68793a90d4e16c2188cbe706221a9c5f0431186223ef4525431189d64f4a0a1c79302860c42002ca0f000a27da1a2c88b17ed0c4617082e501ca38820a1c6a105c20b9403986cd0622050c3c58705242e1f5c72183450b72319451180f7090e3fac1a781b50ace163c63f41438622050c1a2c2e117e9050e4da83110d9e11b40a18e7b05c20b941248073216a03ac24b84a1068a284c658921f10b20de42f84a138cd201cc119c6a1046517c6367846d09aa142ca1186c912ba279c9e793f50be203a40f149b585c231e4188c18f0d9e11b40a184d50a1644bc61941438f26050c45a850b00e60b9435081170622302c33482e105ca09243678a1309d613c44da943717dd26d6334846d143a2cd460384a1092e212c5fd834f136a171c8ff8c309427284c5028a1b143b432c71d93fa942719a423684e914f228543c584a1092e212c509834f143a171c8ff8a2094f313a4334846d1b4a2cd44ff84a1092e212c509834f140e171c8ff8a0a8f270b9417082490eb5050e17280e505c209240a1849b94f235740c48c9282870b9408b80e505c201cc24d814318f62894275828716c9050e17686a112d61e4c3cb92170d664c4c0a1818f14c1126e24d8c349117222c9894be794f2313469286a70fdd2e1e60384eb13fd2d96350882d25a22d9451293fb141d2d963508abb81e247e250fc6a7177d26f627484f114bd14e629c8788936b30b46398b8d1a9922c663d818514c11b7636e8b8b17ce25aa36ec49b0f8e423c649449b97ee0624507447389d62efa124c6cf0d8614a43ed867f0491039617086cf0d8619e425380e50a521f6c124c6eb09363d72072c2e105ca01cc0728249094611cc36e84a305c22fac0c48c168dbb09245fa84a3049211cc36e80f7166a16c431e8d828dbb1a840c48c3688e728445028a010d423eea124c4a3050e1a9c12485b10db9092623982870d4e44f407a91f881cb01cc17282e10d9a128c253840b01ca092436e88b109ce1602458c2871e1a47e40da927d1b7a07043e246dd8dba03c4239c473142d1b7614391f90f160614239c18f147d09261248b8717d5092659a8f9b2065039617284a305c201cc33c86cf094e22d428580e51cf60ee43ad824908e606143c5447381e2102c41691f9237a18c41438187185e1b72124c40b1162287c14380f523f20a5c3c584e70ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a044ab863108da1f6c2698cbb022e0ee42fe8c87105a184496882da92af279c65088cf180232cc3148933195a139c2d7868d12a317f465d485998a616bc8dd82eb103a209c3c889850f4a21648da8b3706330c64104826d115924ce0038c53126e24cc5d086810ece0c24227942e92670f948dd881d0f22423c08b925708ba32ec2a88fca8ea3146c3a84629994232cc2d78629192a326c65e8faf10fa24be734862f172518a62d78c9b197a0f9443e8628921b14a445d4905800e19f47cb9158900b183486f409f89da0d6c51f862d0c5e201404f48f789c2117c07a913123d123b6172808d275e056c1dc9288919f32846008217194d22de306808d04a91bbe0038f91060e50fc19942db8dde0b6a44ace0b0cbd19be337902690fb180c65947af86fa1ebc24b4097812e22a4020849690eb328c64e8cb490bf146c70447518cfe22d238bc5291c5116be3538c0085b319f47b986e705d2184416c863b0be90d7e15881a8849707a42d740b19f123d0a003ca25000d02be76f90ce814b0cdc1af40578c5618d438b401f836a41f2003c0071129003e37d82e30665001e9a0800f0942001c26e895701ea417c48280e512dd003e2508007094a13ec00740078942001a00dc1f31b1d001e00384a5001f25ec007818710e9003e4a8944f030e217a003c01b001e001c081801d85963dc2003c4a50036003c0818007076a02c40528057001e007422b8deb04fe2432003c00705c6003c00d810302ba1294467897b0162015c00e80af1bd6007c0da8ae703a6092c49792010c4a1d4443e82c1050623dc4d585c30d2219ac40e8f170efa23b414c487d8d323dc200fc00705c6057402b887d003e264c7b7810f022a24ca00fc007003e015c12386d10c924c7c53c487d800e015c43e832706460ada43ec6bf1ec2093a057c00705c6003c00d810302ba4d5446780a500ae007413f81cd0126000c4c980af065e0b0435f86f50cba36ac0b883b310f902be08b8007015e006c1748305238223b423687c91b5622dc0b88a9d8c1241d24c9c05713262a747a981f31ea92a760fa81ff211924be00382e1003e003c00e8ae7125d29e602b86490c820af24c9c05721063d440fc9084926b13dc6d949339eda07cc7b5490d839a000a003c90d000e24cc49a49538c1610624a0c519116923ee1759409236923de47d8953128223dc9e6899294c31a94a1d4173850a05ca52dc2e5011a183412b4a4985ca182c85f4a3f8c0636d2486c01b001e3aec2508f710036003c0818007093e2432514c495276d289625493409443012499a48ffa8623e422a0c541200e23fc8d64a1d8cd619b454e474b8cb6194432b865d11c216ca2a0c5410e963fe250dcc010876303a50cc7c1036a38d250bc6b11c6d284e0f78a0f8ab606842c44a09827204dc4654a05821e430a4fec70927c5279e4f389fba72632cc4fbc5cd15f1279e65e947516152716112903a86170c2c8578312937b403407b9130936b0e644ae499980c2019c818498196ea09bc648443f84de2dca03dc41507c610fc5cc807a89870ef4261497fa372125a4aec337123d24ae99e911c923f015421292aa92272f8c64782eb1891243e72e8f87204a0fac87b48d994de17fc51b4445883611123afc75f020a1632458c04303a5222e274921a90b3314c5158189195920fe24a81008fbf044c08a905c8fa705840b18f688f27150c228478ba00a354a3c4c9bd146e13ac67147518ba214523a7c06d23e11b8605380b308b1130633284c08dbb469c8b485ef2345199e20d88d88be3054c0ae84fb27e117a606884588a1f3ffc6bb44c9a192376ca2a44c7a46a081a24dc177085e48dc0148ed087d318143018b44868b36244a34311836a4c3a178cedf0f8105ee09880e7093902ee0bb926c80e702ec03982e102f6061c63c417b830a02ee03982e514be0b94170818f1445001600280bb068a0c4477585cd05c22afa0b9c66d1e9d05169649312800b0d1414386a7062201cc00286c326261dec3ef92d1028a06240b9906f1e9e18bc3338dc509ca04748fc82db17ae131426482e90a1617a43758d5682e702ec0a2818900e61734578414586220d149898785104e02ec03982e5031e126c34840bb8176063c1888073000a0b94170923d20be314c2508c6481770d14143831100e6001417282e1044617c40bd923d189e31ac50d890f09420474631845f07d22e54989877b0f061f7c968874f0f561dc426282db028a121420f817305e202ec55543e985c201cc1a2891312f60c442878c750cd60a1c1708f4f0b862af20bdc345050e0c44002817b07d204746e28fce87d30c44039800505ca28a425091e720be28fa0bdc311068a4c4c3bd92d10fbe0a1c039800505ca1b0c16d908f27f60ba41f4817b145227bc53184a10d0e1bac8f38a3f0a1638921f4c073000a34b20bdc311068a4c4c3bd92d1050e0b6c17493fb17ae1e0c3a787df0be21a9c03986c309ca47e40a280710dc2128436e83e90ee2131c0bd8d0e8dc332bc33f86eb0a16131c2f48caa8dbb0c441a293130ef64b4414382db05d24fec3ef8073000a0b9436184a10dba330c6ba845f0cfe4bca36ec6cf0d9a0dbc79d83df0b720ee495a8f4e8be30d14143831100e6001417282e10d8617c46398a591952349c272811d26261dec3ef92d105b6423c9fd82e9178e) (ReplayFast.packedGroup 6 0x92c6038d6f01ea513c82f92e709da1bcc0938c9307ca08cc0028c0e9adf2b742e68ca0800b147c37986630c121a7c2278005119a0b9a65bc6a3285a16ba21ac5290869289633187d90ab62892651c5010df64842224c60b0905092e125849f089114562768cd68893328c2e184491a3235bc33485c304663102224cca3180e145430585cd0496301c2248ca1197e2cdc07a922e8a2b301c2dc8557194617341258d73089316e465b8515089218926b9cca1197e03d433492270b1132c607a90f09947328c2e084a50495328e65881b51945038e07193b69aaf2b1427889c0997313b44df4cb1980e16e444d86090bf62b3c5868add09da32c2581c02b19390b2630582c88497092c2e084a11605328e5868f0715692c0e125896104962c142e08c0716060dbc03e8cb90496343c0da8bf29607092c6b9824b160a1a8c6518d0f180e16e45818d570b0d35ce1748d72997316e4651824b0d1232e41678d7505d20c7c0018d729aeb301c2dc824b1946343c2058b030b12355e32d864d05812c0e2fd8d57160535ce58683e1237d32e6651824b0b82301c68785b910aa3e4c65c860b192e451265cd28108162c0a651c24b2476328a64ec029002e48e43058c9c994732e41a78c070b72092c2e08f931a1e328ca0381ec9947102c9408ca29aaf170c6588d6e994732c46514cb9849616e42e08cb9076d346e3358d6e960732c45c9866b160532e6125923b1971343e68685c31a32139c6a84cb98496170460385b9075e32e24b0c5c31a3225846a84d0d95e2139c56e4d09a36e2a2a661cd690c022db265cc58b0ab607b22e0c5c11586170c65c45c18b9a17045804c259ae617fc67d424b980e092c6128cb78d0a00042dc887703d20edc45590391ef930966038cb50b72119434290391b55203633180010b72161c35b86cb18490c6e18d880c996b1a242584caf99fa2fca22bc55706fa3132125cc070d1216e4657824b08ae16e42ab860b0b0e11441bb84b0849716e46038caf0496115e830845707921452657c42d0a29092e2dc84510c12226c2ab94b30096073412583c91fed313e6278098995703e48154ca982f214d2651cb930c5e19ac7348d1a993b00042dc88ab1576161a244c4890cbd32664bd892c992f196c326903d057932564bd802d125611c44bb80e899271a0418485250dd532462ff83bd229d321e07b8d8298f706bc12749b78c0626da63ac4f50da131ce2788cc498d7004c0494bf58d4e2fd2633c38b085e316a631cf45012651b2552c46d1549318649a94610715316e23384f71e7114ae236852b1b55268e17189a298ab029c054853498a3199435584670cbd313e0929116989b19944998abc987f01cc12a4c39849e22c41294c37a8b6298451e4c318cd2137c28692f0985f13b48e64c258fd6125a603c689180e12944f34c078d12301c2e489e715e212844b08adc982f22ec2198918980f1a244f384a5180d09262728248982713bc2708a4e980f352434489e712c212846894c0385da46fa5fdc6a10d46358a5fac6a318712e8e18180b4973f1a246ca446f88de2ce25c7c28525352a4e270845f26ee4c4a3fac2e50fe3023428381588f7f0f0c65e44c985e646f496887bf0a16517c08b838a8787279c1e18b8f05b630045d08cbf05e61fc4777881d0a161e44a2f811707162fd21e1c9e7171e141416d83c305c630045cf8a93197e0bcc3f88eef103e142c3fa906f24ce045c0758b370716056c0468ca70992298464d4a9395262e8a5cfc2e30a0a0b6c65b8b9f05e61fd480c906e87870b6c1e187f1103a206c3be878718022e84336828b262e0aa25faca2b023a329a5f4c6fb12792e3e65e8ca118022e3c5f4828b0cd22fbe07a8fce8f971f2c9724be9996630045c78a93a2422a4a5c7c2db197d23b628388ec8fe31a2c969866d17450f0e1e18b8f078631545f443c387860bac3f88ba2868b0d1498348e389c6325a467c66511c5153e275868c806f153c335803690fb46ac37447e98a06480216dc2db0946279c6598c01197a1a4440e877d1fba2b0a264c87d119e326225fc53101690f9e25f84c887bb0f9c3f483e307ba41323f4d18507d64142058c0b10fd20f741f58f4687cf414c8c883e7230d0efe18283bf147d2fae33f85311f292f9e49e945306652f869f8903f23812ec69f8893c97334704a364b9581d637aa5c8d3b9070522de17288b6971b233405a80cf150d2dde0ba8631119a1004a43497fa9363f3204ac0cd0129001e003897e8e9f001c3a748ff800e23fa495c00712551fae00387ea8593001c16442a3800e0a8a5b2c0071e61078e00381e29673001c9c348f5800e23d2479c00711e52cd60039388957b001c9e44abb800e30fa105c00704152aae003915894f3001ca1f4a3f800e50c2512c007281d26ae00393ea9327001c9fa444f800e113a4bdc007279d25be00393a092af001c6c64231800e08c2455c007115525460038b38896b001c25a42ff800e0bfa0cfc007033d02d600380b4805b001c0164933800e46e2467c6031935135e28d92572736135a16dc2db2096233a42cc16b09ad1f6e003920311ea003a318d46311990b6e16d8cbc8c53183490042db919e14a416d8ca11966233c2d788bb17421d4465684e712a2386216dc8cf0a52300465088cf0c5213e465985af126632b427388591742)) (q (ReplayFast.packedGroup 6 0x15c680410798b60f4c059810718cd3d4e192935b1e8f33f45df4edf9dbe2efa4fbc65d13ee495a7a1c049070d3cf69ad8bbe98c302cc63048ff8c3a23fa79dc263177d18fe1a788d488f315448ff84790c7d3ce65e584e7176d36563558e7f1b29298e68b84e71a9903ce31a86a31a3e03cc5394a5794ae137c2728a629c3b026470e849c9e6f102c5df4f3181060132527c4df09d6293a5d7cbaf09de13844f64baf975e13944f54b139766139c5e349cf939e13ac5894d07a6d6341a78bc67d28953bc650584ef18353b7e19286a70c5618d43518a0b01e6306a670c325177d29466708a5109c628d2670c4e509e2335252ed27114ba13c46704de38d4e1a8c6c18de3141601d46064ed1864a1a4440e87ff103e2efc79e8bf49d771e642988a3e9d4f1404a0e80df28d9389636586b70cbe4ecc8e148ed869e23b2471c4e715d91b0e35f86c3049d14562708514864b0c9425088e29a1f05e418943c1884e0f025ecc12b2815238e47189fb17de355a471c005064a16e45ec90611a1e4c146398e25190e2e4c64380050b7218b43368bdd16322e2447192fe9bf3090c6fc4bd9980e2fbc5ec4e9b89ca2f0a744cc870e853a0e2fd84c10ead27ee68985c915b924be4fd84f1125d39ee66b8e698bfe34fa712d06118e64a02704cd530bfe338a6dac0eb126933062728cc09b5b137c5184a459b5a29142768a349b5b13bc2788cc6979f36b45e749c7938e13c45654db3975213c44f84bd9800a2f645504d7589e2299a6abc00517a61724550430b885610b41854d3d8d8221f2694cd29148e13ac6854d2989ce13bc52f4d0f894a0c92666c6231011331614285cc997346844fa4bd98b862f62655c11b28c931cea038c5783d621da604c28517112f3e66484f1148d2f26336866b179d1d2e324874a976b1a9c3518ab2974f47cc66284e319fd2d2660c84ed181128ce5198b4896c719646558aba969331cc5204ac9969213a45b14a3b9792139c5da49ef93de13ac2788ba6942b285452584ed1475285627784f1199926fe62b84ef09da2852445c88b159213ac4df4a3389de13b4519461b884e186a65bc6011ac527be4f484e913dd29769388a5c994b355c2778cb890ef1a0c43b4325864a1702471c6111d3521be27184e91a510e3627a838c8b9b13bc07b9194878734f419e438d8c9a343a192c38d064a001434485b910de0f0a257c68907850e3665b83250d1200146d985b9095e0f0c2e68db511c6119c3558689078617342ab86650d061bdca5a8475052648cc1c648e39aea238c6524dc5993613c45154db3864a36cc4cf8a2a9b6b36cc19285af1c4a38626d9c3251c11334630684c0996f127c2574cb1996251c451b4cb189e2139466b49f78a3627da192c4af093e0c92347c3e52731187e30f868f01d620740ab87911f6527de8968766933f19b44cf45cd8aae35ba192c5cd095e00142dc83250aae35bc5508b05196e4b9c567866d00fa4942192c5c713ed006600c83251fd20e947fa4ba5a7ae3f7c1d1918c971b13c42728ba493f7293c2718a32925f1394668469f985a13a460444af93f6155c25785b90d3e21be0028557228a06d46e2469f8b7245140da80050b9a41f455044af895e328425785cd15b918be33186090d3d12be4fd862f10de00145d08b37095e06ec83e486f8c5e17344fd84af800a16e45c6886f09ce13b425783e50d1e207441387910f4a2a8483e81b51136182462e8b4511f6303a257cd5318f22f2c5b084af186521be643886f0cda2f7458c8601125e2fca643c6a70d46310a5c6c0050b724e64205886f0d622e3483e9245036a11f444d86091b652e360028aa090df1a3c40e87d50efa155c5c985fb0b0e226c1a781b510dd18be3178b37000a2e8483e8b7783762b0a497c1b5125e0d3c97a49bd808a5072317cdb513f6155c00285b9137a06d483e8c8717ba2c643518601196218bc1f28e6909ce2f2a4dec9bd05c636d437a867d13f6001400085b925ea226c1a785fb0c12477c65a8f9707ca1a3c40e87d51cba13b45d68cd7248a146c07586eb16ee2e3272ecda5125d26f64fd80050b7226f271cc80f0a3e3b1c51f49bd8aae26f40da8e38937b41f464389bd1c771a8c5ee4e39913618246d691cc9c6b19b470c92450d4603dc5374e259976180459b4e09800a2e826edc1b5000a371683e8ba09b6b00149cc8db5036a32c2643c34f06aa52cc83e8bac937b26f483e863d17ba2c644fa860109de321a6dac9fb0b72001444d86090bf64bd41a78db388164e64497868f09da20745d68cfb168a33cc3c88987181d26f683e89bd13e936b627784ed146d369631a847e9b2b11b459c44af841a12ba261c0f509852fbe336828517dd34f623d8d3c9b1b48744c344898cc615f42444d838d4e1a8c59246e7a3ea1b9a687c6590a36453442f4caf85ca249264ec3692965301e56e85c31a31258653c82e1065d10d6021804702b9092e340887c800b00142508005094a092c6878961239a2b72125c00504961a043548c070cc600042dc855720c21294418887703d222ac97a82a1076e06d464e85fb0d96440421a8cae9aeb13a426f8cd69ae703e407d8b64901b10d47538288800b170412586810d52301c33180010aae20c400284652176203422bc36b08ad20362ab85b925ea161c8a3880c9adf0ddca5940058002) (q (ReplayFast.packedGroup 6 0x2a144c2860314fd2a16542860715952e1e785820303ee3eda568d255170d225644a8b268b431aa42d08019076e0b6a268c83909a2259a4a7cb6109ce2d4221fc43f161502ae055806d014602b44a78ad08913122449a500da01a2c12568c00100d22b42760c681058106ce0d9865e98df01b403480a31d812b4649c800328ad24ce1928ede836706cc49949cda4d62efa3d3c7a7224e04b405983d280eb27345688075151910fe21f8c8e98bf317c64583bd18dd42e61b48844a16f484c05a49f3834e27ca70ac33b1c2a43226fcc0431bf127064e09372a16b4a04192935b19fa1a3244ac607181d14ce35485330776225256acad515f1429e3549412a12b0c7c43e508f81d6001a7d3c603199130563018bac95ab180c56740079f4e001a563ca8b0c0e2b3a4e0c4df09d22b1a3acc9c109ca13bc56a46338d161a3440e86a50c661a9c69987ff182a1d646024f8f816604b266acb3b0c0e18043978cd494b33e3c5b94a4f949e2962846c44f23dd41d623690e49ef335c42fe8d649997463c7bc918890eb332c43a4c45897e1272401c6a70d4631121a4c80306921582839d26d02ea05dc3754f8f8c0e33e2440c52f110125b63978cc8811f43ac020896d011e101c05490b693871a343458547948a151c40e881f1385300e9408bbe917345245df4873917221ca5a5cd231fc6300c60e49d593aa13bc2728b4a9d373a6c4fa4ced9876181459349d7976613b45d449d593aa13844eb4c2d89ce30b2630cc3309ce30724c6d31d1a5a1384685490f884e2632288c0d90a2121ce676860716d502c643980b10222243a266cf8f0999251e87a840e8c3349bc30c8c61128d419e0ae8093014e47023c5cfe309ce1e2a7f1cd231fc6347278cc6ab1e3133aea56824e9997332c68a835506b233aa665c35706b2332a832c8c3041a241a63ac6ab18e9333e2758ccea0bb4b3c654849ca0a33ff4237504d8d8251b2491c06f00d20f744914cd38d721aac35b80992902334a812c5e1204940ee9c285e8a0731884660919c9fb317847ec5031a04e1aa45f48e5316ba1bfa813c1630e1940964f386d69f1f0454089907290f720242168ccc88df3e3c237802c90e721cc43d90b8a01b17f457c500980520e127f7cfef022643b219cc3390be20cba376ca3f0dd9400622883a48707012c1c14cc1998232ea7ecc3a50f7d3f1e27e848299ff114400c4cd388220f52609c6e1062515067218ae0803300642a04ba5a0023f1c2f7900a875746bc8d485ef22d50e9e399871107321cc21d2cc13074e0eac1d28fd8874f3f841d39188932f2e946694887a12a265c4438fde99bf0ddc22844c18c121302669cfe1232e0e848c74b6da52a2db2660d009197d30de21d8cf8932f265c1cc8fd89827465c7ef83a9230d2d8e199832d26920c4a526c6ab09f6249228ac515271d28b655d8c9894070df407d893493a70bec1bb8b62800f001c04d486f90de334c26f8cde906713a427184f11499001e17d83770a061824a0290eb0086001c419808f0152033c1ec920e938730dc6608a2c90bf217c27884e313ad217e4e984e51679216642c84f109c6280a42ccc0509ca27fa26bcc930d0213d428d885f10b210c41e984d7005204b24e0c9c309c22702520cc1319fe13945204a3189ca138c51850058ff2078c55e4b8da82622da09bd3fb026e4c4a54cc9f523422eda4f6c1bb153127a65c689e909c627b25dccbb909de27e27ffc4ef13e13fe63518f73177d3fde963929c96f72df45c08b83013e2dea7fac5fd0bfe2ea27f5c9c901ee2b6a752c06d00d23a927f4c6a71fc918e631c84849f6303ac7d84fd386aa16ba476c7c10e5e03ac4764fcf80da01a412a4fcd9e261794a3f4dad8aa247fc6d68fd098af174462b4fcb8aaa184c9ab4c378bfe30da3dcc7b929513f0e274868c9a0f341c9b584e11a4d098e463826294b3349c2728a589f7b1a242ef4fb1869e24d243bc8770cbd3e9e1bb89349f431a8c87d48458c122114a3e4bfd88ce4f7c1c54b9b8cda1a8c34643f38bfe29820e8c1d107e62f723b0c1c122a907460e883f3064a2e6c5508b190d22208c3b0826f0376081c08a8fd283a33e840e883f3030a27d20e8cfa107e63e9c0e8860b05ca3e841f98663071e0c94348881d0efa1a241668be517120c3498982ed17f93e9e0c78bca83a30c941f98aa103a22f4a7d0c3f3173507462a885fd038207427cac5570ded31ce2e88c7287e70c94336868b0d120b3440e877d07e63c7a7c6c3250cda1a2c40e877d1e42299a7c4c3b50bc13e1e07d80f915753e0604d8d9d01f603e417d8aba9efb1a8c5df43ad80b60eb2598c60116612e4e2fe91bb10361a8c336828508f22e4a25fc533097d3de61ce8fe09ee717fc5d64dad836a0d3c2a9461589d23f920efc5550c2a077a517cdad145d3db64cf8a6e9e1b0b849d144458196111276bc62b1dad27de0648f0c92af32744ab48778ca227da247c5d110ed038e24780e288eb00a423a4f6b8d724332649c6f3192532762ac8c9c9333018c4cc446988d2446a708c1631c213cb62e48f2c9ed3139c346466784be199a288c16d0a2119de2e786769daf1ab476b4f6184da3e02460c0c711813d761d594a49e1b059ca4445f78d4e3c322a9c8b70bee4eba1a8c3510aa615aa633c0f113e1316e00b808b009243aa02bc325177e) (ReplayFast.packedGroup 6 0x6cc64f846b1e890ade04e868901d202ac15b90db09621b2c35b82e30aae198c0078be9055a0c0c64f91c526aa1f648e042b7813a198c07480ab0d0a32d490582e30a02003c5f49355055a4edc9348339008a22ba04ec0e90156155c33182b70c160b841278257131e3cac597804501521e9c1b592c312f638ac96a83c90dee027472980990fa61bfa3d3d2ad04410ade3d380e90156155c45c92630c3e1aa415b9281064a1a24348881d0efa270c22b90db0d96119437b8ab9892e0a0c86949c3918e16f479d48b9864a102c3d392810f1121be08389348f4f127c15b44f58df6198c3688c7527d2212215bc0e901561e9c27a830512320cac44d85a7056d13d69408325081622e43d386fb09ea217e36683328f4f03a434487a7024e12c23d3d2810f4e452449947a781d202ac37d84f50d6e1b2c366832f055a0ac40748c9f0df61a142ab87a7260216da3d3c4990a95187e147901c89eb1bec055855708164a04192858d069e482c27a89c3142a24ca055c68910be0b8c055860b0f4d02ae0748c0301550c5e6958cdb1ef621ba055c85f0d1203a418b8ab908160b8c9408505064a1a442ef881d103e1d0c1318c2f06fa32042c480ab08ea34ac66d940312da19a430f4c818d6e0dac1be857b19312ae617185050df6003c69c8be9055a0acc15892630bbe2e6455c8c2f8b1619646b9902a95731adc331837d0af606ca42fc68910be2ae2612c5df22892ae60748ab918071bd4182824a95730c9455c8bdfa502102c3c44b998cc6162432986d09573127c18b49bda7d20262454c5df21b60114a0f485f8c160b843d3c24f0bbe501c1104347992e162218bccb501d21a2418b8347001e2fa415985df21b617ec4a080e9001e2fa41588305064a000c28a8ab88aff14047538b98868f1a2408085df064a133218bc0e90cc6482c18b82e30a02003c5f49355055a0acc9db9269137a22ba18bd2ad062e182c1708221049d0c5e454920b255a1bec0748325068e1b2c2bf8317043e24e442f81271a82300a27ac4f5062d0d1e074812724161a242ef8589068e507c00b87a71a8222a4956834f064a087c4e1893916e91e9e27a87a6938719a4969881d0faa270a15cc31d10260ae259ec3051f210c5ea0590e7190103a607483f3064a0c5c71d8b3d1fee2efa59ed44d064a03a41f9831716792cfe7fb8742919f1bd44674b3d975a2f2c5f289ef89d2390a18bc49f062d0fce7b98bdc862f03a45db8c2f175903a6074831707e619b4192935b16790fce1f989ef03a20c5c27d86630c16480420583250cda03a459ec38f042a1a324b6c96d09d2137c59e43f3862e03a4192866d25022ed4346838f95e213a4567431793de140433683250cc61a2c40d878707e60b94305838f167e07449f484830ca602644c7914505d22d74923828525ca4a641a1929105520c7c18b80670842058c729859106812cfe82783f393de0744192866d0d1620743be80e9160a48ac17187910a02055c08b8a8b29222ad2074cee9167e27bc0e880e90a0a0c943318bdf0c164804192866d0d16206c8de881f0a0a0fcc6128cd719f638d46074ff98a0a263c7c3944087e7354c69683f319c53ba607489ef167e074428283250cc62f7c30592010cda1a2c40d85051e16309467d84c9181d3096336868b103a1e442748c2497bf19b4345881f1b4a2d566c1928116c23ba45a24b3f893e03a24b6cb5514c22cfa0a8c67f10f903a64f781d11ff2182c33190b527d20c94336868b10361e1c5ef8ca3103a1f544b69201218a0d3c4c786590cb6156c2ab90fd114605340a880e92185431673d8f5292db4d6c192866d0d162074305828512da0d3c4c7854d0aae432440b496d864a19b4345881d0faa43144b650c9864a19b434588230ee6433422f8d2321923322866cd451a7e3f2c69d496d92da335a862c3250cda1a2c40e87d5218a33f483190c9864a19b434588230ee634746858d031f9630c468c8539266d39ee28b872f1cf52f7e04c82e925ca4a6496e8bdf1ca543166a2872f1a45430e305855b1576021c87e50b593de3fe427d904f0cc6182c0e89201260a0c94336868b103a1e44612c40b0cda232470c80eb1d1e045c17787c71849413e4f784fb0d56182c331848303a13fe68278ff90cda42d27fcd04f13de3fe40e8504f864a369482792810cda0c946c18f6996a23da45b0504f8d1227bc0e8904f03a242fe37d82e30d122d8e1658b629ff31404171866d064a1a2c6d2881d0faa1f845b78b4516a23fe45ad504fa85e1dac165800e9ff3471c80c87c09c6b0bcca134b9b81ee234e469904f0d152a6631a8bbe93df27bc54c89ef179e0c9471a8d1d0a2e2e6a71ac66d064a38d4345881d0efa267446c4e3593de2f3c71a4fb781ee0cfa7b6cb51133a27824f7c49f064a3db44f78ff917b93db63368f6d0d463edc3c4c789177d41d62e892f4820f36240834ab99c862efc3538ab89f6f3dcc2ff8285286a28da785cbcb186613246ad4e5d8e86390c3518cf6853f09a414f4b3b852641d2563cac7167536960dd92209677329472e854088ff11fc59d8e431a4533566d2874296b327847908b1896972d2c63240ab8aee02ac55d49c39386335459d872f167a17fc5ac458b8bbe162a63ac6fb18e92c469538bdc950b180c3028b1087d30fa454249858cd21a84969868d103a)))) (q (q (ReplayFast.packedGroup 6 0xc5e348881d0efa207c24f848c81e71a2404a82cf064a02ac07985d101d21a1429c86cd24c6459c2ab861f04fa45e489b9075069e3a841a38fe103fe22444698ca481e703cc3448325062e12c405580e90d0a147c45a851481e702ac07985391d42174483a80950d1203a4192827d059e44dc8bc8689059e1b34365834f0ba21a142ab8691103a1f547f0941903fe07a44998ac681e70c9405580e901e6198c2ab8515196a1f6428c8f6288eb13b41aa8a24868f4a0423a4317a5022efc5f983171b0503ce94080f3068d11d651282b8868f1a4440e87d5153211fa15cc953177d0a061278081050102ae04a80e90cc61a241a380ab057211d21a3c64d068d11d605584a108e9122e0dd912888eb22a41928691103e4a045aa9305177e2fcc18bc1bb176902ae04a80e90d120c5c05586810cc6177c1a3914481571a242ef848b115202ac94080e9062e1a04192869109ea207440f8c2f0efa0df41b5897b08ea4d6c246447588ea2aec628448b891622a49408689062e436c2c586bf0d9620347a9448b812a09f434485df115202ac956821f069e0c5c19286910916207c5aa89391b820f1a246cbbf280625b49ec89c089171a442458f52862f22a405580950d121bf428b88d9012a22a4192848d1406500c18b8c5905da336a501c325015622a4074851708ea13d45018abb0d561a4440e877d125a0274539c28321a624d246cc5050c160b942ef8b988a2f1a244548095064a02ac37e851705ca293467e8691103a1f546a0860b177e39ec1a790da915302ac28088a910f650f2454c49f094a22a203dc0bf00f522a60558095064a1a2446c860b21b6182c172850124164edc454815c91b32d2c2059281177e13b46788233181d1e2660784e3185102ae19280ab012a236424f878918ed2366055849f012a29cc46c8ce3031231723c4c6a30f1129ce2ff8c76868f0b3c1a34a25944a2074345862b1d3d28963ea8cd492a71a9c3518c1a9283194c2c640ab81d20c940d880aa8ebf1a1c4a041b18d6206c2055c0ab22923b7a055cbcf0ebe129426b80aa8a8f1a442a3875f80ae2efc35286a31efe3402055ce43177e18ac31b86a31a3e02ac2e68a7281e72efc31580ab8d1620743468e5d1fa6347a04ac0e9012a02ac079855720ea17447508539228a1d7a499c86b11a70d94331897b1c4a22aa3afc6cb0d6e0d941b886850aae0b8c331886b157a25ec0718e2502ae365483340f3812a128407945338cb23e1c81540f3815614cc074875f060a0254469832501e5234e30586631946194c15c475f81d21d7c45cc6f504951d7e299860b064a02ac3af80f3a60a102c0798bbe8ebf0b8c3318ca318ea26f2299c0e91806025419284a50a2f4c14246d2811e6d0d1e32c865317390ce634592d31a3502ae04a84a10672452404a80ab0a7217ec49940ab81d2300c19c832501564524079d1cd0a2d02ae079862b01550ce625280948573263c1d991448363145c24680f711b103ce5e780ab1c8603ca04ec37d06d628b204ac0e9013a02540d886a90dea0ae44a9827f269203344868848857303a404e81b111761a2415c860b04f2436c95690fd00d212fa15cc0e9012a06c404e89190d12198c45d8681060a1bd435491ab04fe155c066890d0a6620c4a438153276e436a0d8c09505c6027407483250d120ce4282875f0c16436c1be836b11724fa40d8806912f60ae422b8f948573198c2ef86d710260d1a0d8c60b04aa0ae42ef81b09173182c86d836b06fa198c3558475118e119c8618abd18491d7e3448095067202743af80e8915f141407d815c8ebf1d7c45780cd1c9e024c07d8008915f4d24424c50505c651b40ae87d381f247023afce7314061d7c1b590db1bfa39cc3af846706d611d45018abb0a0a4eac2c5868528da133c24e475f940625ec512452198d615fa22bc099063e4a6219cc6890672025430590db2416115c258448d91a6145a22bc60b05c6198c2808ca318ea3dac49f809924d24d5219cd281064a0ce49828f368673027404a876b2406146429092590afd0ade28082e318c5025604e80e9012a155c15b8279131e2cbc19c82b98c160b8412a806d0aae263c34286631e660dac4bd90fd264231449f48125035e123415c4339856e182c17080950aae263c04e8279165e1e9c12a42b7812a155c04e80e9064a198c34492630c3e0adc3548e730672115c86d86cb0d2220743be846515724b5219cc33919690d069d9875e867303a409382b7a5020c942058789093e102c9408325015506ce26e8bbe812b027434480950c160b8413c90db0bbe2cbc0d9409581d2300c04a832517bd025624f8689012a182c17088a90bbe06ce0d88254812b4a0404e8095064a1a242ef8de301572f3c5df409d81d2198c05585570d0a027417181b30c16093c12b898f1e56021c3d3836b264225ec628926f056e11442c8892d1ca64a441a192d70e66019c813841506810ade2828fc704423fc49f28e8e83670274171868903660adc86d86bf06650ade07480ab013a0adc19c832509ea11aa0d9c09d01d202ac15b83390d120c9427a846b21b61adc35f92630a0a0b8c34285570cc60cbc1568303056206ca27ad281138511ae1be836b0d0a155c4bd8c5124de212422b92630c3d0ce628282e30d0a155c331800f1a722fa415683030562498c27a86b70367) (ReplayFast.packedGroup 6 0x26fc7218bf9144e31a464694a91e4e50e2083c10705450e36332885915a2119c1c688768dc70d3c24f920d106636d483745418c06454c002862b067e0d3c0758541126a35045df45418c060014315835b0a8118b600481d08c57250c316862b1d5518fe31f8934867f0cfc31586371e9d19ce4198a2e8c3f13dc5fe41df8ce6077a30dc6a9119d144e26f8a3089eb1a8c6484345885e0d1220cc0a312c10b4e135861a854713dc4d0409f851e0a8a004c09500121aa437a832505a60b8c04f88bb0a26187c37185050832091c9d8809500120c94169809f0a26187c37a86a90dc61064123827912320b8c45d84f510911b8e004809f0a26025419282d30c3e09e417188bb097e008c034886b0d9650a227ac4fb0a5e13d4479461f864a1aa413f860f26920334467890d26b615fc67e85b18eae2efa289c0090dea027c1828325127a0b4a04fc009064a0b4c04f861f0b621b8c13c85130c3a24a2289c0090d521bd404a832505a60b8c04f861f0dc61a242d8851311b20c7c372830711461f6c4694513863e09e4372830705c604d43698315096639c449488f511fe104c2ec919b232e059c29d851313ed1b8e00485b1013e0c9416982e30dea1a2479586e30c3a0b2c37746e3812a002419282d305c6027c3448f2b0c3e16c437286e30bb207c445a88a9155610b43ab935b2406203434482ca916b188c21883c68b63002419282d3013e187c2d888a9116a24a618382e3147e01ac034948718e123662828419048e22440ac48d38eae0c9434485d91db63d1a45ac67f0a6242ba406d143101922a61718f5f01021b2ca43889182ba037c9f8461f80120c9431982d287d30b2c579409f812a002419282d30d522d0c04f83e90c1e233c31983070dca3d4c2bf861f240518ce17186890c2b0b2c7c843e9a89a002204fc09500120c9416986a90b62183c467889119fa027c1f486a90c1e233c67e935b16860c94319866d0c2a2dea319ccfd168618ca406c9c1143a1a323dcc67f215d187e0678dc9056e004c9f844f5918e21aa04fccfd168613d43d3880d2182027a2d8c0090dea0a22169c0950b622b54169888b0f7116c604a85b10eae454a169c009024e0b4a2d8c00905a6025409385b085a70254169861f11162b543dccbb5177d187e169861f03823b5ca4d87b9182a1d923dcc2d30c3e0704910461f812a16c690c875717ea2efa169c09505a62b542d88bb5093e32947f2870517ba2a543dc8a968b632b544e3861e85a7002404a85b107ca1a2c40e81c10efa4c3c16991528b63025424f8a330eae2fd461d8fe5050e27c42d88bb2912320240044873a74e2a2a406ca7d1fd229ea3d3c285050e2a422fac80b0be91a7e0dd8b6687d30fa430fcaaf1fd22a6a30acfe528f617da004c3250011162e8ff847f903a206c1a79444801311fc004858b22a62c322c5c60319f511fe00480951acd002604a92d3103a1ffc00487570b1611fc4f786148b171d5c6a489ef19d111fe619912115e1002623f92d3103a1e443be87ff00120254344861f0eae1a7c61d8ab50382162c3ff8fd10ae60d5c2558bfe8d3f140437d82e1262603aca0e8157022e25ac1748be9048e106425590248c3f4b4c40e87ff0d42187c34f85170c291a7e56e912103823f4460d461f812a1d5c6748e4309da344a28bc4ed0a2d1856567858ba24207047e88c0c88ff02543ab847f0b16454c567421d8cd2272c10e8a6e8b17454c72184f1139511fe6748d7508fd145e301874288ff19a435087570d190eb68a98ca51c85027e5778acd013e2b6a1a3c3550759002604a834708fe00244398005274e454c547400988fe0d1c002858b24ce002453f91211641002604a849f000a499c00485171505002604a861516860014969881d0ffe0704494857301d60d3c0044615893e0014933861f22422c8430191528b170d1c00292d3103a1a8423f809524ce13d41f488d289eb2d0c8a9447f812a359c1a38005012a1a8433492d3103a1df45b38b430d1a11fc2c593d90d3d11fe04a849f000a4b4c40e877d116a2d0c72193d916910d1e192847f012a13d41a383e90f4e499c3508a8314fe185453d4347812a11fc27a834710e607049d38ed715921d921a3c09508fe13d4969881d0efa0d1c350897e89eb13d42c587a689eb22a4969881d0efa203427a8b40901b4b4c40e877d0cd21a8440686071f8648948aa8bc6901b2d7c274880c8a23109c288447f9122025424f88d915c22a3c57e8ad315460d6c23f89239e4e3a2a46cc3e90d424b4c40e88b524ce234e53f8a8109da1d0a45acacb15b213b44c248a997aa36945b54891912202546b393a716e9224624f80951122499c969881d0efa13d43038e43250a275a448d2d3103a1df4448834722a522465a68b4109da20365a18e428f4f2a3c9d38afc8c3f222c4c2458b95da2b2c28bc4e9130913d69428ba8891b07c442a447f951e459457e43478ec22a12189d4b511bd0a06552831281e7070457f40e985c63c6204ac68901d2025405580f30502155c799898f06d631bc4bd93cb1f290a06055855701e6263c3058539012a01cc9569429008a1e9c1408cea862f0b9452640f381e60c94940834726b60c5a235c88712450d1e1a380ab01e60c94348881d0efa03a42ab868514e631421a3c0ab01e60c9404a80e9250209f4235849f1385)) (q (ReplayFast.packedGroup 6 0x2366305855b03921632469c6ab09f22012467c687220522d633088b491930ddc7fc48b58d521bc409144f59ada35dc6a18cf909ea35c2457c2e31679222e233888a91530ddc422488b8d561994904928a90ef15dc29948619662322242fc5870b12012c4954849a7ca4d52419c5070c124c5230bc5070c2d205e1b4837b12f520365fb823519151fae6ac87db89ce34823e5c7cb15ae138457147cb89be41023d4cc7909ce319239fc1c326d11bbe4a384508ce73624234463f8d7e217a2f9c52f1175172628280fb144240aa2e3cd5d09ce3492181c2e306060cb22b9cd5909d233e22b4cd59186e32f22b3c8330ce6144c667455fa7fa2bd2052c7a9014914b63068245020d1486036806904a5135e2af932128310e1604388ae804b00440128385284912be3be87910a81121604682e50a0e37ac31f8158889b01340e84405843205721e3c44d23ed01361e3804d0b8e158c25284ae878f01342e38563095e12842e485631aae46ec40e87d50efa27ec68680f520c6159c86743bf8cfe119462241458a5a50ca081d0e12381013609f86890ac612140818665009a18341df84ab02890efe242813f009a1a4440e87ff1bd603ac1df834f11aa1df43a681c126262aca1dfc13f020612140268439275e10a425085e90e2908761fd83fd1ed6328a0a2d0251945013602681030ac649ac0a28691069e20743ff88d50ae63f0426b81c1164a148458b41458206121402c80eb009a1a440a281730439051640e877d24ce5172026c13f0c6604fc08184850dea0b8c3448563060e1284257840517d60efc4a8869101062074026880b01d603e45f083c705120ee430885f3028a3f043368b16880b1194250861b05c651342eb8405033e4fc407c804c880b141c1718159080a100400c419f8a0e10146724103827e12142b4810305c6141c37a860d1d5e18a4046871504f237aca3680df0dde28fc0cf4715915a49cc52d41459f82051459246ef8a621512081c689027e0b8c2b486f502061bb616583328dc714b430e893a820704fc24282e3020609fc041921301a247dc026863f81be4eda081c63f0ad20c1c09f848505c6158c362827f0106484c068804d01be470408193b7002a102478b9105167518fe09f82e30d1218542b4419f8b161bac0bb819f2382133c206462d8a8e1faa2b4c13f090a141c2b4808d0c1a37aca3680df05c618b2318d20511ea4d0c4b3462da822040c00a94288c570ecc1da84388ad315a42b1926b08164e649d38f688b17192c7b34569890a15a409f851f088f34e437d92031d8e241422386ec8ad304fc24285070d12158c2b4808d28da162c0bb8b1f0a0e0234a3681770c1a34e4267908c8b171bec901844b0bc2409409182cb1db115a685f813e8a9f1bec1718b62890b1a4440e877d001206d43ff84851f7d151e0158f748a834c4c80c896a8a434b4c40d8787103a1e4433482f30ad200dc3e5872c89c72044a08447382ee18c215bc2b70a42470219fc1cf001104fe0e88325027e0cfc27186a30bfa150433285030a8e153c30692010b1619b4239458b8a8e0cfc2a7860d0a82140c3329201027e138c2a885fd0d4647fc1a7868b103a1df419f8503253e205c1428473979a11cc4fc454f8a8e138c2fe86a3274e153c33689cf177d153e2718547274e15042fe86a30ad22c8c2a789d08ad315442fe858b0d15151e24f854189c615042a38b931df62b722a3c5fd0d46151c8a98a968a8f13bc7db454189c615045c98a468a83279414390e9038226ea271c13f09c61504332833f0c1a140c9008be524420704586454197ba19b491088c903823faa271d3a716324da491044d7a74e2dc210ed3a7163904fe10e86690a8247fc1a784d725a60cfc2fe881d0f221df440d86d30d42390c8a884eb027e151c78584e28a8f1994170860d0df6472c39f8c7501d60cf474d413f983a2edc3e3813f262508762a085fd04391506969881d0efa2f743b08b0489e307044e444d7a4ce4b4c26b881c89c7138c26f84e514bd138e69684eb14a5135e3be8b58890b488460a447f8cda2e3c083433f88fe172419f8ace88ff041c0da9221020e06d460a8840875b0a1c604433f864a041c0da94a2857320743be8791026d041e083809505720c941d6849f24320cfc0788107012a48641928f7d14c90e363528bbe8573041c04a8a33173d0a8e1ad8484820f041c15c82a30c5a0eb40029153071a1a9c4458bbe871b2b441c6862b1f620cfa1d6c0950ead0e3642c8bbf0d4a301215cc49f05470ae48a482a2857318b400282b905461ac450a84d70a8d0a8e3168107000a0254151875722a60cfc07b8ac4854728d42fe82a28573041c316800505721ac41d642b9a5a620743ea877d1c8617f4663820f14690a8e50f89fe841f03dc14d85691b41041e301862d000a041c3548681041e0a8c271838d057220cc52e86911dd6207407587ff0c7d0ae600284d7223e294434591ff0aa211fa151c20f0c0618b4002833f0c5603ac1a789351e79083e083862d041e13c427184ed2292135c51e420f8c5a0014301862b06b60ae2083c62d000a0024107854109e2041c37182a323fe19a424f920c8547127c52e4107942221640838a0a841f180c00282a322a615049d384f109da291450a8a0110ba2184334907b05da083c777878d0e2a059c48742a38c06) (q (ReplayFast.packedGroup 6 0x194c325865507b6182c1118a1706d2519c94892d700a6014412b86d9024a00e41f8906d0f7a1ccc923816d053d014699092d700a601b435583db044624fc04283fd047a02641a187331ca6105406581f304b6014492384b50e621cd419d8b7f02da1cea028d0d115d2047c55a400b8ca63cfc35d86ab08b2182c00582550fee166449f812480171aec35c860b0b065094005805104a60f7c208842901a202d2028d02708b2182c0058085044601440af86b90b06101c0b09331248d05862c1871128ce4a1c18083a704ee1cc416a8eff0b51057e35c8583080e1c2c4bb891d02c2491c384819d02be3adc75f8e111d6639dc2cd80c91369057e923902702bd0586355935882bf160c9528977123a0f6c1d386670e65014638592610132519c9438e5306864c0c0b080c7248e1c242f78421128e4b5a005c60b0d72160c22c8977123a1aac1ed80b302be079401490eb27c60f643858179080e4c0c38892871ca61c3439a8343248e27f40ce800b018e0144925873a83cb182c35c8583284a116435d864b0caa1d2c242870b069a079492e832e869b194c32a9261069907962c1870b12ee24742688977123a160c3858ec901661aac3548ca903ca1cc438883011eee1ccc20b88d111d1134635c86a907b614dc2a5941b0e62394c1808f77074e1ccc13b841711821f32242c5830d7211641ed860b08224c0c92386d90e621c44a33928700aa109401d82650fe5116633182e5011a04ec6f587f101be1164091831710664fc49f280b319a6088441c44599bd60b943f880df00d604ec0468459090a1ad46f582e50fe2037c035808d0cc613443a583691ff64ebc46f90691c1513466f582e50fe2037c09d8a5b0c56296c17287f1090a1ad409d866309a2504a242c6b51bd60b943f880df00d6198c32786510c9a3cfc2428957131e1a4c1b78b390bbd0bfe283896705fe134a315cbab238112162428deb05ca1fc406f806b011a1d2c1b48ffb275e41a48e044859bd60b943f880df00d604ec0468459916e22b43a58bab1ff6470209dc4850e5a160c21c93af0852072422c85070cc618a404682e50c1637ac3f880df0e963fec31591c127e2029c0bb93010dde24544858af30cae09a439a813b0581121622c88c905ca0234242893a8e5b1cb422cc06f014602b469c84588e5b327417289291bd6037c3f8445992ce4ebc1b78458863337ac07593130ef61df496887a106321cb2472c2ed011a23943d0877d0f224c4c85e896a91cb48c413687f114b6045c72348078532201c3c185710c731eac31c41438b76467209dc5010a160ac437d82e305862fa490180d10ed63ddc2f08223124a0c5c04c924b204e088409d933b11ca52641ed87110db200ec0a14a178cc6163435b865e89c7223421a84e31092074a1c4c0f5142e0e22271c4e3039d28766de844d1de901ee8cb8e31232601ec82a476d899e1db2417c015105d28565f18a09809a2f4a500c1cf0b6e39aa4ffc435039927e60018b0a910f221c11945b7a49216da415d349065d16de57d81bb16d1165665b8b6a84cf099c8468c5484d34a6435586a904d22d7490283c926b20262134c9f90466005c329864b005200ac134812513561cc42db83a70e220e6c4ff426993f24b5c923826900a608cc0158e530b2a0d0c1108421250e20ac063819b0bde48e481382231611165692392d70ca6192c00b8029005626ac2db83a70b2a27fe54486d693f300ac0f549f78d1242e404a493785c6198c35486f50c2d08ce11989ff064a32f2119c9ff197a300414382330b5f06d48174233980227fc1198cbf05b616bc5158cbd126e02549e089f705ca23243178ca1195a2e54a2749f796ee2cda119c9ff197a27dc4ff8cbd25a620743be8233036a4c3c600423393fe32f43348095180241bc075809b046632822d7ca0113fe32f409a89f9020e06d46e285af1412284635991d50d1928264fc8c9b0bfe32ea500c9ff197a04d44fc8ddb020d27e64ff8cbd13f232842778b9b13fe32f44fc800514022e824fcc9ff197a0c9409a89f9196627fc65e800701d63bac6004a0589de2e6a501d0912625280665080f713fe0cf465e49f993fe158c16d8cbd13f232fa4ffcc01094e0a1c33085af195a063c62986f90946328407a84e71dc647e465385fb01d2061c51549fba6ce188a457c2c3115d27e66009121158527de16d8cbf0cd232cc6008f2d1585083e3ea877d22a213bc10749ef836a0022153c2f3054d17ae13785ea93cb06d478245eb837608d42f593d8920b241463f49d79f2e324c05a49d18f0a1e5c09b474b8396072401645a980ca09944ae42b5856a16a42d382af0e951eb61f5872b87321cac3d692a9066e20dc1b08591208d16562ca81fb160116066e881870b01273e8cf8b4c938f012c02294288a3701a4037840c888f146c22349c38c123d324ddc663137511061cc8440814350a4050824e9383004c80449bf91be0f424ddc609239102ae05589a786ee51f24d0c09b015526163608e648f1b00143c6494780a6251a4bfd065135125b64d48e911185252e4a585ff134d241657c826f16cd20e641c88ac91572414455494783360984584494385ca404a49dc8d9125524ce5048e79210124ae3059428921f198c32c86530ab2243a494d407005a072c4ab490f8d0e25ec7f3490583da233a479ca0521fd) (ReplayFast.packedGroup 6 0x424035806f0002464c8c7911328ca1ed48fe87fb21c5042633180e30aae000c0d08c57253220c416481d71ee1038e91d80039f2602542548b0b0006123c29c86b71d42198c2ab84a91f26025413b868320ea0d94071865d08de07a42388a290039038e55e88e0800708f47c980950952000c07184a119b1000e33186ab08da06ac00186210fda07c43438108800711b4355867f0a52000c13e816105d642ba001c109000506ae308850f05121afc2c4828b0ab607b400140e3847a3e4c04a84a901c6184428781ab04fa0b143cc41ab89523e4c04a80e30a1e19fc308823d000606ac37481f105620c1421f8fc922f2080c89441ab89523e4c04a850f04ee1afc37a858f141e0b3c10340e3847a12a47c9809504ee198c17f800305be07c40f686210d0e188c00a80270056156c50781ab0d520bac2198b65145a439435f86cb0d9a10fc3758be10562038c9aa8ef5213d0bfe7c98095095208f413e93850c461fb40f8891909e90b7e16f82ff201607fc89d42ff840a08047d242eb8dea07c418291aa85bf45ec7ea820322650b1613e8919063e1232145c27d207a1e6418f8854847b12a47c9809504ee501c03991450c1619342ab81ed051608f412780cd161621540b086110a1e07cc167416190aa1fb40b08621064e425211ec23d13f10a2e305940700e650a213bc06d00d208d43058c3e846b0004034806d1ce624e4461421184fe18fa103c8ab03dd07ce75d87b883cb361c8584197832e23aa052c4b307b100ee474803b07d602920e3c3e307cd067674e862c817f016c1194079817e216c03c4143941e07aa095ce011bfe1b42094c12b02521ea463081430bd6343209dc1bb103a209c3be819c82574c140e3813b040e00140958129044607cc0f2855f274e4c2447189ce83e7071c09d8207000a04ac13b92d3103a1df411a41c7840e07cc2ab84dd1a522634331812b04220b8c0948223038e48e421a8992838f26340f9855720c2182426e8663040e04ac108813b0b1a27dc0e3420782760c94094828b147641f40dd8206851704ac094813b18c21a5c79c8d8d25a505163318616825707cc694898d0252088c09d84dd0d6224dc37a86e3064a04ac086804d06d22c4c0a2866d0516083472086f50dc61e4440582d905be14bc08b90b682571bd417185f3060a246445d886b016a484c041893d0256133c4d188f5276e10220f9c1f31a1909dea4d8a62846b04a4358915327b20da20f9c2350276526c0f9423598c234a449b8697027604a411a8d510b864b4c40e877d27b108d669489370d2e1e2c094813b0d62139c6038d1925a6050c40e820d0aaa17d209dc13b0fd634a44c686ab0cc60b8c37c8617260904ee09d81f2828b351c2738d10827734a44c684dd05c61aac09d8ddd0fd504ee3f58129038631841438143041a04ec1748694827704a4106898d038613740a2826d065604ec7ad8781022e1dd49c08b84840f2bbc2738ada83cb2ab42738aa8828b0a1c09481c3132208d209dc12903860b0c98791650275050e68e84e71aa504ee5be84e7170104a6162812912e2081c6949305129e04ec19d8d068253253c98282071a5213740a181290c51050e6948207260a253c26e81430253191c38a808d0c1a0b8c13c87f1282204a417f83cb18e1050e26e82111a52051410386ab260a253c046860d02760b8c78c81430cb2196c3268b8d034e0884456904d05fe04ac21a90052209050e98284b909ba34a4103894f260a183404681450d5609dc10881e502760b143438aa514f222b499090a31c661e2c0a142779026250a0a2c145040e34a4982894f02760b144b8804d1a0d0516982894f0c1a081c69484dd04ee18a47578647028a220453c871484ef081c6949305129e04ec162827714c601342e34277858a081c13b804d0fd509de1038d29260a253c09d82c505d62c4c19286690d1620743c8827706d330b460c427785c609dc3e342c5929e4c1410388d31319081e103930484ab056c10490d6840f081c16287db04a90b16162894e86771ac41cf42c586761ac48a98d0c84ab081c4a7833b058a0da46aa8255050e219c874439fa2a61f2a1b4c94f06761ac41b4915315590a7e0da829e86d3081c4a78d29058a0d365ca8eea867734a422c81f285d734542738d4a858b0c943f5429f972a4c4c3bd92d1050e0b9445b820905be09de08b87f084df0bac18c4255983e139c61a4207929e34a498288b5040d094e46c94070baa4ab2103cd2905ca13743d48c61040e139c4728d5a840f0b944728d2283e7344c2738d4883cb18c438a41c786f6264a0cec29b04de1d8c08a820682db0c1c81f411f88b2269c6c3811e82c31fb44fd8002823f51f430594070016198c08f82e10da2100c87e415fa1163d940fa9096823f198c305800b228a226ca3e8459134e04041a7864d0cb2047c14e815f046605842e28add156a266c4e541619a3231044cd8a6c82bf182c44d94070ac6422c7b2815f21163d94019822303da425c0ca81c70eaa49fc39c82212139057e0fa903d212d047ea2c82c503a2215434e8b0a807301540338e148017194c305800b193a161c1b7803907fa014639986d704660e7c39840398d56194c32586a90dae313c1f883d90e621ccc218839f0b5a3304923400b801600e40e482208073002c990845912ee247435d86ab0cae))))) (q (q (q (ReplayFast.packedGroup 6 0x12a445c827d836a09f409483750bea18468e692e88beb04a45f943758252200c69092af0bee4db4619427d8aae072c167890e813f062c1ba84a1013e22ec48684a90cc612648728283036a0a543c2882704fa101e002869084fb06d469088f71a85027e0e5827d0952011c02181b5059e027c2dc83b50576101c21f9171213e45cc8bb9049007703d401d44078d2220743be828305290dd61ba92390c1617d4203923a8beb0dd40c593ab091e17d425493968beb211c48c45f3982e1bd44b0458594f20cba1bac6a90cc620c4340897b005a0684160418b8952062c1d9800282ab10fc38791e102aa203459943658aee000a0c5c37506ca25ec35486870cc616142c1857d10be197c0d0809f059e0c140c545eb9ef250ac22c92ae8bb737d46fb86d08b8f1eb417e45c3834222c22d4d225030e053a0fbc1f718f9166e080821916ae223400581228b33248c8b2459781e203d44f5458f89ba20122c4c4ed0382180c1ad88068adf223410c43fb87f611421e9c3d3224d01ee4cb807a8abf4c4c619408f8ce6023a27ac467126a0fdc26c44e78baa1d021c4c359071113469878c32898f2c540268b1a8983128c09444b5a5b20f4a246c2c32531122e0e0829b0ade18e43c14489a3c217dc359826d036a1e5ca00824e890b070403e44798bfa302a223c2e10016130220cc501195d0e660da80eb013602521c7c9a7202e12842ef426f81c6121203ec0e3139601f40c38af0842b038c2688abe81c72ad400fc07d01c60e3c00f80eb0d4e0a1c10a91f881c7007c075807d15e2106455080e30f0a209c8dd8b0b031e2afc13784a315b909be03e8af108322a8400f80eb01c61e1441391bb16161984273826f156a0a1c7718ae90d56048c54584770ef64b441cc8b05130e2c32137c41915422ad4353801f01d61be455f826f1a124be220cc07d15e2106458584470df2063c55f444788322c2c330801f01d62ad414386a700fa111c56e812901ca2ba435581231a1247e2223c48b08332ad400f80eb000a3baa00fc4190916007c55a807d071e1a9c22380051542386483e8ad5036a0252223c6a7177e1a4456a881d13ca025200fcab50832007c2238b0b000a1a4440e877d0f224c3c0da809b15f21cfc0eb8484888f128c20c401f8832122c5508419089a2be400f809a88331064585807d15ba108609491cc85e30bc478f441995ba01f45788661025203d40c78187157e272c37c8421161a106457480e5156910663508418884301f4578818f157e0e664578398883303a42fd84f487332a8456e934f20962ba201dc3990075050e7cc8142870b0b941c242a389da0a8a1f2c2e527450c2e059830a814f1bec053426384c604a2120c64312ee1adc35d86b90d6a4f944ff8243262a05d4355928d03a60904a0643c18d4611e2132c6ab0911062e32e8ec082f702ec0bd40a7814e10620bec0f708be047412491d30b4901f625a849f15ba01f455f83e5161a131c55080f50a6e225c4498421103a1e446eb8ae92816045c55a8daf225e05a4132818b02fa0f021f2c75115d2129c58583e5093e1e3c56e4281895208ca03ec48d096a157c03e8b0505c61bec27684e1159e2ba422384a50d562c3411989bb0cd2388c57c407d8abe0c9403e8e43161a0a040938aa08abf1a24242452f86aa08ca03ed00d0a5e01f412a8d088a5f13fc10a407d960a3424005807c89eb47e41438ab489a306144e5448593962c2c0788485000a3bac55a44859396267c5504281853a0a046f68f7085030a74075849f15ba129c24282cb0f562bcc3e08ae90ea20a02263c18f15e22fbc25ac4a71615123624f8adc8917128c5854485904a46ec58542698d5609a4a0a44498bfa36b2005c6b50015108600292d2882f176c3a241e58faa1f840f244158b8a016c7dc440786ca0a82201c66311050fbe4c08b0c87cf06ec26392a287c71a6c85640af81ea02bc83143df9aee0bb464743d98b1205821e5cdb7073f3c3c1ce8f0086d32dcc67c8a751a5e0fba19dcd9d01290cae6118bbe864f0b2c156932c85ff29c452a83bd14710bae023883485bf27543ac8da5175d0906120800b12490b2634393f6858b198c87c428ba8f629ec0e18a9a851316dc89b42779ade0ddc17d853284c340fc59a42558cc6112211ecc87177d081e0ed8faa83cb117c47641d78a0e0b940468255116d060e2f2816985da1e320b0c1cf02c22d9c167816882c3060c0b0873f10e62104348881d0efa3f7467641ab89fe14040834183864a05820b4c27d120a122c57c416184fa10fc0e785b7059e44a2084d2a11aa5038e3d3829681732a345838ab70b6e4fba04fc0e3000612a446780b90212027c0028b03030606ac0b08169005a011c25088cb01ea2b7a0d5c09f01c63eac254848f000a35b42cb81fd1fb5060e07188cf000602e404f8b030e962f120b0c0e3091e027c00284a91f5635b42cb8fdb013e038c7d584a9091e00146b68597053a0e5c0b0916282d31a1c0d282bc8213038c00180b9119e1a1c0218abb059248e44bd82bc813f038c00180b9119e1a1ca2382bd05920a3c04f81cd0d961b3402389ff0942079205cc0e31f560a74035806d00be01a4037800120aa3f848b39193222602e4130810921c646740b480d90305058641e9114821302b4071848f0c45038e00183970342038c2c88c57053a) (ReplayFast.packedGroup 6 0x2ec092808b094601cc022802b093e1a1c2328665010a140c30683791f9e04c494c88cf046104c63068687204a0c6c160412f84ae409440941258176022c251802b059e279c8588fe10222438a06cc08b09461774015849f0116128c022868700e6119433280d90a0618342348125125a33442b081af035a093c45b812f10260c8c4ad412f859e21543e241258116128c22186d681b300ac24f808b0946011434384650cca110c22886d7125a03641a482db198240ac31091b3020e15a206cc08b008a1a1c332892d06920062050c451014100ae015860d0d6e022c02284650cca03643fc922d093e114405d80a081b3022c01584a30c1a175c119849f1f0633fa015c0730116128c022868708ca199424a8125125a00ac06c92330ac2168c24989e7025e0aec11085b5049d04be15880d481b31a1c02282c1024a24b4a2380730cca124c34c86d080570114092892d00e61994015855d09261b4409794470d0e011406c412f824a0114496855d005607b2092c08b0946409206acccb046502ee444808b80e60114045892d0176156c23282c50d0e0354248892501b307b434c82c081ab128406a860b0946436a06ac045011624b42be849f0af2072c25080bb0ab2156c251807301b203544258935024a1d2c8fd80a308a60282092c68702f616aa06cc57d0c16199428285330b6a148206ac0bb09460b3c022808b08ca0b1430586870cca124c18d923b058102ee022808b08ca0b1434386651fcd022e94c80bb093e011406a809905621aa414e834301161c3496b812500ce07647298843204e031c12d80d9252e1bfc209862681ab02ec250800b0d56182c25183d70bbe41aa05dc49f0942002c35584a3008a1a1c232859127164a6414e809906860ac439b870d25ae394c12d808b26a6076446c88430442079c0cd928681174a6404c82b125ae0d0c39b8e5304b61c3403386ab053a1c0c06a9027018e4a5c37f841f057e1cd2022c4a309420114045849f08a202ec1678886817702ec022865b0c1616342c385b9036a022c24f828308ca04bc815861b01d6102c098942b0ae647e2098c691103a1df414c412f8176011432d860b0b1a12842c38f330b7206d4045849f05220a0c039846510de03f40988497025e06763608327130904be048902f08a2098a05dc4a30942022c022849f0522195c34384650cca02ec815819d025e0024105412f8116127c7b1879304cd02ee09780bb0fa2127c2f089e708a215a4479413982720bfa05dc045093e08cc04e82af059e1784042c9e7010902762f0900081170114148828f0cb61194281860d284a022c02c802d01fa4eac3fa83cd01750116148828f0cae01141328069005a02741b38363093e092c251854700121144133c5e10ad2279c803811321fd092e2518045051e0a441328069005a195c04e849f06c60d9c105c2cf08a217844cb82db0496082a132c49f051e0a4402289ab00e6119425084a3092a12440ae8f8b04ca099c42584691d3a25ea133c28f052201144d58073092a12440ae84a1094611947c5826684f7252c2fb890284cf1144131812f850604ba132d4290c1a0fec0838262808b0a44147865b00e61194799849f011601240258373008a271c36584a307f6057430c81071f16098e2b4893314e9022e03984650c1a022c1bc80472851092e9bd92f71ec508f62f083a48417110c2eb903883171b2c0e98fce82e3064c37e412f800a16bc08340bb85222e5c6d540b988a2221a050c01904650216004856908a244e4803915b03ea01f2001c83f0b5605dc04285350996000c14882bb0d0e0b0441f84a30b5625dc49686650142204c2bd80ba8143000c41f85ab264225dc148892d0946045c34380a1111602e41bb80bb93ce133205cc34f001215a41b440a1802601cc050837704ca15ec67540a1804e4f143068c38810b20fc2d581770a4e49b2001c68708e21274042853109521294001850b05220b3c15d82e901410216010883f0b561a1c238849d02ee02d425280b9094204bc1d78687107e16ac238849d02ee008405d860d010a05c4294926c82e305dc0b882668177000c2548161017320fc0c58013004e0084014866306ca3252001c3b3047a000c3438471093a12841d983af047a20fc1a7812f017616ac26785270996243425284a902ee082c2d5890d022e092c094840b017210342fd8ed11dea36e469040b9819a13347b780051dea02e42db90028497009c039860d010a50a205dc68708e2127441f80bb0b5508f6009802703a6062e41f80290026008401386630afa3252050c75b1076388204fc4a9013e3a640c582e9060a09ec11e826312960284490890712da01cc3058488847b418430482fb072a141c36789af047a3a9474a423d82520004346866b12f2245c0c488688317027c340818b20c234f41ca418b8952027c74c89af0143252c131827b00022efa04fc0a1060a1bd40c5809f20ea092a0aac6b323f21e14143829b156e06ec59440a18316027c83a80a10d0205542c686bf10f905560c5809f20ea12a416780a10ab607b44ad40a18316027c25482e902aa182c46c82210141055600185b9094204a40aa823d0212063c43040a180e602820aac803255e10fc0aa91e11581027e04f827d09520c14427427d8942027c18284a90d52198c13e88310431027e250809f0aae)) (q (ReplayFast.packedGroup 6 0x17e024809100ce498c81492d900be05e429492db010602d2024c09124c6019c05092d90092018426781770205018696c86f10cc201840328e2902ea40840818f190292043c46540678122018c0338065013a498c885409d81220274050c6f10d5219840a5814d00921b4204ec06700c2019493190448123019c03080650142027408c8091208a26640598e2921b24fc2059c0b3013a028404889990232019c030905b0cf2128c24e84a908e247049a390590a7604944c140b385ca02840338061012222d4283941701b2415a048c09d017602cc96c8431061e024409840bb82320274050812f205202ec4568bab027102ee03280612052373405d4139a38200a406f8deb07a104c605090290232460c5e080610142019408c918301b2410a097c119013a41b48c18131061e0246048811923060274050806300ce018481a9037205a1b6c251812e8263027483441198142018c030811902ee407c0898f34823302740508131267e019c0308065208a04644cc4131916a183429a842f0856218a04ec4a3025202744d2845900ce01944c540d981b2246a04ec2e50cc2128c094809d0de208dc78c40d981b226ca097c90912e6258c3b887e70f2e24c2092c06300ce019448889651866342c83b8dae813b02744be40d985da2402050c08d0141027604e82808177198433c8f63093a26fc05981dc8143018c032897d129213a44d289010bfe2fb204ec949087613a4031806700c2019448d89b3134a24042ff8daf07da1e7c3ca4091a0d2046202cc059010b129c4d6405980b226b4042809109462562048c06700c61dc43f187d725f90216251894d01ea23bc6cc893080b326b402c806300ca25f44388901134a13ac5f686010bfe22fc469894880b30b8c37c86611e3201262608236808b158c016822300871a240b0402d809a00149d3401d805a00742828e8e805b12542508043094601040018665008a0c3492192cf005a24543058048808b125424f84a10946000c022802d0c1a182c22880498f7e0b2c11e402d808600742828f0d092a127c03984a108ca172407c84a3000619940248451005a021437b80590526204c46c8fd8810b078c2ab8fc4805b128424f8505092a0074786804908a201cc23285c901f2128c00188a30bbe00b455d87bf05960e92016c0031146125425184a1005a1efc250849f0a0a125400e8f0d0092114425185df003100b602180f909461194039801d0b921284001866511b2161c016829326fa177a02cc00300e6119433286830dee0a4c0d28c7a809302343778438808b125425084a30082000c16681d1113245f47eb8233073a45fa021c01d0082000c232849f0d56192c82e80990fea4e2a00ec4a3003a051c07c80fb00d6128400184650cca010c022868303c64a6437b8293034a06bc5c68c3f0c161efc5c88049047901160228049094201641194049893e010c00e814701f2141402084a1000601cc3708451009248dc668930b02e1016625080450bbe010c1d2404981a2114430686ee808b125400e404380060b2a00ec4a300060072020c4a3289a0104001804303a21aa403986f519a2041c0da849f0ace09ec00184650cfe1aa4039804103a21bd466880432716041c192849f094201140e582cb20e611441998279012207cc47f84bf0bbe466c8c791972326265c82a81c722250116001804103a21aa403986f519a2010c08386650cfe11940d381d309420b6c02086a900e6000c0e886f519a2010c083849f00960b2c04e40438d5201cc001804103a21bd46688009000601040e8944d0c3609142568042808351340208045093e128437084511bd61f4c3fa40458082011424f84a10006119402c85690cfe4e2c166804880b337ac24a84388093464462f818f1ab101160208505093e12840018665080618a4228856913ce1784165919680871994282862908061bd433f86a90942000c2328385172240ac07c8bb11e1a0efa020c49f0d52128403980430dea3344228800308ca19fc354807300861bd466884a1289a4e2c022801500260a4c332849f00820b2c2b49191215a03c417f4041a1ca19fc8538017002200540398049008e0104495824d0ac209e42d081f2808b000c16586a900e6010c37a8cd1093e19fc2508465289a41cc9c5856908a20ccc0489111232204e48294043893e3882015d32f04ad000e250866508ca1a1c022808b000600ac25180430886177436b40438a8e27ca015c0030116128c022868700e61194015892d00b2021424f804b008e481c02183790d96028422885e104660e94160831f24f102861679446810b1194332802b01161a1c128800280b31194022866500561fe4001808b00b2140c1c1802b008a24b42d180590a0613f4050405980561994343800308ca069c045920703a500ae00184a30116119401586ab0ca61a1c94c80590562387202cc5e10b6500ae35c86530d0e119424b9299290a084c2d940038942022c251804508ca00ac24f80bb000640ac02c84970d7224b408380848007049405d802b093e022c251804500060024812892d010b279c2b48ffd0f2623ca001c0d9010a07a405d812500e60114015849f0116128c23286650a0618341bc84690c523f3c0168131025e0ac41fb808d0132000c82841318c1a140c02280730cca4a6415d8cd1063a0884361408581b2) (q (ReplayFast.packedGroup 6 0x2f4053944d0d1234e40868125010e480c291896e810f1a2405380bd021a049469c944d0dea150c0a480870dd60c2c5554087817a029c0868689024a513458f8087011a140417186a90c8206b40044125860e0fa2086c689014e02f419f8125021a2022092c6f5060e4d2449e410d85c634e422792030dca185205ec0bd014e0c1460b82e30dea21e413040bd9176029c1828c17289a1bd419f893d0a0e0b8c9a4827f12a2020c9628b96814f029c19280bd024a01345e484a10219049605e8c02821b01343448a1d0d1620743be90f2817b029c25280bd060a013419286f50d52043417081251d0609f2092c04d289a293c36980a7072e0e34092410d817a0c14026944d149e0c9436980a7072e049435289cc817b1bd481f867d0dea1ba430e80bd05c216147958e9d0a5a3f3a05ec10d0d9e1b34935944d0da6029c1cb81250d4a0cfc0a880bd284a146c203836d0896051a0a8c33f24d619f437a86e90c3a0c940a8410da4d619f437a86e90c3a0c94086833f02a3513436980a7072e049435286891c72128409481511fca28520a8d44d080e20746c3877d26260a620a3c1292621043637a8e73065d029e08681470d521bd41708cd102a2246402680a70d12110c13eca67140a344a0a3d44d02a224640268d330d521bd408682e1028e029c3448443020e06d413e4151814e1a2408682e128d21bd41518623182e1bb437a82db132e0c7c0a842a3814e236a086c0a7021a0b6c57b8a09021a01340539221050a2f24a1a814e835f01343448f8d1429043648c8c170c46029e0d78127289a01346998325014e49ac0d786f5021a0a8c15d82b51fca2e0a15dc3251fca2f7215ac70f0eea1acc3cb820d0a3e0b62151c6891fca131a086c10d289a01347cb8e39125d029e0d78f9705460b841828c93014e02d4011801103163cac2968eae85470b84a2686f50d5201341518147828e24ba151c04d289a34cc19282a311ae39847f242a385c206bc7cb867d0d121bd4376829194f209e414841afa89a06bc0268a4f05450abe19289cc85470c94348881d0efa51340268d330d1243cc5df8a1d0bf61d5c93586650fd106be37a944d28d222ec48c83052886001433e86890d5241cc9ad84d7096206bc24c866524d60ad47258299800a0caa13ec27d177d0a462928aaa851f2e0c7908a0685030b8c37a8be684fb41f47fa8bd084f74c3c44a42738c023db49534267a0fa2c4205dc4f708ce48e45ab80bb1f1e187a0bdc12902f502ae055887706750996352880082f7070c0bd42638d524a2a128c77d1a6227549ec8758849b277c5028b4e84971804621424589fe002c12a423d880e207400287431c8630aa11bc0f5053508c61718ca302ae4f944ff422fa41228b2114c6630681089e90592ad0525007e00f895c8443007c48f4217803e0b4a109c01f0ccd082e00f8e0483e7007c3e141ed803e1c82006c01f001907a600f83ce83cf007c3cd41e3803e4ac20eec01f0e01076600f929283af007c92941c7943630ca0dfccf5168e083460841af800612c20d6c549037e2044706419b86b6070430185890c7618f42b8907105450626305800b137905ee302876482ef129c0c78d2c8297129c09441259a8a04941408d42824b04940a58232829b4684681414b829605dc37a86a9126e34d45748045293647345ad901b1a05052e61484a50012335c69684e9036a39a42fb41258d5204946148233029a447c379817b029602540da8f9c82f7335c5f8860716b612ac20c81799a064684529414d985205e40a68bf082f3335c69684e90bee06d404a814b9a6a454c10a4125829634d46148125089a00140208d0323420d34529414b985208cc8308d3b064a19ac345881d0efa4c3c0da814b0299049669a812502e105de52991a10942340a0b8cb5b274e34d20a6c09f03a1052e37986630d52028404a865b0c9a156483f90230dcd0526054896e828f3344520413983b60a7450984148263025404489d3067504be07a8da8824b00142264119823208a41178e92823339241138e4c821f08b47b082292251040e414821881b33bd40028a1c817748e45ab83d281670eb414a40a19386025204ec49f1a4203d4624920305c6140437d8287135e127c2528d21046603946a193d1154a309ca4c8429022e504404e85a505d224f413680d114f209cc5858b7300b62e1c1f3409d8a161bec04e88bb262616946bb877b05d21b6c968893d17ae2c2c90182e30a0226bc24f84a51a4208cc072805b1a864f445529499085229e447a94111e962dcc1148fa4813b2f8c24f8d21042e350c3a88b791aed024609485f6810b140437d946d08e615fa033c08d283901962df8dde80c303ac0eb4027a6420884895802727e20b0200fc061003e018e192869080c3240440e87911261017e080866528dd01660dd807c803f007c042897c803f007c0c48058803f007c438405980b2246a00fc9ad00b2129c00f404981ea342a00fc0910092007c02f40498122229c473806300ca018200fc049003e2402030cf5b037621fa00fc2ed003d017e459818f114d007e031806505ba1e443d0915f003d01260248091118a2424031806527b6227a024c09100c60194033804900be498c887902900c60194383910d0a7625f202fc05f0092024403392630946019403187171f0a018c8fa90d50fbd) (ReplayFast.packedGroup 6 0x359a032c6631abe0c9411d8e6b0412199400c86211e5e3f8c36386c5089a101c40e87ff101603cc46a94a9170a0d3c67783b9264e103a018c66500320c943108f2f1fc635e40348ea3006235a43318d5f0cca00647f18325089a101c40e87ff295233bc03285e5064a17b42268407103a1ffc2b681b511aa0d3c405855316d901961078a6c80630c9475186650032198c33080310c2617946b3844d080e20743ff806504dd00c61928d790cc635842268407103a145c1078079006233cc25c806e806302d401880cd1bc101e63318d61064a35e42268407103a083c5378aa500dd00c605a80d11b6e3c8c0188f5d083601e2037c6631ac234fc270866500320c946bc8663089a101c40e820f047a22846f88c4300db448407140698d8e198c330866500da01bc05680011cfe35e47518f1b0c46398479785ef132a26a44aa88fd12d22624335828700d105260ed82070d36425a09dd221073205ca093c2ed0a81043e24f8018821b04a470c40a98bbe09da053c2450df60c5c20c8be91bf20622034c45f00d1028e0e08ab2804b18dc35181b7052d006600c80110b02009402b404596a201146894087a7b201f2040c24b164d009600c802500f704a4203881d0faa00143088bbf0c6a47a44a94025803204a403d80810d5a0092040c4071d12207203dc019080e20743be80050252116404a81b500d64b32012c407103a00143a18757025e0d3460e4019894a009403d80570d5214043798caf05b6009403d83970d5214043798caf00320b944e0837f276e379a00cc3970d52009428086f300f632bc34482e501021d44649814913ae175c43d801881031404435407b80ae101c0028751002201ec04080a3010e31b2051c407000a13846328087827601f2040d38d16a101ee203881d00f61a94308874280f701ec0438407103a009464986f30ea2147c04085bd25d5021e203881d0efa001404a81b5010d020622788cc80f70044021402580220094344807b05ce18bc0b0407b820e06d43a8808100f61e144138407014d02060128080810f09ec9664081820e06d419292ec80f74c3c42c406ba61e0bba012c75126b6015c203881f103a001437986a900e6009408381b500f6249426e806a80f71d5c3a18841174d0096039851f19261bcc27f860d0c5e0094227854a80d706c4382402589fe0094225851a80d3138438d405780220742011c22d021e27148244021839e0a22008c06b0022008c20180570d52155c7cb80690356072c0e482450cc65134192935b0042147c23780a3129623e40434021804600442018057035601ac7cb867d00f60724170868905260084148819c80f7049c02b406b80d2008c008840300ae06ac0e584fd0d521bd420c82450a6e088ca2686890bbe1704035830501024c8c1a5887b199a02a41658101221201ea040c6630afa0e04113934480d7203c02b4069894a015e0348325036a015c040406980d219fc02b806b00460c1c008860b05c23f3c53c830b0dea025449b8447064a0c7c29881010d2220743be8d871c7e157a035c68900ae1bd401182e10dd901a602b80110046100c344806905960ca2034c02304f219fc37a86e90dd60494008805705c2182c81f84bf0c461d3c035806900de000448183311f9e31cc72585e90b06102423540578dea0044011810d060a100ca26808b207e14242f9806b0042015a086c6f50022027c01184471969008e008944d004624dc9ad810d024e023c094832502a318445df410da89a00440118937021a023e00382eb011d04369ad832505be0c94348881d0efa04345df8d0904e606ec126410d864a099c5df408f8c12405c19d850313420ddc04740bd96a228144f040b38d4a1c9a040d0ef0165008e011849f0101029e83e89e8810f1bd40d9854a8103008c04083070022513404a86f50a3e021c940944d26b60c943488bbf04a22072043c2e30a0215fc21a8dc9119902064078023a89a4d6c011856725023382011d44d0022025435482e31d9e48e45ab802311762e5c02b85051e8228b202bc011012a1a2410c82811bf2054a011d44d002202540da928126b60c94348881d0efa0a541428b3e80231bd40b68011067e513405380870022141c05e804d1a660b8c011805702ae4704073808102520aba040c19f0c35015ea2680a705c6141c011805701d602f40268087014e5134699832505c61bd435493511d062efc19e8bbc80af51340538087002203ac07c812924d6015a011c1591b220572008c10d010e02f402680a7289a1bd40c5867f02a20c2c00880b50102008c36581ad1ebd054619284370dd6142c00e812902a2116c34841ad861649cc9ce8a3e8317043421b80bd009a021c05386a90dea048c3208507203604a40468325289a1a4440e88250f66062c29f850b00461baa0c5c1291a4e079468541519a4e33746a384c31a15043608680bd0c66029a092c6eb08661ba2086c2e9017a013405382e30dea00440868125064a2fac5e4868b103a12bc61d4125814e049404684dd017a0134a2683251a6616c20a3c2430011049605380bd009a0b8ca2680230a0e14140928153028e0c7c0048547036a3d0c19283d707ba48845d441478d9649dca414125814e5134011850727e22234004402385c62244a36401185c601ac011801100d2062c0ac410d94f2029c3448280810f)))) (q (q (ReplayFast.packedGroup 6 0x7e12f807d03fe396c72c8837003e4aa43e7817f088900ce111805d00d2164400086630cc200cc6db85a70bc236ec1d98db104be0e5c6d380cb1b4620dc00f87b725521de43e7827503021112019c05d00d200043318661009e00cc7848f0f0b4e1784788839700fa07fc7668e5b015a170c54f8ef31bb23b8470f83eb02de084a019c05d00d2164400080310d921b1401a85a71e46529c11983b7015a095c73587fd0066030c05a8f1a806b088c02e85910002198c32286410cc216b42f0839700ee02dc01d8f03006a20dc3d8932b0e521c9417e80c31bca170c737403b80620004927805d0b221b1c33186c90d7a1b1403e81ff00ca394476585c300f2374c01d85da80cb088c33082cb0cc60ac40328e071c36170c03c8dbf007637a2032c6630182395476e85c300c9030612f804f02de085c1098221003e036c77e83db066a4c1c77b40b78062493c3308f251df2097c00f8ed305960ac4773816f1c4d01de01886c90d8a02b412b824f0ffa01dc7318f15006632ac061407780ee39bc78e8033018602d608d936080ef097c03e81ff1cbe394406d835f1caa05bc703405d80d2164400080310d921b147618ebd1b2e169c0628eb51d8a0e8403b80b71b9e01741278ea906be3ab4707826b02de007c06d80b51d61017601880010b2201a46cb8ec31d6a169c7628ebd016e373c03b8e4d0cc619840b085b700120f6c02e80c11d621ff475c936104361ec474992bd032d0306062883725521f3c220405d8062365c01980011d7a3ad41d08233018a16441d98eb1066e20dc3d8932b0e921c941b081bd00b902de0188ec31d7a01dc72683a104661b1c33186c90cc21b14038825702c216dc00483b3082101de01886630cc202b416885c3039e3ac40178dcf0446171a034c00100621b1c33186c90d8a01dc75e80b7034202b42e181cf1d6210446e78069187102de01880771b2e1984726820304dd02d63fe8eb8815b012c168407780ee08140374077800236c401886c70cc61b24362807d0402362c0d082d10b86073c02584111af630e46d1806983520fac002806880df1984137400180ee00c436486c500de02d400080ad049d0006037821b000102b63238dab03510006060842d0c4a030421680b5015a000403b80310cc6190435e86610cca006437581610b6e0c5451f8e4d1b16396c7248e67016e033c12c804f040a059c21181d7006204646e78dc3044a372a060c0ad0b72198c32286410cc2030205ac0ad0b72198c32286410cc202d4060c5ad0b7501be05685b90cc61914320866100dd02d67d4842b0d7a02d481f9204816b198401886c90d7a0cbc05680010b7201dc32286c5016a033c12b83d8815b01dc01880c1015a0e5c1d783b5007e3c046db8ec31cd63c3c061871d24ea0e441ff85910846109479483211e5d030e0ff9450815b198c33085e1015903060608db7076a5272060c0c10062191432080d901e60e5c1da85b31d8607fc06184bb0e461de406840f3a93a3b6401886c90d7a198499640d980ee198c3308f891cd50306a4f8db700ee39ac77680d9007e0302068c0311d863bb44298271124e3a8a060c16500623b0c12e81ff01863c3c06081ed084a107479788471e3500fe0688da3007e362a06cc6630cc202b41d885d680ef044c03b40c9806207f40fd8d9680ef01dc2dc80ff0cc6191432080d9019203cc2d994851bd103cea4a8076819303fc03b80d9019216e41cb86630c8a1904079810b1afd03662dc80310cc6191432086bd0cc219942dd80d90b662a7c49e82ce81e700c408180f31d61042ea4285b32929040e33082cb0cca044408581030201042e01886630cc237ec6f98ae50e3a49d41c885910b75040e00280010b721b1c33186450c8219243308665290a086408185b30582037c1f28d6d0b2610b43138309016901de06483970d8e1b2435e86c5024a04f47808f0f006a0cdc03b812b022238b2069cc39039d01de0188ec30186198c3329485020604047468219044604d447880d30e3e042c3948ea300ee08fc6f0413d876a0322092c0c9076a36da064c233293a0322089c04b0062198c36486650d8a073c2a38ae7070e0ff401540ff8cc619846cd80ff1f123b6207fc0311d5203ce102807c818303041cf40d1806a00cc72c40c98796030606082a51b4d03061cd83a31b4501e602382d080df16cc2dd40698cc233e2032c0ff1ba900c6032806f00d200c43208649057a0c7ca49406580d20c54018859100f2169c7bb8065063e03243308665018204540898de91c3e38bc70b8101084a09ac0b2813503c6079c9548753072606441cb8818819300c42c886630cc236146dd8da71b3e058c13585e1072e0ecc1da8da31b62032400f407980f202b671681131b6d01e6330806f000a00c433186450cca279c690813d094a03d42a2843300f2073c2db8d8b0226381a03cc665025219840378663000a3484000806914f214ac6248287211203948ca85651a6d01be33082cb00cb01946cd40698cc20b3c42b80658226384a018c6630cc2176433186610b7601bc76c831f00621af4034903f00c901a6037803100f23b6418f80690c821af453c812500c901e63318661140101be33186610b760b3c76c40658cc218842878f2e8063199400c8663064a18847978031047639ac032806f03820f82037cd610c26) (q (ReplayFast.packedGroup 6 0x2edc00f832500ae02548a086a30cda1a2c40e87910efa0744691928516a209140868fcd183900be27c800e803f113400dcbd3003600fc025804d0022007c5ea8bef1a2d007e334802f001e1e3c00f402f809a0044036881d0efa00bc09a881b0f0e46f43c884b3008a14dc0338bb3050a016c60c406781ea019a017cdbd005e3c7c7ff905e808b0044026806d103a04a409780448097127c3448a150466013401f804b001e019c008806d104a1ecc40d8787237a20743f0881f0cda0a14155807704ca359c2868aeb00dd01de3be91550f2235345af8c3328fe1f1c575822b096e3a5a037c4df0a1a509c29e8c311f5a0be417b925b087a082c0f48133251e04844dc84c50bc6118c1e2404b809a0044036881d0efa012c989833d1705012e008804d00da012c40e406d9afa223a025c03f009a03ac00884f70efa1e4402582e3064a1a4440d806d16d630f46b19491022e13d40ad406d809a30ec34484c91429012e025806d103635f2036c28f18ce132402540699a26267453340678d120cf450a403f807e06ba025cbd5133e29a201fc03f0d120074258403f807e0c9402580650a021bec170801100ce03ac54388bd028e2fa417492cf1dde142c22a854a80cf00fc192804b25a620743be8065009a41bc5c189ef219d019600085010df60b843068067024602343fa8c7518b64f940e99428809701340088d66807f01340088325007e2f540328a68807f0c9401f804b00cb03c40b9404b800200fc170804b0c1a31d400784e5009a00445fd82c71815012e026801117f60c9408381b524422f446d98ff5142100fe192804d13e2299414292d3103a206c8de847f00021e4433482e10c1a31d4503800f1e264044179947f0bda12f2017cf1f1765007e0268d12801f012c032801f07b600fc0368233094601a421d8451001e158c1ab8d0506fe455a007c01f00da08cc0378355001e019401f84a3025200bc5ad406fa6c600fa007c03f0946007c1ed800f1a6a182c129867703de01f4036803f001e19dc1198bc31a76081c34d813880d3019401f84a30252007c036800f04662eec685828501ea0d548ca402f801e03d49a68e37050a27b200fc03f0df2007c171806919ae141c017814508b2182404492990d362e645ab8849039900be00f806d046634d4071802f1a05003e01f84a3003e00fc025848d05c61be403b814505860c0c007807919ad003e17186f9028a003c2bf8a4900dd01e669680790f0630a468180f5262501e63ce806d007e012c3a285b9046601f41a38d0280ef01dc2c8803f00da105c0254077807e012c3a285b900ee34fc69a8c29148601f203bc03f0b9e34ea037c0cd056d012e0258c6c80db12a401f4069894600fa032c4a7007d01763d1807c809705dc01fcd3f007e350c00f805d08b2012c0e88407103a1a8c66b85ff0e86007428a405da6b6350c02592b303a2101c40e87430efa0c9400f817100ba04a46148311026101765ad801f00ba06ec071405d9a86012c0e88407103a1df414d849f01ea340a01fc03f1a86113469a403f80ca34d400f803f1a86101c40e877d08b202540da805c807f2d6c6a18407009620743be803f04290196032804b03820852032cd43080e20743be805da61e30a2025c04b1a8600446a2801f00da30a2025cd3500ba350c0088d45064a012c969405d9a86007c22c8095036a00446a28f071851016e33882f320221f1c36f85110551013e3028ce680870d6411940338ac6010a018c3252916026a00fc01f18da0614529401f806600c46a1801f080e012e40e877d16b609bc01fd3d9185100ce00f8003006205e46a14031803e0b0c25484a302023604119807d00b63d5a00fc01f0062350c09f8d348063007c6a18bc314a60c9409d814c803f129c00f402f83820e2200fcd2d030e294a00dc29d03a10006330826f005e00cc00f8001003600c401f8db11b1e366c6c9825b0196198c0e782230b22198442b82cb062a0a7441092e10eee09d201fc6630cca07e42b781151bdd00c601780310cc6007c01980010cc23af47498e751d52032476185e1007e0ecc758403f8b2200c43308eb5106e1edc92f82cb053a2082017c01f000200c43318661007e073c0d1932504462b9c017804b00de013c75e8e751b9e3ac406482fd07d63b0c3958eb4809f01bc01f81a315ce012c0178663039e088c992801f00021984027820503f23a1c6e38e7d1d1a0bf41f5872b1d01013e000803f264a01bc0d18ae7009600bc33181cf0446007c3308db11b1e35ec6d180c905fa0fac6db872b1b4d00fe330801f04de006e01f801b1b1607e4722401b83fe006a01fc0311b2e39340fa8e748067007c01886630cc217642dd8db71d863a340fc826e803f00c433186c90cc21b1400f85d90b76395c6db8ec3006600fc735824f03fe2a2a01fc0310cc61b2436281a101a500ce3318223039e00c47618e6b044a3a8a00fc6630066073c00f8d8b007701f401ac73f0d3d007e034803b006601740008035003d00ee00086630cc20e5c2f094a6806b198c0e78591006a169c7918f0f1cd607fc55840358466191432083b30b59007e33086630066073c02e80690b22000401a85a70bc2007c1cb80b71e1100d6a5383b70465007e01f80310002493c2c886630c8a190433085ad0bc20e5c00f8f111e0639bc41b811b0185) (ReplayFast.packedGroup 6 0x222c026403180321414354868909420bec13b838f0c1221dc2ef923908ca1ebc062402d80ae101c40f8681003200b4007826524d6023c940402d80320044344888b020e0e3c0b04025a61e06d40188094801b24d4007400581c6113400280250cde00b40068c0e805b1a9c0128407103e00342b18757005a00dc0328cf30e0a0014203881d0ffe23541a9835d1fa219a440d800d078206641468c5d080e209c3d2881b237a432c9188169084e031c0b3825f128a07ca032c4070a2e207201bc00d0032001401280370cde33da01bc00d000a101c40e87ff004a158c3ab86a70efa23543a1847d262500b600685630eae101c40e877d005a0c44203881d020e00240948e96804b0034664800d1f4e0064203881d1a3e1d0c8a98aa7080e20743be8791004a00b400c8d1f136e342c0048c65001a3e9c3a1915305ca13740938ae0804b003408381b5000a528a006c44d005a000c0068037089a101c40e87ff01b608cc46e8c1c801b00dc2268407103a202c01286b10aa200b40028841036a1ffc46a834f0aa6036c11988dd037207141a8949b02161aac25987910efa209c1ed931301d624d400c8129015a3194032800d262603b406b93fb1495019607d895e801b04a429b800d09e60ae45704037804a113400286b11082101c40e949b0d5e1e443be802d014603742268407103a1df4088931301d600b400287ff0f22009435888410146042c355881b237a00dc03286810d0a29ac6b584eb011a353c0568c84822300b42268005080e20743be8791004a1ac442080a300063bc2051c0610145009606d8233089a101c40e87910efa00140168111004a018400e80a318360d6480a4025804a04442268407103a1df450584f1261d0096088844d080e20743be802d026a000c012820f1a39044622684071f422072085c0e3089a101c40e877d02164c3c0e087d501b608cc007936500322b842268407103a1e44085877d02224c3c0e0802d00c24d6c23c80dc82231134203881d0efa042c98781c10f2200b403080e30eb1042e016844d00061134203881d0faa036c119800f26ca4d6c40587ff000a00b400c8c1b184217f433484491a62302a07dc9d110b9038e01680030899037656d820f1391036e01684a101b61134203881d0f221df4030880b0ffe001406e86690892038c3a680f51835038e2268407103a202c002802d01b61e443be80610ffe03743348449014503762268407103a1e443be802d01b60184250801910161ffc0028c2101ea179c2248c4681b712846c3844d080e2074242874c809b0994007403381b6003a016c02d00660134203881d0efa1cfc9878b26814f134c007402d805a00ca046d3fb2196045c28584b7010b0e2c007406588ce231c49a846906f20d3c4bd810b0ad5015623b80190966138411e405381f640aa015c0191acd009e01386b705c600ac12793210d6a088c18a8e5325ae014c12d92dd204e0cbc06386ff12ea075a015c02705c600ac04680651d9100ae35c86b728524f940ac4027a5321aac1718315004e02141808099014e0154119802b07ea0fdc1d3402b814e0b8c35c86b700562cb40ae40a78d720b8c121824102b1015639880550d56088c729825d0e26029c1ea933f082603740ec40a78d72128404688ad21b21012042c31f204e394c37f8fa90d5219546d58b5c804f06d43548459004e021404c831f153e409c72986ff0c4217448834085872e1aac35b933b07aa49bc1eb84310e620edc1508335248e49cc91d85d505964a1c96b829d0fc9009e00484510e66071c9878785104e009c13482c3080e15a2013c6ab001e1aa4174831f0f92409c72986ff1f524d0c3dd40098a021bec00482550806116418b84a5010a029c81380270486394c37f8fa92602480a013c50100120954329860b0b1a116425286fb062e021405382e30b164a6418f9031049e009c7f8815680cb1aac99f84568013129400e84a700ca0b8c28086fb01c600241bf89e70bc221d47f7410d853e17da085c54d18a1040e07b85a481ff000c68940ad8c1a13fc0564061a61e4c4c0da806081e71d440074001800208c2078c00104c503be000831281d300042cd40e38002138a06dc00101d103660008c7481a7000418d40d18002328a065c00128d503260008628818b000455e40c38002048a060c0010fb102f60008992816f000485d40b58002204a056c0010905026e000923280f300040d3407780021b42037c0010cbd01b67cf92f90515019e8c589ce80b700f4344803f036a12c4347907d21e203d45db404b80023b3c0e685df034a2ce201fc03d064a015c0da93990d1620743be930f17120c9409d801e807b007c04a803d007e0cec4d382fb10ed00fe00f8095007a1164192803f0252015c2058150808b4ba43a1403f800207441718057012a18246518c750caa192c3298657142e3dac10e893f2406343c04c403d803e025401f90171f7a269a01cc05717b61a2c4118773103a202c2058a0514de27d45368a7710da0a1491081730aaa077c309859f031a00f407783c30b3a3c4c0ca846108be07745df80390ed2180498d85f8807f00fc65c801f012a00fc344860921b60d3c19291410d2220743ea80450252121c02b86a30d2220743c8810d140a29dc7e68f9a808b02541928691103a1df40e8824500fa4a1405e403f80fa))) (q (ReplayFast.packedGroup 6 0x33e202ac00514e90136002889c808b0014461403f800a356201ec0051aed00e60028c48806f00145c54031800a2c6a016c0051a4100ae002942a804b03d4844401f800a17aa00dc0051ae100660028be2802300145b9400788ce003a002c007002200ac00280190aae0cec0da802d0816022c3428407103a1df4192888b09a2003c26f80451c864c3c04040198056006c007802d000a00ac00c8037036a0044344801f094202a200fc407103a1df4268881f00d6099200cc02d00560014045802b00320014018802b118e1aac016800516ae48e411740198032001c0088a57007200b400f92b90479007e01c802b011e001200cc01f000e35040168407103a1df40158011000a0c9401881b509a2013400c908f0535007e007802d080e206c8de8011000e01f401c8025080e20743be881f003e180413281bb09a100e6016802b01160012016c02d00570014008803f005600e4305803d036a04a419292cd24420fcc5db8459197100f629c803c8073001401f802b002201542ab803880ab00f40da8129064a099c96640398142315c0d0848e805700440948007064a102c02a802b19862efa015c02b07b600fc01c800480ab00ac1ed8007007e0044002807d00ae00e622c803900a9015e19283391046206c3b9878700b62dbc02b8b19054e2dd202dc40b17b604a4192805b18861a3495b871917b9016e094805a8057001c008802b0009016e3008bbe80af2cac7e58b0e80570c9419c881d081604a43be802a80730c9401c4055864a001c19c88230ee618847f1803f000e0c9403e868902020b2c8598851036e0bd47e58596807f0154203881d007e1df460e8d87262501560088420807f001c0088005025200fc03d4045a56e1d0a01fc40b080e20743be8459005702540da806b0e8500964ef89e313b2478c4ee4019812a06d40354011807e006400386890022153c0e84011800a00ac304802506de320c03884ff284a00fc1e3844b153a0064008800700fa101c40e876f008a09b41f78be9240610bc5d14045a56e2dd40dd8238804b00ac002803f093e001c00886090d120094044837b0d56211406881b503a2101c40e877d046e4efa012c02b000a00fc24f80070022006427f807d0d12016c203881d0efa1f54022884513ee0d3c012800f0e5e2d4c9ec8c20804b39fc5ec8024808b101c41387a50056001401f849f000e004400c92b70c1201f43448ecf24722d5c0e68abb12f6068405e800f008a0b2402a82e916a64b8c632404589fe1bec0748000807f127c003801100324adc03e803f00c620743be87430c6e1a8c9518b70807f0c9401f881d080e1a2c3368bb8807f1abc95b8a7722a2348a00cc02b000a0064003801108b20c9453b8a051a4500ae00880070056001404a81b5080e20743be930f189500ae252805a804b25ec55d80c08023004401f832525a620743be86a1000a01f40158e4301024f64012906f008a03dc4f0402b807e004419292d3103a1df4002807d00ae0194007802b09de01a4a2e908f16a101a60dd93d90536423c60e40658d620c94969881d0efa1384059806480af1ac419286a1000a02545e780bb00ad00460028011048a02540da860b05c2036401f832525a620743be86a100d6015e04a81b519622842008c03f00ae1ac4034915d03a20c94969881d0f221df4a1c828714de00445114069800a00fc19292d3103a1e443be806500d2127c60e4057800a00fc19292d3103a1e443be805700ca01a400c8c1c80d3009409b8c6480cb28340128a4680af19a435083250d1a0744969881d0f2245445378a23141a41bc9fd816920f611ec2f682d6807f00fc2528233000a02540da832526124b4c40e877d0cd21a840358c0f08ea1a3460e801b0f1100fe2528005026a1164015800f093e182419292d3103a1df401f8057064a4b4c40e87d50efa001403e868926124f640da8b512652211202bc08100aa307201fc50103a200f400081b5075a1b52016c4a1007d00ae00286ab064a4b4c40e877d00fa18243af81d101a2278494289f4803f277c9ec8a0a8037001400c84a1007e1a1c445803700610066250808b007d001600d8019000a299a00dc06500ae00ac00d8007094200b400f406580360c9402b926b1c85015e275802b000a127c6a4402d880e207c0028bfb0b2a1c12015c325000a00b402b80651c8600aa032c019000a13bc5334057800a344a016d26b003700b400d80050055006e00280030942006a026d2d329562072016c019000a299c8d08019000a03fc002801b064a4b4c40e8bd3000a1df4250806880330064016804d064a001461d92d3103a1e443be930900c227ba00cc07d009a0c94969881d0efa001400c93d916cd013600380051acd00b63448161005a0744203881d0f221df40308018805b001c0028d670eae0744203881f005a0134007800514c233a2026c2e503a2101c40e87910efa13ec0938018805b001463f4019800a30ea008c1832775001e00c80070d1200440208160800f00640208007003200b401881b500ae1a04445800f021e0c9428992ec800f0064016803100ae1a0400380470082119407840318d120e3c083402d805a015c00c8031006f04c404a9017118e02aa018c1b50032101c40e877d093e1342016c019008200443448161005a015c203881f0d02006401880952502) (q (ReplayFast.packedGroup 6 0x26491c80a4801f001c02a8039048a004427f800126261dec968802501c603bc00d8fb3001d0096968811d019d00360028007000200b401c800d013a03bc54984a500850066016805709da002c0128038800f001c006c07101b2002c03f4007801600b400c803d000e003401c810d003200f4016800d0016007e2fb80590021006602d86d3005a002c01c80ab0032015c2768024803300e418c805d0021003609484e101e5002e01580630032007c02a802d00e2002c22f8039023a0924081807b0a160ba409180aa80170194039800b0032007c01789250072038c02a802d001a02ac37e810301de049200cc065001602b401f801f00310036006802d007203d407280f2801b04a4016800d01ea007c03f400d807200b407a8129000e0394012806500621602003c01b00720a1c001802d00ae003400386f500761aa403e89b1000a182c77180370033061c02a400d80721a9c01d8537000604a40158705242e021c0084007807600e4353802b000e3eec0164007807614dc01c80a900561a9c003850b094202343ae4007803200ec29b8039015200ac353828723f203ac0068007105a4b4404280a7022e4b044b5843105d2424c0404019807614dc01c80a900561a9c14386b30f4a20b4968805b0ba6015c001802d01760064242800480330104008807300720a1c015803b0d4e14dc05485d3036a182c04f91190031010601c8287005600ec35385370152174c02788fb000a027c00c403b8072015c01f80f3000600b425280f50a5e2a4a01bc2e301da01da00bc0c1002d00c601780c880430b8c7984013802642a200ec0e30589005e08b80f08007128c00b84a113ce128c00b8005000600740208011038600dc874801a803b128c010801d01b2005c001806b003200f414286a100c647e2010c0170946128400185e10041005e25180030596128c00b84a1093e212c0468451215a04547ef401789461284001803106ee005c01d82cb01a900ee018801706ee1284a5984a30261005e00b803b0e7a128c250800308ca0b2c94c82c50bbd00ee01884a3002e011c250800308ca007407c827705964a640254031894603ac00180310112127c045801901524be2018c4a3002e12840018465003a1cf41659299058a02842ef8127092a035200bc4a1094622a424f84a1008a128c249800308ca114404680171daa44d402682c5014200ec020867f0136025c018807501990136022882f0006038414940458946007c24f8f8101d6034201dc0692331005e2518003059500562ff8c888007128c01d800308ca005400b849f06ee0dac1b8812b011a1ccc0298557016e498c62681cd008a025402681bb2249014e04680a10bbe049c0419006802f005c24f801500761a1c001846500a601e405186cb0c12128424b80fd00be037c2ab80db0196024c07d40a3807611940018687002a005c02984a121b501e635b894080a72d5c0e680fd00f21ae424b4017893e000c045801f08ca40ac07580150d0e005c0da81cd00f203747cf84df007d005e24f80030116128401d801f08ca40ac07580f90d0e436c42286b700ae005c2ba806f050600fc27491f8802f028c5b24015807611941be80530942005406c800300ca03ac00d86a3016500560018015043e127c01d837d002e1194425849708a21b2c07481070126155c2c6805722ea02c2049c5df025e024a06dc465068a36aa068c0a900fd00ee25184a1000600ec0e789e70bc201f405f8fa2819f524400d40cd811a114482940bb8a5e477a049c01b011a11448b791b1077a02ea010c2cb0041020e05f807c80ff422401c402989da14bc24340139eae046c8554001893e00042538070800303ac01480090df61404171815701b650742a58815019e12942539499000203442008093002603fa000c0090a021adc812800121b500a625382e30df603aca0e8133019a0ccc165800901d6140417181570df6507409980cd127a0ccc1409263026e0344041807f1a720acc15683bb00de0f2409a80290eda12947018120826b2aec307413381d614041718157283a04d42538d3900120b8c28086fb026e04e409941218262048209cc2cb0a3a2e8a09bd30d0936276c94383430bde006a09ac0090df60b8c13f832e8243183c00d857507562e9408d86dc81ff03fc0904133866601dc0668247042104c609389e70aae0282097c1271aa2061c53640a781d2029a095c37119bd049e089807c824b045c00741238cfe1d9a090c0e3014d046e1ce823282330e8411941138b8a08ca088c5cb0465043e1cd823282170ea4119410789660f5a07fc4b32381003e26a800e81f7136400740f189b6003a077c519001d03b627d800e81d313dc00740e388da003a06ec6ab001d036e0ba882a81b3036c24f80d881b700b4277805481b300fc275805481af0d5c11940c79ea207f4841409b8d52026c0f740c58cea1aa407784b4806f0a1c1428036818314a400740318376081c01840bd887608ca002c0051ac900860028020817700140df409d800a0272059c00502a902ae00283de815300142b940a3800a08d2050c0051ad90256002897e80eb001403a408f800a4922046c0050ad1022e00288028113001452c4081800a244a03dc0051c4101c60028ef480d700146974069800a143a032c005255d018e0028f7880b700146474057800a) (ReplayFast.packedGroup 6 0xe8003000203d4006818f0091000600e800300260034094807d0002002400380148003000c009800d02520044007800100161164002400f8006004c0068129001e0042009c18f003a005c0098108802f000c68581290021004e001801d00fa342c0948007000a004c6a480158222005a009c01d08b23822008c023206500060008014801f0004430400d80023192005c00118b900260008c7e800b1604000c00509520034002800105c2006c004869b0016000c37c8d87003e24940078019143200ba007c0050012007c34d80010c16003c001801b1b0e040403e82c3002607c400881b51c7a14bc5d68cef024e052200fc00f003e008414285cd0a5e010c6744021800a000c00d80091b0e01f41618020803f00140078003003600246c380010d36002c16180ad100a00bc17881871795003e0028003003600246c3800100fa1a6c00582c313ea003c53381c10336010c51b858f015d003e002807d0012006c05f80031b0e0004080869b0c163d94089801314d90006002801b00fa002416180030002003400789e113ea06ec0a580ae801f001403e80090586173471e828503762c62006c0050006006c0064001800a006c0018001001b291c0c384a71a1500060028003003600046c3800f05361e0c3d587c10a5e129c00d88a500361824006400f800a0d3c000807d00121a6c00181b5037651f45a8852f1689000603e8035001e073c001801b020200046c3810b1ea100060028009039e000c00d81010d3639b484580011b7a05ec442400f800a00240e7800300360404161869b003e00943a3800f2116165c6de85991109003e00280090006006c080807d0586361c0f5800e804b000c00d81011b0e421a00fc00500360024161828b004e33140a7401b800a129c00282e300121a6c00580030df204a400f8145003649ac01280270bee3072012c00500121a6c005801f0df2321c00d82e3028a49ac1618003025203d4036401f800a000c00482c3004a1f743c2801f176e03d49898b88803f00943ee87850006007c8638d0a803f001403e80250fba1e14942801f00120b0c0018029218e2d44305801303e200b2014c00500fa007c00180290952114405f852f017a0dfc7f6402980fa00943ee878500061d846894025800a007c001802b004a00a46898d0b0952001403e80090d36000c22880d7022202f41bf91a4805300a4002402b800a0024161800300522eda012c005003e000c03e80090d36002c16186f9004a32bc30580ed002607c4254803125fa00ac0ed8d188063000c68580490f8100b668c81db095200ae03e8451017e02f47da4025800a007c001802b004a00a45a8402b800a000c60e802981ea12a4014402580fa06ec00f86070006024200fc005000604a4171807d00121a6c00582c30df233245d680f5004a00ac3e0906301da007c2fd84a91f5e33a4492877f168900ae002800905862eb40018cc901ea3d22006c02f0019009e0018066801b0014004869b0019009635780238c6e18d47724019800a002434d86f91f26047a009c00500120b0c33b4009800a1be433c869d0952009c00480030202006400983e28033002400181010031005e021848a802700142538005002e1be4370801310ca304c170903b0325004e002845100260fec1fc8e8507fa1b84004867b0e8a1234402802b0bd200942bb881700de498c01180e702590096004800313821d1c096821f004900ae002800908a2004c1fc848d100a1d1433d83f107fa0fec370842b24c605ac81d80238012000c01285830aee008c114814113c10096004800313821d1c08281d50282008c4f040138012000c0808d870025005e00b81870049009e00180091b0d009600280090006129c0948025000a000c5068a67148e0a1c25480431b0e4652012c0050012000c08084e700fa00240018d87017e3d5a00bc005094e002452f8005004a0b8425380031866342c09486750df203dc0be943900621e0c3d5832d09020ba4182845d0b4a031400b4025800a129c5b08005094e498c6a98005094e000c61980091a16083452f807d01ee06ec84d8ff3224500865d6819b17a50026003802100123fc47b84009804a002400380210171009600286f905c60cb41998021000e4964001802524163fc42f84025800a0b8c37c8333000e1dac4434021800a12a400286f9003a0b8c00d833304fe40ec94c8021028a3e0c443401f800a1be4019401d894e001200dc0050df2009c06140199eae0464855401182be003e0fb80c6801b000c6c3800d1866061c506400d800a002c05a87450006040486f807d001a034c0038799001e004405f81871eca342c1008127022203947a88d511a92213400e4011817e3d644fa82f314ed003e0f081a9214a3d54850909904060b54842907916ae48fc096400d83c2050c0e785a9201d002e00284a90dae002c01380510e62043c38888151ed5002e00181011b0e1c0a003c4a9000b000c01c802d000a0154353800b0fdd001601c86a7000e04a400c800b0d661e143cb8061000e003400280390252002c04785f6801b002c00c8039000e04a422c801e800f0064016800700021bec27f800d048a18240088039001e0b8c0a2809d23b2476c00d858b0cae03741068a9314060d3c174851d142e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37425 : (runProg 6 (evenMask 217) (s37425,get4 s37425 0) p37425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h26 h28 h30 h56 h64 h68 h75 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37425 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z6872 u68 68),(R u1 Z6 1)⟩,⟨Z983,(R Z4969 u93 93),Z983,Z983⟩,⟨Z1966,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1966,Z1966⟩,⟨(R u62 Z2781 62),Z6164,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z287,(R Z4140 u84 84),Z7063,Z287⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5063 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5641,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u121 Z3057 121),(R Z6422 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7290 u75 75),(R (R Z489 u76 76) u90 90)⟩,⟨Z1579,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1579,Z1579⟩,⟨(R u126 Z2390 126),(R Z5764 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z768 16),Z4666,(R Z7739 u28 28),(R u16 Z768 16)⟩,⟨Z1760,(R Z5424 u93 93),Z1760,Z1760⟩,⟨Z2599,(R Z5959 u68 68),Z2599,Z2599⟩,⟨Z3568,(R Z6765 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z6905 u75 75),(R u65 Z28 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4987 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5550 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R Z6208 u75 75) u99 99),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4188 u84 84),Z7119,(R u7 Z317 7)⟩,⟨Z1358,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z5669 u56 56) u120 120),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6484,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z620,Z4464,Z7501,Z620⟩,⟨Z1639,(R Z5224 u93 93),Z1639,Z1639⟩,⟨(R u107 Z2434 107),(R (R Z5786 u56 56) u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3353,Z6680,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),Z4708,(R Z7801 u99 99),(R u65 Z840 65)⟩,⟨Z1825,(R (R Z5451 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2640,(R Z5996 u68 68),Z2640,Z2640⟩,⟨Z3615,(R Z6803 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z6972 u28 28),(R u65 Z66 65)⟩,⟨Z1113,Z5015,Z1113,Z1113⟩,⟨(R Z2053 u56 56),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2949 121),Z6272,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4244 u56 56) u120 120),Z7158,(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1393 u75 75),(R Z5125 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2313,Z5709,Z2313,Z2313⟩,⟨(R u126 Z3202 126),Z6524,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z663 16),Z4534,Z7577,(R u16 Z663 16)⟩,⟨(R u1 Z1677 1),Z5262,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u108 Z2481 108),(R Z5834 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3428,(R Z6722 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z879 26),(R Z4911 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1888,(R Z5484 u117 117),Z1888,Z1888⟩,⟨Z2674,(R Z6036 u75 75),Z2674,Z2674⟩,⟨Z3663,(R Z6821 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4083,(R Z7040 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2091 57),Z5609,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6380,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4360 u56 56) u120 120),(R (R Z7251 u28 28) u75 75),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z5156 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),(R Z5734 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3234 u64 64),(R Z6574 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4586,Z7641,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1735,(R (R Z5295 u56 56) u120 120),Z1735,Z1735⟩,⟨(R Z2556 u117 117),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3512,(R Z6743 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z938,(R (R Z4934 u56 56) u120 120),Z938,Z938⟩,⟨Z1927,(R Z5505 u117 117),Z1927,Z1927⟩,⟨(R (R Z2718 u84 84) u120 120),Z6094,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3735,(R (R Z6846 u28 28) u68 68),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z6877 u68 68),(R u1 Z16 1)⟩,⟨Z1023,(R Z4974 u93 93),Z1023,Z1023⟩,⟨Z1972,(R Z5536 u93 93),Z1972,Z1972⟩,⟨(R u126 Z2815 126),(R Z6180 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4162 u84 84),Z7090,Z291⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5069 u84 84) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 Z2164 108),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z6432,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z496 12),(R Z4419 u93 93),(R Z7333 u28 28),(R u12 Z496 12)⟩,⟨Z1598,(R (R Z5189 u84 84) u117 117),Z1598,Z1598⟩,⟨Z2396,Z5769,Z2396,Z2396⟩,⟨Z3324,(R Z6634 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u16 Z774 16),(R Z4680 u117 117),(R Z7746 u28 28),(R u16 Z774 16)⟩,⟨Z1764,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1764,Z1764⟩,⟨Z2608,(R Z5968 u68 68),Z2608,Z2608⟩,⟨Z3574,(R Z6770 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z6920,(R u65 Z32 65)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6216 u75 75),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4208,(R Z7129 u28 28),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5687,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z629,Z4484,(R Z7512 u28 28),Z629⟩,⟨(R Z1653 u80 80),(R Z5233 u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2439 107),Z5818,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3373,Z6702,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4716 u117 117),(R Z7821 u99 99),(R u65 Z849 65)⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨Z2652,(R (R Z6003 u68 68) u99 99),Z2652,Z2652⟩,⟨Z3632,(R Z6807 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R Z6982 u28 28),(R u65 Z70 65)⟩,⟨Z1119,Z5019,Z1119,Z1119⟩,⟨Z2061,(R (R (R Z5584 u56 56) u93 93) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2953 121),Z6354,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4322,(R (R Z7178 u28 28) u75 75),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5141 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2320,(R (R Z5714 u56 56) u120 120),Z2320,Z2320⟩,⟨(R u126 Z3206 126),(R Z6536 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z684,(R (R Z4543 u56 56) u120 120),(R (R Z7590 u28 28) u99 99),Z684⟩,⟨(R u65 Z1695 65),Z5267,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2497 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3446,(R Z6726 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z897,(R (R Z4917 u84 84) u117 117),Z897,Z897⟩,⟨Z1897,(R Z5490 u117 117),Z1897,Z1897⟩,⟨Z2681,Z6052,Z2681,Z2681⟩,⟨Z3675,(R (R Z6829 u28 28) u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4104,(R Z7045 u75 75),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5046,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5616,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6392,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4372 u93 93),(R Z7266 u75 75),(R Z436 u75 75)⟩,⟨Z1553,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3259,Z6584,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z716 7),(R Z4636 u117 117),Z7665,(R u7 Z716 7)⟩,⟨Z1744,Z5301,Z1744,Z1744⟩,⟨Z2579,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2579,Z2579⟩,⟨Z3521,(R (R Z6748 u68 68) u75 75),Z3521,Z3521⟩⟩,⟨⟨Z958,Z4955,Z958,Z958⟩,⟨Z1934,(R Z5509 u93 93),Z1934,Z1934⟩,⟨Z2729,(R Z6102 u75 75),Z2729,Z2729⟩,⟨Z3749,(R (R Z6856 u68 68) u99 99),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,Z6889,(R u65 Z20 65)⟩,⟨Z1041,(R Z4978 u93 93),Z1041,Z1041⟩,⟨Z1976,(R Z5540 u93 93),Z1976,Z1976⟩,⟨Z2825,(R Z6192 u75 75),Z2825,Z2825⟩⟩,⟨⟨Z295,(R (R Z4176 u84 84) u117 117),(R Z7100 u99 99),Z295⟩,⟨(R u121 Z1277 121),(R (R Z5088 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2173 108),(R (R Z5651 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6448,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4443,(R Z7357 u28 28),(R u12 Z548 12)⟩,⟨(R Z1604 u87 87),Z5211,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2423 u43 43),(R Z5775 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3328,(R Z6650 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u16 Z782 16),Z4692,(R Z7754 u28 28),(R u16 Z782 16)⟩,⟨(R Z1789 u43 43),Z5433,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,(R Z5980 u68 68),Z2613,Z2613⟩,⟨Z3591,(R Z6793 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,Z6926,(R u1 Z36 1)⟩,⟨Z1089,Z5005,Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z6232 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R Z7135 u28 28),(R u71 Z329 71)⟩,⟨Z1372,(R (R Z5110 u84 84) u93 93),Z1372,Z1372⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5693,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u62 Z3191 62),Z6502,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4494,Z7520,(R Z650 u93 93)⟩,⟨(R Z1657 u80 80),(R (R Z5244 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2444 107),Z5822,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3382,(R Z6713 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4726 u56 56) u120 120),Z7835,(R u65 Z856 65)⟩,⟨Z1856,Z5466,Z1856,Z1856⟩,⟨(R Z2662 u99 99),(R Z6010 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3644,(R (R Z6811 u68 68) u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,(R Z6995 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R Z5032 u117 117),Z1125,Z1125⟩,⟨(R Z2077 u120 120),Z5592,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2957 121),(R Z6362 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4332,(R (R Z7217 u28 28) u75 75),(R u71 Z370 71)⟩,⟨Z1458,(R Z5146 u84 84),Z1458,Z1458⟩,⟨Z2339,Z5726,Z2339,Z2339⟩,⟨(R u126 Z3210 126),(R Z6548 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z696,Z4564,(R Z7612 u99 99),Z696⟩,⟨Z1715,(R (R Z5274 u56 56) u120 120),Z1715,Z1715⟩,⟨(R u57 Z2512 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3458,(R Z6734 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z913 u84 84),(R Z4923 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,(R Z5495 u117 117),Z1919,Z1919⟩,⟨Z2695,Z6060,Z2695,Z2695⟩,⟨Z3696,(R Z6834 u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4111 u56 56) u120 120),(R Z7050 u75 75),Z247⟩,⟨Z1203,(R Z5052 u117 117),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5631,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z6400,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4392 u93 93),(R (R Z7273 u75 75) u99 99),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1564,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1564,Z1564⟩,⟨(R u62 Z2368 62),Z5746,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3291 126),Z6600,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4646,(R Z7689 u28 28),(R u7 Z723 7)⟩,⟨Z1752,(R Z5309 u117 117),Z1752,Z1752⟩,⟨(R Z2585 u58 58),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3531,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3531,Z3531⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z4960,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1951,(R Z5515 u93 93),Z1951,Z1951⟩,⟨Z2738,Z6120,Z2738,Z2738⟩,⟨Z3754,(R Z6862 u68 68),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z6894 u99 99),(R u65 Z24 65)⟩,⟨Z1049,Z4983,Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z5545 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2848 u56 56),(R Z6200 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7107,(R u7 Z304 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5094 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5657,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3116 108),Z6460,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z605,(R (R Z4458 u56 56) u120 120),Z7496,Z605⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5219 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),(R (R Z5780 u56 56) u120 120),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3339,Z6664,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4699 u56 56) u120 120),(R Z7762 u28 28),(R u1 Z819 1)⟩,⟨Z1819,(R Z5439 u117 117),Z1819,Z1819⟩,⟨Z2630,(R Z5988 u68 68),Z2630,Z2630⟩,⟨Z3608,(R Z6797 u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,Z6948,(R u1 Z41 1)⟩,⟨(R Z1102 u30 30),Z5010,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,(R (R Z5573 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z6252,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,Z7146,(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5114 u84 84) u93 93),Z1389,Z1389⟩,⟨Z2304,(R (R Z5699 u56 56) u120 120),Z2304,Z2304⟩,⟨(R u126 Z3198 126),Z6510,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u16 Z654 16),Z4508,Z7559,(R u16 Z654 16)⟩,⟨(R u1 Z1666 1),Z5256,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2458 16),(R Z5828 u117 117),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3388,(R Z6718 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u26 Z873 26),(R Z4904 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨Z2666,(R Z6024 u68 68),Z2666,Z2666⟩,⟨Z3651,(R Z6816 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4074,Z7022,(R u12 Z156 12)⟩,⟨(R u7 Z1132 7),Z5036,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u120 120),Z5600,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),Z6370,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4353 u117 117),(R Z7232 u75 75),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5151 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,Z5730,Z2346,Z2346⟩,⟨Z3230,(R Z6562 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4579 u56 56) u120 120),Z7622,(R Z702 u80 80)⟩,⟨Z1726,(R Z5288 u117 117),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3500,(R Z6739 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z917,Z4930,Z917,Z917⟩,⟨(R Z1923 u117 117),(R (R Z5500 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6074 u99 99),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3712,(R (R Z6840 u28 28) u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z269,(R Z4123 u84 84),Z7057,Z269⟩,⟨Z1222,Z5056,Z1222,Z1222⟩,⟨Z2141,(R (R Z5635 u56 56) u120 120),Z2141,Z2141⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z473,(R Z4404 u93 93),(R Z7280 u75 75),Z473⟩,⟨Z1572,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1572,Z1572⟩,⟨(R u126 Z2382 126),(R (R Z5750 u56 56) u120 120),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3303 126),Z6610,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4656,(R Z7695 u28 28),(R u71 Z751 71)⟩,⟨Z1756,(R Z5419 u93 93),Z1756,Z1756⟩,⟨Z2590,Z5947,Z2590,Z2590⟩,⟨Z3550,(R (R Z6758 u68 68) u75 75),Z3550,Z3550⟩⟩,⟨⟨Z976,Z4965,Z976,Z976⟩,⟨Z1961,(R Z5520 u93 93),Z1961,Z1961⟩,⟨Z2745,Z6136,Z2745,Z2745⟩,⟨Z3760,(R (R Z6867 u68 68) u99 99),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z6873 u68 68),(R u1 Z7 1)⟩,⟨Z986,(R Z4971 u93 93),Z986,Z986⟩,⟨Z1968,(R Z5531 u93 93),Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z6168,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z288,(R Z4142 u84 84),Z7082,Z288⟩,⟨Z1235,(R Z5066 u84 84),Z1235,Z1235⟩,⟨(R (R Z2160 u44 44) u58 58),Z5642,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6424 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7309,(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,(R Z5186 u84 84),Z1585,Z1585⟩,⟨(R u126 Z2391 126),(R (R Z5765 u56 56) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3320,Z6626,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4671,(R (R Z7741 u28 28) u99 99),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1761,(R Z5425 u93 93),Z1761,Z1761⟩,⟨Z2602,(R Z5960 u68 68),Z2602,Z2602⟩,⟨Z3569,(R Z6766 u68 68),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z6909 u75 75),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z4988 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5559 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6210 u75 75),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4196,Z7123,(R u71 Z318 71)⟩,⟨Z1360,(R Z5101 u84 84),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5670,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6486,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z621,Z4472,(R Z7502 u28 28),Z621⟩,⟨Z1641,(R Z5228 u93 93),Z1641,Z1641⟩,⟨Z2435,(R (R Z5787 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3357,Z6682,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4710 u56 56) u117 117) u120 120),Z7806,(R u65 Z843 65)⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨Z2643,(R Z5998 u68 68),Z2643,Z2643⟩,⟨Z3616,(R Z6804 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z6973,(R u65 Z67 65)⟩,⟨Z1114,Z5016,Z1114,Z1114⟩,⟨(R Z2054 u56 56),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2950 121),Z6292,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,Z7165,(R u7 Z340 7)⟩,⟨Z1427,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1427,Z1427⟩,⟨Z2316,Z5710,Z2316,Z2316⟩,⟨(R u126 Z3203 126),Z6526,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z665 16),(R Z4540 u117 117),(R Z7578 u28 28),(R u16 Z665 16)⟩,⟨(R u1 Z1678 1),(R Z5264 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2485 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3441,(R Z6723 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z882 26),(R Z4913 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R (R Z5485 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2675,Z6046,Z2675,Z2675⟩,⟨Z3666,(R (R Z6822 u68 68) u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4084,(R Z7041 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5041,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z5610,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6382,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4362,(R (R Z7255 u28 28) u75 75),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R Z5165 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2356 62),(R (R Z5735 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3255,(R Z6576 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4587,(R (R Z7645 u28 28) u99 99),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1740,Z5297,Z1740,Z1740⟩,⟨Z2560,(R Z5859 u117 117),Z2560,Z2560⟩,⟨Z3515,(R Z6745 u68 68),Z3515,Z3515⟩⟩,⟨⟨Z940,Z4936,Z940,Z940⟩,⟨Z1928,(R (R Z5506 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2722,Z6095,Z2722,Z2722⟩,⟨Z3737,(R (R Z6847 u28 28) u68 68),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R Z6883 u68 68),(R u1 Z17 1)⟩,⟨Z1030,(R (R Z4975 u93 93) u117 117),Z1030,Z1030⟩,⟨Z1973,(R Z5537 u93 93),Z1973,Z1973⟩,⟨(R u126 Z2816 126),(R Z6184 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,(R Z4168 u84 84),Z7093,Z292⟩,⟨(R u57 Z1248 57),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R Z5648 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6440,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4420 u93 93),Z7337,(R u12 Z499 12)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2401,(R (R Z5771 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3325,(R Z6636 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R Z4683 u56 56) u120 120),(R (R Z7748 u28 28) u99 99),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1771,(R Z5429 u93 93),Z1771,Z1771⟩,⟨Z2610,(R Z5974 u68 68),Z2610,Z2610⟩,⟨Z3575,(R (R Z6772 u68 68) u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z6922 u28 28),(R u65 Z33 65)⟩,⟨Z1083,(R (R Z4999 u56 56) u120 120),Z1083,Z1083⟩,⟨(R u71 Z2012 71),(R Z5565 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),(R Z6224 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4212,(R (R Z7130 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z5107 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2279 108),(R Z5689 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,Z4486,Z7513,Z632⟩,⟨Z1654,(R Z5234 u93 93),Z1654,Z1654⟩,⟨(R u107 Z2440 107),(R Z5819 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3375,Z6704,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4722 u56 56) u120 120),(R Z7822 u99 99),(R u65 Z851 65)⟩,⟨Z1837,(R Z5460 u117 117),Z1837,Z1837⟩,⟨Z2657,(R (R Z6004 u68 68) u99 99),Z2657,Z2657⟩,⟨Z3633,(R (R Z6808 u28 28) u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3963 u56 56) u120 120),Z6990,(R u65 Z71 65)⟩,⟨Z1121,Z5020,Z1121,Z1121⟩,⟨Z2067,(R (R (R Z5585 u56 56) u93 93) u120 120),Z2067,Z2067⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4324,(R Z7182 u75 75),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5142 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,Z5715,Z2325,Z2325⟩,⟨(R u126 Z3207 126),(R Z6538 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z686,(R (R Z4544 u56 56) u120 120),(R Z7591 u28 28),Z686⟩,⟨(R u65 Z1704 65),Z5269,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u80 80),Z5841,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3449,(R Z6730 u68 68),Z3449,Z3449⟩⟩,⟨⟨Z909,(R (R (R Z4918 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1899,(R (R Z5491 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2682,Z6054,Z2682,Z2682⟩,⟨Z3677,(R Z6830 u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4108 u117 117),(R (R Z7046 u75 75) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5047 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6394,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4376 u93 93),(R Z7267 u75 75),Z440⟩,⟨Z1554,(R Z5171 u84 84),Z1554,Z1554⟩,⟨(R u62 Z2364 62),Z5741,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3260,Z6592,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4638 u56 56) u120 120),(R Z7671 u99 99),(R u7 Z719 7)⟩,⟨Z1746,Z5302,Z1746,Z1746⟩,⟨(R Z2581 u58 58),(R Z5865 u117 117),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3522,(R (R Z6750 u68 68) u75 75),Z3522,Z3522⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4956,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1937,(R Z5511 u93 93),Z1937,Z1937⟩,⟨Z2731,(R Z6104 u75 75),Z2731,Z2731⟩,⟨Z3750,(R Z6857 u68 68),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z6891 u28 28),(R u65 Z21 65)⟩,⟨Z1044,Z4979,Z1044,Z1044⟩,⟨Z1977,(R Z5541 u93 93),Z1977,Z1977⟩,⟨Z2836,(R (R Z6194 u28 28) u75 75),Z2836,Z2836⟩⟩,⟨⟨Z296,(R (R (R Z4177 u56 56) u84 84) u120 120),Z7102,Z296⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5090 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2175 108),Z5652,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3102,Z6450,Z3102,Z3102⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4444,(R Z7360 u28 28),(R u16 (R u12 Z551 12) 16)⟩,⟨(R (R Z1605 u87 87) u93 93),Z5215,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2425,(R (R Z5776 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3331,(R Z6652 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z811,(R Z4694 u117 117),(R Z7757 u28 28),Z811⟩,⟨(R Z1790 u43 43),Z5435,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2619,(R Z5982 u68 68),Z2619,Z2619⟩,⟨Z3593,(R Z6794 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,Z6927,(R u1 Z38 1)⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨(R u71 Z2023 71),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z6240,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R Z7136 u28 28),(R u71 Z331 71)⟩,⟨Z1374,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1374,Z1374⟩,⟨Z2295,(R (R Z5695 u56 56) u120 120),Z2295,Z2295⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6504,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4496,Z7521,(R Z651 u93 93)⟩,⟨(R Z1658 u80 80),Z5245,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2446 107),(R Z5824 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3384,(R (R Z6714 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4727 u56 56) u120 120),Z7848,Z859⟩,⟨(R u108 Z1858 108),Z5467,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2663 u99 99),(R Z6012 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3645,(R Z6812 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R Z6996 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R Z5033 u56 56) u120 120),Z1126,Z1126⟩,⟨Z2078,(R (R Z5595 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u121 Z2958 121),(R Z6364 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4340,(R Z7221 u75 75),Z387⟩,⟨Z1459,(R Z5147 u84 84),Z1459,Z1459⟩,⟨Z2342,Z5727,Z2342,Z2342⟩,⟨Z3211,(R Z6550 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z699 u80 80),Z4570,(R Z7613 u99 99),(R Z699 u80 80)⟩,⟨Z1720,Z5276,Z1720,Z1720⟩,⟨(R u57 Z2515 57),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3469,(R Z6735 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4926,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R Z5496 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,(R Z6062 u28 28),Z2700,Z2700⟩,⟨Z3707,(R Z6837 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4112 u56 56) u120 120),(R Z7051 u75 75),Z265⟩,⟨(R Z1205 u56 56),(R Z5053 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2126 121),Z5632,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6404,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4396 u93 93),(R (R Z7275 u75 75) u99 99),(R u12 Z453 12)⟩,⟨Z1566,(R Z5176 u84 84),Z1566,Z1566⟩,⟨Z2370,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2370,Z2370⟩,⟨(R u126 Z3293 126),(R Z6602 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4647,(R (R Z7690 u28 28) u99 99),(R u7 Z725 7)⟩,⟨Z1753,(R (R Z5310 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2586 u58 58),(R (R (R Z5870 u56 56) u117 117) u120 120),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3545,(R (R Z6755 u68 68) u75 75),Z3545,Z3545⟩⟩,⟨⟨Z971,(R Z4962 u117 117),Z971,Z971⟩,⟨Z1953,(R (R Z5517 u93 93) u117 117),Z1953,Z1953⟩,⟨Z2740,Z6126,Z2740,Z2740⟩,⟨Z3756,(R (R Z6863 u68 68) u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,Z6895,(R u65 Z25 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z4984,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u7 Z1987 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),(R Z6202 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4182 u84 84),(R Z7108 u28 28),(R u7 Z310 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5096 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z5660 u56 56) u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u108 Z3117 108),(R Z6468 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z606,(R (R Z4459 u56 56) u120 120),Z7498,Z606⟩,⟨Z1633,Z5220,Z1633,Z1633⟩,⟨Z2430,Z5782,Z2430,Z2430⟩,⟨Z3341,Z6666,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4700 u56 56) u120 120),(R Z7766 u28 28),(R u1 Z823 1)⟩,⟨Z1821,(R (R Z5440 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2632,(R (R Z5990 u28 28) u68 68),Z2632,Z2632⟩,⟨Z3609,(R (R Z6799 u68 68) u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R Z6949 u28 28),(R u1 Z42 1)⟩,⟨Z1103,Z5011,Z1103,Z1103⟩,⟨Z2041,(R (R (R Z5574 u56 56) u93 93) u120 120),Z2041,Z2041⟩,⟨(R u57 Z2946 57),(R Z6256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4240 u117 117),Z7147,(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1390 u75 75),(R Z5117 u84 84),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2306,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2306,Z2306⟩,⟨(R u126 Z3199 126),Z6512,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 Z656 16),Z4516,Z7566,(R u16 Z656 16)⟩,⟨(R u1 Z1672 1),Z5258,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2463 16),(R (R Z5829 u56 56) u120 120),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3390,(R Z6719 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z875 26),(R Z4906 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1876,Z5481,Z1876,Z1876⟩,⟨Z2668,(R Z6026 u68 68),Z2668,Z2668⟩,⟨Z3656,(R Z6817 u68 68),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4076,Z7024,(R u12 Z161 12)⟩,⟨(R u7 Z1135 7),Z5037,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u120 120),Z5601,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2962 121),(R Z6374 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4355 u117 117),(R Z7242 u75 75),(R u1 Z404 1)⟩,⟨(R Z1470 u30 30),(R (R Z5153 u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,Z5731,Z2347,Z2347⟩,⟨Z3231,(R Z6563 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z703,(R (R Z4580 u56 56) u120 120),Z7625,Z703⟩,⟨Z1729,(R (R Z5289 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3501,(R Z6740 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z926,Z4931,Z926,Z926⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6076 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3713,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z270,(R Z4124 u84 84),(R Z7058 u28 28),Z270⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5058 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2143,Z5636,Z2143,Z2143⟩,⟨(R u121 Z3048 121),Z6416,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,(R (R Z4406 u93 93) u117 117),(R Z7281 u75 75),Z484⟩,⟨Z1574,(R Z5181 u84 84),Z1574,Z1574⟩,⟨(R u126 Z2384 126),(R (R Z5751 u56 56) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),Z6612,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R (R Z4662 u56 56) u120 120),Z7732,(R u16 (R u12 Z759 12) 16)⟩,⟨Z1757,(R Z5420 u93 93),Z1757,Z1757⟩,⟨Z2592,(R Z5954 u68 68),Z2592,Z2592⟩,⟨Z3563,(R (R Z6759 u68 68) u75 75),Z3563,Z3563⟩⟩,⟨⟨Z977,(R Z4966 u93 93),Z977,Z977⟩,⟨Z1962,(R Z5525 u93 93),Z1962,Z1962⟩,⟨Z2772,(R Z6142 u99 99),Z2772,Z2772⟩,⟨Z3762,(R (R Z6868 u68 68) u99 99),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R Z6875 u68 68),(R u1 Z11 1)⟩,⟨Z989,(R Z4972 u93 93),Z989,Z989⟩,⟨Z1969,(R Z5534 u93 93),Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z6172 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z289,(R Z4146 u84 84),Z7084,Z289⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5067 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2161 u58 58),(R Z5643 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z3059 121),Z6428,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4414 u93 93),(R Z7322 u28 28),(R Z491 u90 90)⟩,⟨Z1586,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1586,Z1586⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3321,Z6628,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4672,(R Z7742 u28 28),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1762,(R Z5426 u93 93),Z1762,Z1762⟩,⟨Z2605,(R (R Z5962 u68 68) u75 75),Z2605,Z2605⟩,⟨Z3570,(R Z6767 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z6911 u75 75),(R u65 Z30 65)⟩,⟨Z1077,Z4989,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5561 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z6212 u75 75),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4200 u93 93),Z7126,(R u71 Z319 71)⟩,⟨Z1361,(R (R Z5102 u84 84) u93 93),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5680,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6488,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z623,Z4474,Z7507,Z623⟩,⟨Z1643,(R (R Z5231 u93 93) u117 117),Z1643,Z1643⟩,⟨Z2437,Z5788,Z2437,Z2437⟩,⟨Z3359,Z6686,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7810,(R u65 Z845 65)⟩,⟨Z1830,Z5456,Z1830,Z1830⟩,⟨Z2644,(R Z6000 u68 68),Z2644,Z2644⟩,⟨Z3619,(R Z6805 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,Z6976,(R u65 Z68 65)⟩,⟨Z1115,(R Z5017 u117 117),Z1115,Z1115⟩,⟨(R Z2055 u56 56),(R (R Z5582 u93 93) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2951 121),Z6350,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4251,Z7170,(R u7 Z341 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5138 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z5711,Z2318,Z2318⟩,⟨(R u126 Z3204 126),Z6530,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4541 u56 56) u120 120),(R Z7581 u99 99),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5265 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2486 108),(R (R Z5836 u56 56) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3443,(R (R Z6724 u68 68) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z884 26),(R Z4914 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1894,Z5487,Z1894,Z1894⟩,⟨Z2676,Z6048,Z2676,Z2676⟩,⟨Z3668,(R Z6823 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R Z7042 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5043 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5614 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6384,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R Z7259 u75 75),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R Z5167 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2358 62),Z5737,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3257,Z6580,Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4623,(R Z7646 u28 28),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1741,(R Z5299 u117 117),Z1741,Z1741⟩,⟨Z2572,(R (R Z5860 u56 56) u120 120),Z2572,Z2572⟩,⟨Z3517,(R Z6746 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z942,(R Z4952 u93 93),Z942,Z942⟩,⟨Z1930,(R (R Z5507 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2723,Z6098,Z2723,Z2723⟩,⟨Z3739,(R (R Z6849 u68 68) u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z6884 u75 75),(R u1 Z18 1)⟩,⟨Z1032,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1032,Z1032⟩,⟨Z1974,(R (R Z5538 u93 93) u117 117),Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z6188 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,(R Z4170 u84 84),Z7096,Z293⟩,⟨(R u57 Z1254 57),(R Z5071 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2167,(R Z5649 u117 117),Z2167,Z2167⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6442,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4422,Z7338,(R Z519 u43 43)⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2404,Z5772,Z2404,Z2404⟩,⟨Z3326,(R Z6644 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R (R Z4684 u56 56) u120 120),(R (R Z7749 u28 28) u99 99),(R u16 (R u12 Z776 12) 16)⟩,⟨(R Z1787 u43 43),(R Z5430 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2611,(R Z5976 u68 68),Z2611,Z2611⟩,⟨Z3579,(R Z6773 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,Z6923,(R u65 Z34 65)⟩,⟨Z1086,Z5002,Z1086,Z1086⟩,⟨(R u71 Z2013 71),(R Z5566 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z6226 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4216,(R Z7132 u28 28),(R u71 Z326 71)⟩,⟨Z1368,(R (R Z5108 u84 84) u93 93),Z1368,Z1368⟩,⟨(R u108 Z2280 108),(R (R Z5690 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3181 62),Z6498,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z646 u93 93),Z4488,(R Z7515 u99 99),(R Z646 u93 93)⟩,⟨(R Z1655 u80 80),Z5239,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2441,(R (R Z5820 u56 56) u120 120),Z2441,Z2441⟩,⟨Z3378,Z6708,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4723 u56 56) u120 120),(R Z7825 u99 99),(R u65 Z853 65)⟩,⟨(R Z1844 u44 44),(R (R Z5461 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2660 u99 99),(R Z6006 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3635,(R Z6809 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3966,(R Z6993 u28 28),Z88⟩,⟨Z1123,Z5029,Z1123,Z1123⟩,⟨Z2069,(R Z5586 u93 93),Z2069,Z2069⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R Z7204 u75 75),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5144 u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2334,Z5716,Z2334,Z2334⟩,⟨(R u126 Z3208 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z687,Z4559,(R Z7595 u28 28),Z687⟩,⟨(R Z1706 u99 99),Z5271,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,Z5842,Z2507,Z2507⟩,⟨Z3455,(R (R Z6731 u68 68) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4919 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z5493,Z1902,Z1902⟩,⟨Z2686,Z6056,Z2686,Z2686⟩,⟨Z3689,(R (R Z6832 u68 68) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4109 u56 56) u120 120),(R Z7047 u75 75),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5048 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5629 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6395,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4382 u93 93),(R Z7270 u75 75),(R u26 Z446 26)⟩,⟨Z1557,(R Z5172 u84 84),Z1557,Z1557⟩,⟨(R u62 Z2365 62),Z5742,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3261,Z6594,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4640 u56 56) u120 120),(R Z7672 u99 99),(R u7 Z720 7)⟩,⟨Z1749,(R (R Z5304 u56 56) u120 120),Z1749,Z1749⟩,⟨(R Z2582 u58 58),(R (R Z5866 u56 56) u120 120),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3524,(R (R Z6751 u68 68) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z4958,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1948,(R Z5513 u93 93),Z1948,Z1948⟩,⟨Z2732,Z6108,Z2732,Z2732⟩,⟨Z3752,(R Z6858 u68 68),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z6892,(R u65 Z22 65)⟩,⟨Z1046,Z4980,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5543 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R (R Z6196 u28 28) u75 75),Z2838,Z2838⟩⟩,⟨⟨Z297,(R (R (R Z4178 u56 56) u84 84) u120 120),Z7104,Z297⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5091 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2177 108),Z5653,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3106,Z6452,Z3106,Z3106⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4448,Z7490,(R u16 (R u12 Z557 12) 16)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R Z2426 u43 43),Z5777,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3333,Z6654,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z814 1),(R Z4696 u117 117),(R Z7760 u28 28),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z5436,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2620,(R Z5984 u68 68),Z2620,Z2620⟩,⟨Z3595,(R Z6795 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,Z6929,(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5008 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2024 u99 99),(R Z5570 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2943 57),Z6244,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4228,(R Z7138 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨Z1376,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z1376,Z1376⟩,⟨Z2297,Z5696,Z2297,Z2297⟩,⟨(R u126 Z3195 126),(R Z6506 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z652,(R (R Z4502 u56 56) u120 120),(R Z7526 u28 28),Z652⟩,⟨Z1659,Z5246,Z1659,Z1659⟩,⟨Z2451,(R (R Z5825 u56 56) u120 120),Z2451,Z2451⟩,⟨Z3385,(R Z6715 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z864,(R (R Z4728 u56 56) u120 120),Z864,Z864⟩,⟨(R u108 Z1861 108),(R Z5469 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2664 u99 99),(R Z6020 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3647,(R Z6813 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u93 93),(R Z6999 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,Z5034,Z1127,Z1127⟩,⟨(R Z2079 u120 120),Z5597,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2959 121),Z6366,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4344,(R Z7222 u75 75),(R u1 Z389 1)⟩,⟨Z1461,(R Z5149 u84 84),Z1461,Z1461⟩,⟨Z2344,(R Z5728 u117 117),Z2344,Z2344⟩,⟨Z3228,(R Z6552 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R Z700 u80 80),(R Z4576 u117 117),(R Z7616 u99 99),(R Z700 u80 80)⟩,⟨Z1723,Z5285,Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z5848 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3488,(R Z6737 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R Z915 u90 90),Z4927,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u117 117),Z5498,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2706,Z6066,Z2706,Z2706⟩,⟨Z3708,(R Z6838 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z267,Z4114,Z7054,Z267⟩,⟨(R Z1206 u56 56),(R (R Z5054 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z5633,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6406,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4400 u93 93),(R (R Z7276 u75 75) u99 99),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1568,(R Z5177 u84 84),Z1568,Z1568⟩,⟨(R u126 Z2377 126),(R Z5748 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3294 126),(R Z6604 u99 99),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4648,(R Z7691 u28 28),(R u71 Z745 71)⟩,⟨Z1754,(R (R Z5311 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2587,(R Z5871 u117 117),Z2587,Z2587⟩,⟨Z3546,(R (R Z6756 u68 68) u75 75),Z3546,Z3546⟩⟩,⟨⟨Z973,(R (R Z4963 u56 56) u120 120),Z973,Z973⟩,⟨Z1954,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1954,Z1954⟩,⟨Z2741,(R Z6130 u28 28),Z2741,Z2741⟩,⟨Z3757,(R (R Z6864 u68 68) u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,Z6896,(R u65 Z26 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4985,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,(R Z6204 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z311 7),(R Z4184 u84 84),Z7116,(R u7 Z311 7)⟩,⟨Z1341,(R Z5097 u84 84),Z1341,Z1341⟩,⟨(R u107 (R (R Z2241 u75 75) u99 99) 107),Z5661,(R u107 (R (R Z2241 u75 75) u99 99) 107),(R u107 (R (R Z2241 u75 75) u99 99) 107)⟩,⟨Z3119,Z6472,Z3119,Z3119⟩⟩,⟨⟨Z609,(R (R Z4460 u56 56) u120 120),Z7499,Z609⟩,⟨Z1634,Z5221,Z1634,Z1634⟩,⟨(R u107 Z2432 107),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3351,Z6670,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z828 1),Z4702,(R Z7768 u28 28),(R u1 Z828 1)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2634,(R (R Z5992 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3610,(R Z6800 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,Z6957,(R u1 Z43 1)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨Z2048,(R Z5576 u93 93),Z2048,Z2048⟩,⟨(R u57 Z2947 57),Z6260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4242 u56 56) u120 120),(R Z7153 u99 99),(R u7 Z337 7)⟩,⟨(R Z1391 u75 75),(R Z5120 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2308,(R (R Z5705 u56 56) u120 120),Z2308,Z2308⟩,⟨(R u126 Z3200 126),Z6514,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,Z4524,(R Z7568 u28 28),Z657⟩,⟨(R u1 Z1674 1),Z5260,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u16 Z2469 16),Z5831,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3425,(R Z6720 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z877,(R Z4908 u84 84),Z877,Z877⟩,⟨Z1879,Z5482,Z1879,Z1879⟩,⟨Z2669,(R Z6028 u68 68),Z2669,Z2669⟩,⟨Z3658,(R Z6818 u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z164,Z4081,(R Z7037 u75 75),Z164⟩,⟨(R u7 Z1137 7),(R Z5038 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z5605 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z6376 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4356 u117 117),(R (R Z7248 u28 28) u75 75),(R u1 Z405 1)⟩,⟨(R Z1471 u30 30),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,Z5732,Z2348,Z2348⟩,⟨(R Z3232 u64 64),Z6570,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z704 u80 80),Z4582,Z7632,(R Z704 u80 80)⟩,⟨Z1732,Z5291,Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z5852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,(R (R Z6741 u68 68) u99 99),Z3503,Z3503⟩⟩,⟨⟨Z932,Z4932,Z932,Z932⟩,⟨Z1925,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R Z2716 u84 84),Z6084,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3715,(R (R Z6842 u28 28) u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4136 u84 84) u93 93),Z7059,Z271⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5059 u84 84) u93 93),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2154,Z5637,Z2154,Z2154⟩,⟨(R u121 Z3055 121),Z6418,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4408 u93 93) u117 117),(R Z7282 u75 75),(R (R Z487 u76 76) u90 90)⟩,⟨Z1577,(R Z5182 u84 84),Z1577,Z1577⟩,⟨(R u126 Z2386 126),Z5761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3315 u120 120),Z6618,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R (R Z4663 u56 56) u120 120),(R Z7733 u28 28),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1758,(R Z5421 u93 93),Z1758,Z1758⟩,⟨Z2596,(R Z5956 u68 68),Z2596,Z2596⟩,⟨Z3564,(R (R Z6761 u68 68) u75 75),Z3564,Z3564⟩⟩,⟨⟨Z980,(R Z4967 u93 93),Z980,Z980⟩,⟨Z1963,(R Z5526 u93 93),Z1963,Z1963⟩,⟨(R u62 Z2777 62),Z6152,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z6869 u68 68),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z6876 u68 68),(R u1 Z15 1)⟩,⟨(R Z996 u28 28),(R Z4973 u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1971,(R Z5535 u93 93),Z1971,Z1971⟩,⟨(R u62 Z2792 62),(R Z6178 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z290,(R Z4150 u84 84),Z7087,Z290⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5068 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5644 u56 56) u120 120),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6430,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4416 u93 93),(R Z7325 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1589,(R (R Z5188 u84 84) u117 117),Z1589,Z1589⟩,⟨(R u126 Z2394 126),Z5768,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3322,(R Z6632 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z4676,(R Z7743 u28 28),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1763,(R (R Z5427 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2607,(R (R Z5964 u68 68) u75 75),Z2607,Z2607⟩,⟨Z3572,(R (R Z6769 u28 28) u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R Z6912 u75 75),(R u65 Z31 65)⟩,⟨Z1079,Z4990,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u87 87) u120 120),(R Z6214 u75 75),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4203,(R Z7128 u28 28),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5104 u84 84) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5684 u56 56) u120 120),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6492,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z625,Z4476,Z7510,Z625⟩,⟨Z1650,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z5817,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3372,Z6688,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7817,(R u65 Z847 65)⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨Z2646,(R (R Z6002 u68 68) u99 99),Z2646,Z2646⟩,⟨Z3620,(R Z6806 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,Z6980,(R u65 Z69 65)⟩,⟨Z1118,(R (R Z5018 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2058,(R (R Z5583 u93 93) u117 117),Z2058,Z2058⟩,⟨(R u121 Z2952 121),Z6352,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4316 u93 93),(R Z7176 u75 75),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5140 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2319,(R Z5713 u117 117),Z2319,Z2319⟩,⟨(R u126 Z3205 126),Z6532,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z683,(R (R Z4542 u56 56) u120 120),Z7586,Z683⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2491 108),(R Z5839 u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3445,(R Z6725 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z887,(R Z4915 u84 84),Z887,Z887⟩,⟨Z1895,Z5488,Z1895,Z1895⟩,⟨Z2680,Z6050,Z2680,Z2680⟩,⟨Z3670,(R Z6827 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,(R (R Z7043 u28 28) u75 75),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6390,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R Z4371 u93 93),(R (R Z7265 u75 75) u99 99),(R u65 Z431 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5168 u84 84) u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2360 62),(R Z5739 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3258,Z6582,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4624,(R Z7650 u28 28),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1743,(R (R Z5300 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2576,(R (R Z5861 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3519,(R Z6747 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z943,Z4953,Z943,Z943⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨Z2726,Z6100,Z2726,Z2726⟩,⟨Z3741,(R Z6850 u68 68),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,Z6887,(R u65 Z19 65)⟩,⟨Z1038,(R Z4977 u93 93),Z1038,Z1038⟩,⟨Z1975,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1975,Z1975⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6190 u75 75),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z294,(R Z4172 u84 84),Z7098,Z294⟩,⟨(R u121 Z1276 121),(R Z5072 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R (R Z5650 u56 56) u120 120),Z2171,Z2171⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6446,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4441,Z7340,(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5208 u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2415,Z5773,Z2415,Z2415⟩,⟨Z3327,(R Z6646 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4688,(R (R Z7752 u28 28) u99 99),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨Z2612,(R Z5978 u68 68),Z2612,Z2612⟩,⟨Z3589,(R Z6774 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z6925 u99 99),Z35⟩,⟨Z1088,Z5004,Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5567 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z6230 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4221,(R Z7134 u28 28),(R u71 Z327 71)⟩,⟨Z1369,(R (R Z5109 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u108 Z2285 108),Z5692,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u62 Z3182 62),Z6500,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z649 u93 93),Z4490,Z7516,(R Z649 u93 93)⟩,⟨(R Z1656 u80 80),(R Z5243 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2443,Z5821,Z2443,Z2443⟩,⟨Z3380,Z6710,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4724 u56 56) u120 120),(R Z7832 u99 99),(R u65 Z854 65)⟩,⟨(R u108 Z1855 108),Z5465,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2661,(R Z6008 u68 68),Z2661,Z2661⟩,⟨Z3642,(R Z6810 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4052 u84 84),(R (R Z6994 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,Z5030,Z1124,Z1124⟩,⟨Z2071,Z5591,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R Z7209 u75 75),(R u71 Z364 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z5725,Z2336,Z2336⟩,⟨(R u126 Z3209 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z695,Z4560,(R Z7596 u28 28),Z695⟩,⟨Z1712,(R Z5273 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z5843 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3456,(R Z6732 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4922,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1918 u117 117),Z5494,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2694,Z6058,Z2694,Z2694⟩,⟨Z3691,(R Z6833 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4110 u56 56) u120 120),(R Z7048 u75 75),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5630,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z6398,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4391 u93 93),(R (R Z7272 u75 75) u99 99),(R u26 Z450 26)⟩,⟨Z1560,(R (R Z5174 u84 84) u117 117),Z1560,Z1560⟩,⟨(R u62 Z2367 62),(R (R Z5744 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3263,Z6596,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z722 7),Z4642,Z7680,(R u7 Z722 7)⟩,⟨Z1750,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1750,Z1750⟩,⟨(R Z2584 u58 58),(R (R Z5867 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3528,(R (R Z6753 u68 68) u75 75),Z3528,Z3528⟩⟩,⟨⟨(R Z967 u84 84),Z4959,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1950,(R Z5514 u93 93),Z1950,Z1950⟩,⟨Z2735,Z6118,Z2735,Z2735⟩,⟨Z3753,(R Z6861 u68 68),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z6893,(R u65 Z23 65)⟩,⟨Z1047,Z4981,Z1047,Z1047⟩,⟨(R u7 Z1984 7),(R Z5544 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,(R Z6198 u75 75),Z2839,Z2839⟩⟩,⟨⟨Z298,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7105,Z298⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5092 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z5656,Z2187,Z2187⟩,⟨(R u108 Z3107 108),(R Z6456 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z599,Z4452,(R Z7491 u28 28),Z599⟩,⟨(R u16 Z1614 16),(R Z5218 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2427 u43 43),Z5778,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3337,Z6656,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4698 u56 56) u120 120),(R Z7761 u28 28),(R u1 Z817 1)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2623,(R Z5986 u68 68),Z2623,Z2623⟩,⟨Z3596,(R (R Z6796 u28 28) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,Z6931,(R u1 Z40 1)⟩,⟨(R Z1101 u30 30),(R (R Z5009 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2030,(R Z5571 u93 93),Z2030,Z2030⟩,⟨(R u57 Z2944 57),Z6248,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z334,Z4230,(R Z7145 u99 99),Z334⟩,⟨(R Z1388 u75 75),(R (R Z5113 u84 84) u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2299,Z5697,Z2299,Z2299⟩,⟨(R u126 Z3197 126),(R Z6508 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4504 u56 56) u120 120),(R Z7529 u28 28),(R u16 Z653 16)⟩,⟨(R u1 Z1663 1),(R (R Z5255 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3386,(R Z6717 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z866 26),Z4730,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R Z5470 u56 56) u120 120),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R Z2665 u99 99),(R Z6022 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3649,(R Z6815 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4072,Z7003,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,Z5035,Z1128,Z1128⟩,⟨(R Z2080 u120 120),Z5598,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2960 121),Z6368,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4348,(R Z7224 u75 75),(R u1 Z392 1)⟩,⟨Z1464,(R Z5150 u84 84),Z1464,Z1464⟩,⟨Z2345,(R (R Z5729 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3229,(R Z6560 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4578 u56 56) u120 120),(R Z7617 u99 99),(R Z701 u80 80)⟩,⟨Z1724,Z5287,Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R Z5849 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3498,(R (R Z6738 u28 28) u68 68),Z3498,Z3498⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4929,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5499 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2713 u120 120),Z6068,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3710,(R (R Z6839 u28 28) u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z268,Z4120,Z7056,Z268⟩,⟨(R Z1207 u56 56),(R (R Z5055 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2136,(R Z5634 u117 117),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4402 u93 93),(R Z7278 u75 75),(R u26 Z459 26)⟩,⟨Z1571,(R Z5178 u84 84),Z1571,Z1571⟩,⟨(R u126 Z2380 126),(R Z5749 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3302 126),Z6606,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4654,(R Z7692 u28 28),(R u71 Z746 71)⟩,⟨Z1755,(R Z5418 u93 93),Z1755,Z1755⟩,⟨Z2589,(R (R Z5872 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3547,(R (R (R Z6757 u68 68) u75 75) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z974,Z4964,Z974,Z974⟩,⟨Z1957,(R Z5519 u93 93),Z1957,Z1957⟩,⟨Z2744,(R Z6132 u28 28),Z2744,Z2744⟩,⟨Z3759,(R (R Z6866 u68 68) u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R Z6901 u75 75),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4986,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5549 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z6206 u75 75) u99 99),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4187 u84 84),(R Z7118 u28 28),(R u7 Z314 7)⟩,⟨Z1355,(R (R Z5098 u84 84) u117 117),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5665,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3124,Z6476,Z3124,Z3124⟩⟩,⟨⟨Z615,Z4461,Z7500,Z615⟩,⟨Z1637,(R Z5222 u93 93),Z1637,Z1637⟩,⟨(R u107 Z2433 107),(R Z5785 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z830 1),Z4704,(R Z7798 u99 99),(R u1 Z830 1)⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,⟨Z2635,(R Z5994 u68 68),Z2635,Z2635⟩,⟨Z3613,(R Z6801 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z6964 u99 99),(R u1 Z45 1)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨Z2052,(R (R Z5577 u93 93) u117 117),Z2052,Z2052⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6268 u99 99),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4243 u56 56) u120 120),(R Z7156 u99 99),(R u7 Z338 7)⟩,⟨(R Z1392 u75 75),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2310,(R (R Z5706 u56 56) u120 120),Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z6516,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z659,Z4528,(R Z7571 u99 99),Z659⟩,⟨(R u1 Z1675 1),Z5261,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3427,(R (R Z6721 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u26 Z878 26),(R Z4910 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1885,Z5483,Z1885,Z1885⟩,⟨Z2670,(R Z6034 u75 75),Z2670,Z2670⟩,⟨Z3661,(R Z6820 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z4082,(R Z7039 u75 75),Z194⟩,⟨(R u7 Z1139 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6378,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4358 u56 56) u120 120),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5155 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z5733,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3233 u64 64),Z6572,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,Z4585,(R Z7633 u28 28),Z705⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,(R Z6742 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z935,(R Z4933 u117 117),Z935,Z935⟩,⟨Z1926,(R Z5504 u117 117),Z1926,Z1926⟩,⟨(R (R Z2717 u84 84) u120 120),Z6092,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3733,(R (R Z6843 u28 28) u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z284,(R Z4139 u84 84),(R Z7061 u99 99),Z284⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5062 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5640 u56 56) u120 120),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6420,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7285 u75 75),(R Z488 u76 76)⟩,⟨Z1578,(R (R Z5183 u84 84) u117 117),Z1578,Z1578⟩,⟨(R u126 Z2388 126),Z5762,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨(R u16 (R u12 Z765 12) 16),(R (R Z4664 u56 56) u120 120),(R (R Z7734 u28 28) u99 99),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1759,(R Z5423 u93 93),Z1759,Z1759⟩,⟨Z2598,(R Z5958 u68 68),Z2598,Z2598⟩,⟨Z3566,(R (R Z6762 u68 68) u75 75),Z3566,Z3566⟩⟩,⟨⟨Z982,(R Z4968 u93 93),Z982,Z982⟩,⟨Z1965,(R (R Z5528 u93 93) u117 117),Z1965,Z1965⟩,⟨(R u62 Z2780 62),Z6162,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z6871 u68 68),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37425 ok37425)
