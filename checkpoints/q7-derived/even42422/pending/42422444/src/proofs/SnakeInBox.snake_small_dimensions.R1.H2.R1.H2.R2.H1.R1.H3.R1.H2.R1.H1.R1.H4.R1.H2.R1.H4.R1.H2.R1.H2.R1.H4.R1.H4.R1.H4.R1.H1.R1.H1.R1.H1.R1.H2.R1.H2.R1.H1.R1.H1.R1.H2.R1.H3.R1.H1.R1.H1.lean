import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36023 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 93468420816916) (lf 155653)) (node (lf 100617059360931) (lf 1008900880973791272) (lf 999913472794493008) (lf 100617059360931)) (node (lf 128107132035269) (lf 7114358842) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 1130500274902138922) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1138699) (lf 94560953106443) (lf 8781397859094644441110) (lf 1138699)) (node (lf 4228243495) (lf 1035944469373550632) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 134703462678598) (lf 958517) (lf 958517))) (node (node (lf 5570256915) (lf 112159514787898) (lf 114362765934666) (lf 5570256915)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830006422) (lf 134702523580428) (lf 135254830006422) (lf 135254830006422)) (node (lf 3350935) (lf 90169080578056) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 864776894657495068) (lf 8781695105466144456742) (lf 846763051944411276)) (node (lf 15235375299) (lf 1035927976698921014) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 16845684774) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8781532959386884407304) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3457393) (lf 7010501419716539875348) (lf 1204363)) (node (lf 57727649128485) (lf 136347495333928) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 8265123235300205346880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 909415) (lf 1103489672657010736) (lf 909415) (lf 909415))) (node (node (lf 95118293082253) (lf 9060515880) (lf 108861986488346) (lf 95118293082253)) (node (lf 35737416605737) (lf 136347495776296) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 138001460928574) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 134704133767248) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 112159514984524) (lf 828755800930730020) (lf 117108525670547)) (node (lf 35738356244535) (lf 918839882200645684) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 16845537300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 7010501413119470108680) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 864776894657544220) (lf 8191210149419573297200) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 918834386655871030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365607) (lf 958552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 6051198665889813790732) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 7674638249566820237332) (lf 4630814725)) (node (lf 26941055131685) (lf 123151745237032) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 954873078876897352) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385142991847472) (lf 138001461477438) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1187979) (lf 100064886702132) (lf 130852890460196) (lf 1187979)) (node (lf 3959857203) (lf 819749697295401004) (lf 3959857203) (lf 3959857203)) (node (lf 1745107) (lf 1130494775062216712) (lf 1745107) (lf 1745107)) (node (lf 2056413) (lf 6272523563778688778248) (lf 2056413) (lf 2056413))) (node (node (lf 5972877333) (lf 123154631311456) (lf 101166076330020) (lf 5972877333)) (node (lf 1581121) (lf 1008918473160097844) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 1130488178931875862) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 7822320292945868685340) (lf 1044943977549987910) (lf 12013854883)) (node (lf 15503843527) (lf 1035927976967716918) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1103490771363348516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 91268860657676) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 85764591550475) (lf 8560226080294565445652) (lf 1122439)) (node (lf 103915460010125) (lf 981894675969933352) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1008918473428697164) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 138001460691006) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 100059450884103) (lf 13154844740) (lf 1140957193)) (node (lf 105015777091763) (lf 9150503889449974857772) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 137997836812296) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 7305577260705321746440) (lf 7449862207) (lf 7449862207))) (node (node (lf 120407194837147) (lf 900805692213231644) (lf 8781442903887011250214) (lf 120407194837147)) (node (lf 1153027620096901296) (lf 1035951066443415604) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008928926708908190) (lf 16845586458) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 891813890416492552) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 9150566931048665137180) (lf 8191246189211708604484) (lf 94569074278532)) (node (lf 57730333745221) (lf 112157300195386) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274569) (lf 1130507971215212582) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 828759097855049740) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 107762072190996) (lf 548883)) (node (lf 819750800901554310) (lf 1116987273641295912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747652) (lf 7822320312737077985344) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 100064618266664) (lf 7453367393773962166294) (lf 614411)) (node (lf 11879702695) (lf 119853479051304) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1035951066443448416) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1130531063107223622) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 9328951354) (lf 14898937944) (lf 14161191059)) (node (lf 16644571321) (lf 100062672109620) (lf 16644571321) (lf 16644571321)) (node (lf 6510288981) (lf 1130512367516958732) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 104462731952136) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 981870486713958428) (lf 792726998811541546) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 8043645207327418089526) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 16845766704) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 8191246156226359771144) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3424627) (lf 738671708655091732) (lf 1597587)) (node (lf 10920940892388331913224) (lf 918834384642424872) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410282221763) (lf 1008911876358930496) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902862) (lf 1103492971191943216) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 126453166161960) (lf 6493992588950267789338) (lf 112711552966797)) (node (lf 3288670225) (lf 900814488306352172) (lf 3288670225) (lf 3288670225)) (node (lf 123709085524113) (lf 138004682154094) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 1130534362313244752) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 116558702747794) (lf 1008922873824018516) (lf 828759099465662500) (lf 116558702747794)) (node (lf 4228341815) (lf 105559827677236) (lf 4228341815) (lf 4228341815)) (node (lf 122610379350219) (lf 134702523645972) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 8781388844198808289288) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 1008892084880883740) (lf 1044931877553242160) (lf 2617548835)) (node (lf 954875284611965060) (lf 954863183272247350) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 65427854647335) (lf 16846143582) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440961) (lf 7453151215494289850380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 101165002588180) (lf 13221568645)) (node (lf 1351106279510458404) (lf 136347495383080) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849541) (lf 981894677043822664) (lf 121509793849541) (lf 121509793849541)) (node (lf 958515) (lf 138002266783818) (lf 958515) (lf 958515))) (node (node (lf 1695889) (lf 105562444922932) (lf 111061815083046) (lf 1695889)) (node (lf 12282388627) (lf 94564711350316) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1130500272620437512) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 7305541231908302716936) (lf 2105565) (lf 2105565))) (node (node (lf 153937533632520) (lf 9329000548) (lf 7674728330355460833316) (lf 153937533632520)) (node (lf 106115691421881) (lf 1117004865827602484) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832804045) (lf 1130493676490096662) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 765686709349597192) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 7822338307344378200092) (lf 1044946176573243466) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1008911876090232890) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 1103496268921569316) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490121) (lf 104463000387596) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 85770967138332) (lf 12349259798) (lf 1122313)) (node (lf 8707655931444491223180) (lf 109958276907048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1117004865827799116) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1103490773510832196) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 1507416) (lf 5435957257)) (node (lf 101717107859607) (lf 8486457131592242069548) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 1103512759717183496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 210014103650366) (lf 8781316786604770230280) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 981871590655615114) (lf 1008892084880736284) (lf 1044936279760633894) (lf 981871590655615114)) (node (lf 5033746499) (lf 7114358836) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818520) (lf 1130500273828397082) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195179) (lf 999900281473581064) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 1035913683048103964) (lf 936856480538820676) (lf 1368103)) (node (lf 48933703852041) (lf 1035944469373550650) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258185) (lf 1130512369261789222) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 909828289194442764) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 9932832788) (lf 1138821)) (node (lf 8486322024707295297670) (lf 109955995041832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747592) (lf 9150485886046581620800) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1630363545428901930) (lf 1130525563669954602) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1663115) (lf 105562444922920) (lf 8191246163922941165590) (lf 1663115)) (node (lf 12819226795) (lf 1035951066443415592) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 1117019159478976612) (lf 5436465225) (lf 5436465225)) (node (lf 974903) (lf 1130517869235929162) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 9329000506) (lf 130857453863016) (lf 12013756563)) (node (lf 1414164371814629418) (lf 116553870164020) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 1130517865075179532) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 114358336749576) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 85769020932124) (lf 8781505956480817807402) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 864791191127326774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604255219359170628) (lf 16845881406) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522871) (lf 909801897425715208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7231871355800711905300) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 100062269456424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 105560230625344) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 96764875702320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 136348502523944) (lf 12349374500) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 1008900880973856812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 1130484879457419272) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 138004682096728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 119856096378970) (lf 7453277329477995986980) (lf 1237015)) (node (lf 106115691372719) (lf 918844280247222324) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029675210) (lf 1103490770289606676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 7010510420318724866056) (lf 3227927) (lf 3227927))) (node (node (lf 6644097059) (lf 7379562406379015110684) (lf 1044939579503476798) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 1130494776941264932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 855765298966937620) (lf 11074183301)) (node (lf 97318390292645) (lf 981890277923356712) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1117002666804543560) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 138003608961118) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 116557561364532) (lf 127554489745446) (lf 1302663)) (node (lf 11363716796102272647188) (lf 7822284272944942678060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569875) (lf 1103489669972656136) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 81372987424776) (lf 2007229) (lf 2007229))) (node (node (lf 32437539397651) (lf 1117019160754192486) (lf 1044925280483475492) (lf 32437539397651)) (node (lf 141300197744817) (lf 1035944469373550644) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338139) (lf 1130507970141470742) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 7305703361494888349704) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 8043735265026314502172) (lf 130854232637528) (lf 55528357437477)) (node (lf 57729796874311) (lf 1116998268757737530) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1103509463061299236) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342667) (lf 114358605185036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899282953) (lf 954848891969896476) (lf 10067050518) (lf 4899282953)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 9150566961834990714964) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 134703328460868) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 100064618643510) (lf 12751405118) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005335) (lf 16845471756) (lf 14967005335) (lf 14967005335)) (node (lf 141303889002688) (lf 7231799291609604079624) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944730714125) (lf 1116978477548240924) (lf 7453376409769309945894) (lf 15944730714125)) (node (lf 13356277955) (lf 136347495776308) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490641) (lf 1130512368456482842) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391789) (lf 7453340364479616499720) (lf 3391789) (lf 3391789))) (node (node (lf 56628003282983) (lf 94561490010152) (lf 8560199086184591867974) (lf 56628003282983)) (node (lf 99135754491495030974873608) (lf 119853479051322) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 57731139051561) (lf 1130517866820010022) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375457) (lf 882782498684698636) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 6125057704176870785044) (lf 1138823)) (node (lf 26940786663433) (lf 123151745187880) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 954868680830386240) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 101166881873968) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 116557292929064) (lf 93468823470106) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 7114358824) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 137998776573974) (lf 6510223433) (lf 6510223433)) (node (lf 16712130743) (lf 1103509465611436106) (lf 16712130743) (lf 16712130743))) (node (node (lf 3557007381) (lf 1035933476740448320) (lf 747687704002871332) (lf 3557007381)) (node (lf 12953559213) (lf 126450682773556) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449987481672) (lf 1130534357749841932) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178765) (lf 6125057697579801018376) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 101166881636400) (lf 6375858207)) (node (lf 117111747322053) (lf 9150485880549023481910) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 16443326538) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 1044909887320686600) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 8191102047635353419796) (lf 2483134469)) (node (lf 95669055742090) (lf 105557411708968) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921925) (lf 7822338331533634011208) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 1130531061630828592) (lf 7449747505) (lf 7449747505))) (node (node (lf 647185) (lf 864785690750451723) (lf 114360215797796) (lf 647185)) (node (lf 105564995960976) (lf 1116987273641361452) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107603027) (lf 16845438984) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 5534653800828964536328) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1117012563684425818) (lf 8781442902787499622436) (lf 12282159251)) (node (lf 105565935550622) (lf 109957874253876) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956382669815962) (lf 1103509461987557396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424537) (lf 7674593206973476683784) (lf 3424537) (lf 3424537))) (node (node (lf 11476967587) (lf 864776897073512476) (lf 107764488273988) (lf 11476967587)) (node (lf 13490512067) (lf 9150593966940080570422) (lf 13490512067) (lf 13490512067)) (node (lf 131407277777063) (lf 134702523777060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342661) (lf 675616915825278988) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 3473791) (lf 882786896731209748) (lf 73735)) (node (lf 95119232770189) (lf 105560230330408) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 1130512370872401982) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 126452897726516) (lf 108863462883376) (lf 1695903)) (node (lf 65425170161703) (lf 9150449846254446313516) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308436063486623812) (lf 1130514566271811592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445858999802391134396) (lf 6493920521460625080328) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85231410240267290920763402) (lf 85765396955164) (lf 7305703377987562766374) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 119853479051316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321423) (lf 1130517865746268182) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 8560081958509419560968) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 9150539909450900865052) (lf 8560181067388035842110) (lf 88253503491431971867082756)) (node (lf 57729259986953) (lf 109957874253882) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 1130496976098770982) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 738667310608580620) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 85769020735499) (lf 6493992586751244533782) (lf 900799099506311300)) (node (lf 7449485359) (lf 1117004865827602472) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1035944469373681748) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 1130534361507938372) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 100064618692662) (lf 13154058308) (lf 1204243)) (node (lf 9076653869361651826838) (lf 100059450884148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830104774) (lf 1130494775330652172) (lf 135254830104774) (lf 135254830104774)) (node (lf 3252619) (lf 84671522357256) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 774704904525938716) (lf 8781559997477323096102) (lf 86322065875085)) (node (lf 13624729795) (lf 954863182198292534) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564942032) (lf 1130534358689366042) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 7453367386077380771848) (lf 3211569) (lf 3211569))) (node (node (lf 88859811084653856798556166) (lf 900814488306286632) (lf 8560226107782356140102) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 123152013983802) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 1130531060959739942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490145) (lf 84672327663636) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 96766955749396) (lf 286725)) (node (lf 127005338427555) (lf 94564711235624) (lf 1044949469739286608) (lf 127005338427555)) (node (lf 114912455598217) (lf 136347495727162) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 106507) (lf 94567328481320) (lf 6494019608349008805910) (lf 106507)) (node (lf 7449468967) (lf 116555346772008) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 119853881786458) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 138001997561926) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 119855827861562) (lf 13556711498) (lf 10134659219)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568218308758) (lf 1130507969470382092) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3416479) (lf 91268592222216) (lf 3416479) (lf 3416479))) (node (node (lf 990878240020267148) (lf 900805692213329948) (lf 828759099868315690) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 100062672142390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 16845717546) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 7453376393276635529224) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7231862348601457147924) (lf 1335435)) (node (lf 57727112224777) (lf 100059450884136) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918090) (lf 981890278594658368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 1130511270421233712) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552868493) (lf 6711214091) (lf 111061009776666) (lf 112711552868493)) (node (lf 3288703017) (lf 819749693805723692) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573321) (lf 138001997799494) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 1130525566220091472) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108525670533) (lf 1035940073810214988) (lf 7231889378995314442276) (lf 117108525670533)) (node (lf 4362592315) (lf 954868679756480564) (lf 4362592315) (lf 4362592315)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 7305649318299359805448) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 918820090991296540) (lf 7674728336952530599984) (lf 14966579351)) (node (lf 918844288368394372) (lf 9150503894947532996662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 56631493189671) (lf 2007128) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 792714904183635988) (lf 9463472261)) (node (lf 26941055131661) (lf 6711361576) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 9150539933640156676168) (lf 121510062301387) (lf 121510062301387)) (node (lf 202317119488048) (lf 134703329247300) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1187975) (lf 9328607284) (lf 96768163708966) (lf 1187975)) (node (lf 3557187603) (lf 9150404810258172526636) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 1103475376321282056) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 6493884492663606050824) (lf 2056381) (lf 2056381))) (node (node (lf 5972877321) (lf 1117015861950873696) (lf 999900283352629284) (lf 5972877321)) (node (lf 175926223028272) (lf 112156897542196) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 16442900502) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 6494019600652427411464) (lf 3326235) (lf 3326235))) (node (node (lf 15235080355) (lf 8265042150715703230492) (lf 1071965575314260038) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 900825483422728250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 1130512369127571492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 93467883945996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 85771235426332) (lf 1044916484390453268) (lf 1237127)) (node (lf 130303739076749) (lf 1008916274136809512) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9150593979034708475980) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130525565012131902) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 100064886734902) (lf 13289062470) (lf 3288473613)) (node (lf 101717107957911) (lf 8043735273822407524396) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1130525561388253192) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640652382) (lf 7674512142180183867400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 918820090991149084) (lf 855785095410728998) (lf 120407060603027)) (node (lf 1597507) (lf 123152416636980) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1130493676758532122) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 909828288926007304) (lf 3408169) (lf 3408169))) (node (node (lf 11074289796) (lf 1008892085149630492) (lf 8560181070686570725444) (lf 11074289796)) (node (lf 48933166948361) (lf 1117004865827602490) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274537) (lf 1103489671985922086) (lf 7047274537) (lf 7047274537)) (node (lf 3178841) (lf 7674638245168773726220) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 108861583835156) (lf 548899)) (node (lf 1035923583015338118) (lf 100059182432296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 8043681241621995257920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 9328607272) (lf 7674728322658879438870) (lf 1155211)) (node (lf 12819243183) (lf 119853881704488) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 123152416669792) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1103512763877933126) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 126453166161978) (lf 15570108504) (lf 10403111059)) (node (lf 34638576115739) (lf 1116992771199516724) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 1103492968776024076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3547567) (lf 107761266884616) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651824268) (lf 1008892084880834588) (lf 101166478983210) (lf 990895282651824268)) (node (lf 55530505183301) (lf 8265006136212335362102) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1507445) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 8560181037701221892104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3473779) (lf 8191093040436098662420) (lf 1597603)) (node (lf 1400875) (lf 954863182198259752) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 8486511185782886891584) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040902830) (lf 1130514568956166192) (lf 16040902830) (lf 16040902830))) (node (node (lf 6346382602072256233604) (lf 9060565032) (lf 747682206444732442) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 918828887084269612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322191048) (lf 1103458883646619656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456441) (lf 138003608223832) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558232961156) (lf 1035944471588290644) (lf 7010555471708161441828) (lf 116558232961156)) (node (lf 4228341791) (lf 1035933474257109044) (lf 4228341791) (lf 4228341791)) (node (lf 122610379350171) (lf 138001058529300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 6272640657369000624136) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 85768618328092) (lf 8781695110963702595632) (lf 2885984291)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 16443572328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 7674512144379207122956) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 999900282278887444) (lf 10000375941)) (node (lf 1351106279510458380) (lf 900825483422728232) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 9150566955237920948296) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 134704134553680) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 109960223064116) (lf 114360350015526) (lf 1302667)) (node (lf 100067571941522) (lf 94565114003500) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728707) (lf 134702523547656) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 7453115184498247565320) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 136348770959460) (lf 909817290588504100) (lf 1269787)) (node (lf 106115691421873) (lf 981901273039798324) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832803997) (lf 1130496975025029142) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 828759097586614280) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 918820092602056732) (lf 114361558040656) (lf 1351717)) (node (lf 57729259987013) (lf 105559827677242) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 1130517866685792292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195211) (lf 107761535320076) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751537157) (lf 85765799510027) (lf 104463671476246) (lf 2751537157)) (node (lf 8707709976289488486540) (lf 1117002666804314152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130512371275055172) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 14899675230) (lf 5436219409)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 5682272789415183171592) (lf 17249018081) (lf 17249018081))) (node (node (lf 981870491076804746) (lf 85768618180636) (lf 1071957877524906022) (lf 981870491076804746)) (node (lf 5570617411) (lf 136347495727156) (lf 5570617411) (lf 5570617411)) (node (lf 193520556818512) (lf 138001058578458) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244331) (lf 1044936277747367944) (lf 3244331) (lf 3244331))) (node (node (lf 30239321546787) (lf 1116978477548732444) (lf 8560226106682844512324) (lf 30239321546787)) (node (lf 57729796874249) (lf 116555346772026) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258153) (lf 1103492970520854566) (lf 7047258153) (lf 7047258153)) (node (lf 3473755) (lf 936849886958714892) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 122055723565076) (lf 1204357)) (node (lf 26940786663461) (lf 112155286732840) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044949476249731208) (lf 918839883811356736) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1630361895557480490) (lf 1103509463463952426) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155085) (lf 109960223064104) (lf 7674755344256643710998) (lf 1155085)) (node (lf 16040452267) (lf 123152416636968) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 136347495776356) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 134703731114058) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 136348502523962) (lf 6494001601647080685604) (lf 14161240211)) (node (lf 1414164371814629402) (lf 119852807700532) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288969) (lf 1130525561656688652) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 9127526408) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1116978477548339228) (lf 936842186887659562) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 9150449851752004452406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604255219359170596) (lf 16845930564) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3359035) (lf 936823495189987336) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 7305658332095684329492) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1035927976698888232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981896882577490058) (lf 1116998268758032448) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 134701986283568) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 136348770959400) (lf 104464611000356) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 94564711301164) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322158224) (lf 1130485978969063432) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284664) (lf 1130534363252768862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691241495) (lf 1035947770391609434) (lf 7674638258362913259556) (lf 3691241495)) (node (lf 106115691372703) (lf 954873077803057204) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956933029675162) (lf 1103496267847827476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 3422904355) (lf 7822284264148849655836) (lf 891820490707484740) (lf 3422904355)) (node (lf 12027736542807803314182) (lf 1008906378800791606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608643271) (lf 1130496975964553252) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178821) (lf 7231799293808627335180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 103915728511147) (lf 1008911876090232872) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1035937872572366920) (lf 130306155323589) (lf 130306155323589)) (node (lf 811059) (lf 134705745166440) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 119855827861556) (lf 130853024677926) (lf 1433735)) (node (lf 1387172460461588500) (lf 8265006130714777223212) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 1103490769484300296) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 6051198663690790535176) (lf 1941725) (lf 1941725))) (node (node (lf 50029725442067) (lf 136347495776267) (lf 1071946878650351652) (lf 50029725442067)) (node (lf 106115557171377) (lf 116555346772020) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376087631) (lf 1130512368188047382) (lf 6376087631) (lf 6376087631)) (node (lf 3195173) (lf 7674638242969750470664) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 8265096193911231774748) (lf 1044957171689521246) (lf 55528894308389)) (node (lf 44535120453641) (lf 954873077803057210) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 1103512761596231716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 9395961868) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605864921497911300) (lf 954848892238331932) (lf 122055857782806) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 112156897542184) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1008922871475208276) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 100064887078966) (lf 127556100358206) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 1035922479141126188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 1103472078054785036) (lf 14161600663) (lf 14161600663)) (node (lf 3162371) (lf 7453160220494521352200) (lf 3162371) (lf 3162371))) (node (node (lf 156132597514260) (lf 774704901304713244) (lf 891803991590617126) (lf 156132597514260)) (node (lf 13624713411) (lf 864791188308705334) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 1130514567479771162) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 8560145008904202862600) (lf 3457325) (lf 3457325))) (node (node (lf 56628540153895) (lf 819749693805658152) (lf 8781560015069509140550) (lf 56628540153895)) (node (lf 99135754527527676485861384) (lf 1035947767908483130) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032777) (lf 137999850078246) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 82473304375316) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 6272631656766815633428) (lf 1204359)) (node (lf 57727649128487) (lf 6711312424) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 134702523875376) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000833945388945089052676) (lf 116553870016523) (lf 12349292570) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 136347495727144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 2056309) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 1130531063375659082) (lf 2023655) (lf 2023655))) (node (node (lf 5704491029) (lf 109960223293512) (lf 8560036937906308562980) (lf 5704491029)) (node (lf 12953559197) (lf 7114014772) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 1103464382010146836) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 6272631650169745866760) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 819740900799725596) (lf 999900284157935664) (lf 10671579287)) (node (lf 117111478853765) (lf 8265060179407863906358) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 16845979722) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 1071931485487562760) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 6494019607249497178132) (lf 4630618117)) (node (lf 94569476931722) (lf 109955995090984) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 8265060189303468556360) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047094321) (lf 1103512762401538096) (lf 7047094321) (lf 7047094321))) (node (node (lf 253959) (lf 900814492802809900) (lf 11006574628) (lf 253959)) (node (lf 105564995944592) (lf 819749694074175532) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933443) (lf 1103472077786349576) (lf 5704933443) (lf 5704933443)) (node (lf 3113076) (lf 76974940848136) (lf 3113076) (lf 3113076))) (node (node (lf 12282224791) (lf 123154362826848) (lf 855785095276511268) (lf 12282224791)) (node (lf 105565935485086) (lf 109958276907060) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305051) (lf 1130531059751780372) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 747672310840082440) (lf 3522841) (lf 3522841))) (node (node (lf 12013838499) (lf 8486367050803601473564) (lf 1044942878038360132) (lf 12013838499)) (node (lf 13893181639) (lf 1035927976699265078) (lf 13893181639) (lf 13893181639)) (node (lf 135805324288199) (lf 138001058660388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 6051225687487578062860) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3506559) (lf 7674737328758622568468) (lf 188423)) (node (lf 97318390243469) (lf 1116998268757737512) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 954875277900152908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 126453166161972) (lf 114361021104176) (lf 1695919)) (node (lf 11437512784544503578662) (lf 7822320301741961707564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308436063486623764) (lf 1103496267042521096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986864223) (lf 828743704423596040) (lf 7986864223) (lf 7986864223))) (node (node (lf 85232590831888008332066826) (lf 819740897712603164) (lf 792724799788285990) (lf 85232590831888008332066826)) (node (lf 1153027620231151800) (lf 119853881704500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 1130525562327777302) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 8781442887394336833544) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 8265123215508996046876) (lf 909831584239665214) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 1117002666804314170) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 1103478676869480486) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 747674509863337996) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960357789828) (lf 1116978478555529244) (lf 828752501456273430) (lf 109960357789828)) (node (lf 3154468903) (lf 981901273039798312) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 116555346903124) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 1130514570432561222) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 100064887128118) (lf 122058944790596) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 864791188308672564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122059885166742) (lf 1130496974353940492) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260675) (lf 6051225685288554807304) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230805) (lf 9150359765465805717532) (lf 936839987864404006) (lf 121506572230805)) (node (lf 14161600707) (lf 981884780365168694) (lf 14161600707) (lf 14161600707)) (node (lf 140752589668560) (lf 16443015204) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244337) (lf 7674728314962298044424) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120682653817520134) (lf 918828887084204072) (lf 999907975236354118) (lf 88859811120682653817520134)) (node (lf 128107132035271) (lf 1035951066443415610) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 1103512761730449446) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 693635712381304852) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3506533) (lf 12349243412) (lf 548869)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 8781695128555888640080) (lf 127005875298467)) (node (lf 128106595131529) (lf 126450951569466) (lf 128106595131529) (lf 128106595131529)) (node (lf 16644907208) (lf 1130507971483648042) (lf 16644907208) (lf 16644907208))) (node (node (lf 221195) (lf 9060122664) (lf 7305703369191469744150) (lf 221195)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 1117012562409193562) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 119856096297018) (lf 13959364688) (lf 10403094675)) (node (lf 16644513974) (lf 100062269456436) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332425) (lf 1130511268005314572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 96766150443016) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873428) (lf 918820090991247388) (lf 7231916403891613597738) (lf 990895282651873428)) (node (lf 1613893) (lf 1116992771199549494) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 11812118576) (lf 6778806339) (lf 6778806339)) (node (lf 3473717) (lf 7674737322161552801800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3539313) (lf 7305649324896429572116) (lf 1597579)) (node (lf 57727649128457) (lf 864791188308672552) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 1103490772168654896) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 9328951336) (lf 114359544709146) (lf 112710479093893)) (node (lf 4362477613) (lf 94561892728876) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 138002266234954) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 1103509466014089296) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771907383428) (lf 1117004867103031372) (lf 7674611236765148987428) (lf 85771907383428)) (node (lf 4362592311) (lf 981890277923356724) (lf 4362592311) (lf 4362592311)) (node (lf 1558297154224275482) (lf 1103473178103300116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 738665111585325064) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 954848888547131420) (lf 882802289893998640) (lf 14966841503)) (node (lf 954873085387358340) (lf 8043735279319965663286) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 65428391780391) (lf 2056280) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375425) (lf 6493920523659648335884) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 855785094202769428) (lf 10000343173)) (node (lf 24741897609229) (lf 126450682773544) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 8265123239698251857992) (lf 130306155323595) (lf 130306155323595)) (node (lf 974965) (lf 134703463465030) (lf 974965) (lf 974965))) (node (node (lf 1302673) (lf 105557411659783) (lf 12349390886) (lf 1302673)) (node (lf 3959873587) (lf 900814488306401324) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1130496974085505032) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7010393326728413020168) (lf 2105589) (lf 2105589))) (node (node (lf 5972860937) (lf 1117015862219309152) (lf 1044936279626416164) (lf 5972860937)) (node (lf 21475369022) (lf 1035940071326974004) (lf 21475369022) (lf 21475369022)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7010528434717234380808) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 900805694092541980) (lf 936859785516154954) (lf 12013887651)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 1103492970386636836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408201) (lf 96766418878476) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 85770967089180) (lf 1071938082557329428) (lf 1368199)) (node (lf 6936768500368374268044) (lf 109957874253864) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1035940071327170636) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130531062570352702) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 918834388870463542) (lf 13557497930) (lf 5435957261)) (node (lf 105015777091751) (lf 8265096202707324796972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 1103509461182251016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 210014640652350) (lf 666607517547266056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 711654513434574986) (lf 954848888546983964) (lf 891813892429758502) (lf 711654513434574986)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1130494776270176282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 936849886690279432) (lf 3457321) (lf 3457321))) (node (node (lf 94569074278532) (lf 8486511165991677591580) (lf 8781541999571487998020) (lf 94569074278532)) (node (lf 57729259970569) (lf 1008922871206674490) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 1130511269750145062) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 792710506137124876) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 111060607123476) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 3892740136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8265042170506912530496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1630363545429098570) (lf 1130517867088445482) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 105562176487464) (lf 7674737329858134196246) (lf 1269899)) (node (lf 16040468655) (lf 1117012562409111592) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092566125297862) (lf 1117015860944076896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 1130534361642156102) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 9060565050) (lf 15972810840) (lf 12013723795)) (node (lf 34638576050203) (lf 105557411708980) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 1130514566540247052) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 108860778528776) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 85768618278940) (lf 999900283755282474) (lf 1302559)) (node (lf 55531042054213) (lf 864791190724673590) (lf 55531042054213) (lf 55531042054213)) (node (lf 126459072495778) (lf 2007224) (lf 126459072495778) (lf 126459072495778)) (node (lf 3408183) (lf 8781541966586139164680) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 6494001592850987663380) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 981884780365135912) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1103496269726875696) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7526974222789667537028) (lf 9329000488) (lf 91270471270436) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 954857684640104492) (lf 106114751783085) (lf 106114751783085)) (node (lf 8265082710607389065360) (lf 1130480481410842632) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185273) (lf 134705744511064) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 7231916400593078714404) (lf 954848892909928580)) (node (lf 4228309039) (lf 105560230330420) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 1103489670777962516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 6494001586253917896712) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 85769020981276) (lf 104465953390654) (lf 2886000675)) (node (lf 56630151028807) (lf 8486484158687564480566) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 16846274670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 6051207673089068548108) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 1044936278552674324) (lf 11074117765)) (node (lf 1351104630041640972) (lf 918839882200645672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 1008916274405441608) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 138002669437008) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 109960491499572) (lf 11140792358) (lf 1433739)) (node (lf 1387172460461703204) (lf 1116987273641410604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728659) (lf 138001058430984) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 7674476113383164837896) (lf 2007277) (lf 2007277))) (node (node (lf 32437673631771) (lf 126453166194790) (lf 936838888352776228) (lf 32437673631771)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 7010555456314998652936) (lf 3490077) (lf 3490077))) (node (node (lf 55528894275619) (lf 8486421093999130017820) (lf 1044949475108126800) (lf 55528894275619)) (node (lf 40136939708425) (lf 1035933474257109050) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 134701180977188) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244363) (lf 108861046964236) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2751602697) (lf 85771235573788) (lf 107762206408726) (lf 2751602697)) (node (lf 8707709974640019669132) (lf 954875276826345512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 8265123246295321624660) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1103496271069052996) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 1008906381149601846) (lf 15570763880) (lf 9731940489)) (node (lf 105015642742935) (lf 981879283881033772) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1130485979237498892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018049) (lf 82472499068936) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 1035913683047612444) (lf 7674728331454972461094) (lf 981871590588432522)) (node (lf 5570650179) (lf 126450951569460) (lf 5570650179) (lf 5570650179)) (node (lf 193520556769360) (lf 1130507970409906202) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260715) (lf 1071957875511640072) (lf 3260715) (lf 3260715))) (node (node (lf 56627600613411) (lf 1035913683316555804) (lf 999906875724726340) (lf 56627600613411)) (node (lf 57730333745161) (lf 1117009263874179130) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500738633) (lf 1130514568285077542) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 101164465717260) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 127553281785876) (lf 1335429)) (node (lf 22542605918217) (lf 116553870114856) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 8043735284817523802176) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1130531061228175402) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740152582149) (lf 112155286634503) (lf 90170288537626) (lf 24740152582149)) (node (lf 12819226791) (lf 1117015860944044072) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1117019159479009382) (lf 5436448841) (lf 5436448841)) (node (lf 16712130791) (lf 138002265997386) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 136348770959418) (lf 828753601907441700) (lf 1220629)) (node (lf 1414164371814563866) (lf 123151745237044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120967257) (lf 1103509461450686476) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 122054918258696) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 7084369465202851627036) (lf 882806693846089776) (lf 4228112407)) (node (lf 117111478853827) (lf 8265042165009354391606) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604253569890156580) (lf 16443293766) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391803) (lf 8560226073697495678984) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 7674593213570546450452) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 100062672109608) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982089117834) (lf 9150620994035402981440) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449944145) (lf 1130525564072607792) (lf 7449944145) (lf 7449944145))) (node (node (lf 253969) (lf 94561490010123) (lf 107763145932836) (lf 253969)) (node (lf 97318457409680) (lf 1035922479140732972) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1130488177992351752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1121531563521933496) (lf 1103512766159634536) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 792723700276658212) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 981894675969933364) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029609626) (lf 1130517865612050452) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 6644129827) (lf 8043645193033766928412) (lf 909834889216999492) (lf 6644129827)) (node (lf 12027736546106405347334) (lf 8486511180285328752694) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643239) (lf 1103478676735262756) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195205) (lf 7453160222693544607756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 7453367392674450538516) (lf 13221798021)) (node (lf 97318390292621) (lf 105559827677224) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 9150620998433449492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 138004280049768) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 123154362794036) (lf 12349472816) (lf 1695879)) (node (lf 1499191) (lf 864785693166534700) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 1130512367248523272) (lf 48933972369477) (lf 48933972369477)) (node (lf 1941693) (lf 6124985639985762959368) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 136348770959466) (lf 8781695104366632828964) (lf 50031738724379)) (node (lf 141300197695665) (lf 1117009263874179124) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087583) (lf 1130514567211335702) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 792708307113869320) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 954848889621086236) (lf 1071978769453793374) (lf 55528894341157)) (node (lf 57730333745223) (lf 981894675969933370) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1130534359360454692) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 6493992581253686394892) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 981870490002604060) (lf 127553416003606) (lf 79174032212100)) (node (lf 3288719399) (lf 1035940071326973992) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8486511196778003169364) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1103509465208782916) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 108864805060676) (lf 14026940553)) (node (lf 9076653869361651925142) (lf 94565114347564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 1130493675819008012) (lf 16577716423) (lf 16577716423)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075))) (node (node (lf 156132597514252) (lf 7084324429206577840156) (lf 909818390100131878) (lf 156132597514252)) (node (lf 14161584323) (lf 900819985864540214) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 1130517866014703642) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 8781505937789120135176) (lf 3522861) (lf 3522861))) (node (node (lf 56628540137507) (lf 94561892663336) (lf 936857580050448454) (lf 56628540137507)) (node (lf 114912455614661) (lf 119853881704506) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032745) (lf 1130525563401519142) (lf 8121032745) (lf 8121032745)) (node (lf 3440993) (lf 6124994653782087483412) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 6493992585651732906004) (lf 1335431)) (node (lf 57727112241161) (lf 126450682724392) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979607107) (lf 954868681233039424) (lf 58829979607107) (lf 58829979607107)) (node (lf 909419) (lf 138001058758704) (lf 909419) (lf 909419))) (node (node (lf 81000834017446539126980612) (lf 116557561364520) (lf 104463939911706) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 126450951569448) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 137999716098084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 1103512764146368586) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704687637) (lf 1117002668079775816) (lf 8781397866791225835556) (lf 5704687637)) (node (lf 12684992669) (lf 136347495383092) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 1130485979774369812) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 6493992579054663139336) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 8486322014807327686684) (lf 1044936280431722544) (lf 12819095707)) (node (lf 117111747289221) (lf 918834386253217846) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 16443375696) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 8781695088973470040072) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 828759098391920660) (lf 2483200005)) (node (lf 95668988559498) (lf 116553870164008) (lf 95668988559498) (lf 95668988559498)) (node (lf 42336231399437) (lf 9150503904843137646664) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522337872) (lf 1130534360165761072) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 385055) (lf 94567328940076) (lf 122056797306916) (lf 385055)) (node (lf 1466419) (lf 7822239236948668891180) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 1130493675550572552) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 6051162634893771505672) (lf 2105595) (lf 2105595))) (node (node (lf 819742003734659206) (lf 123154631262304) (lf 882806693040783396) (lf 819742003734659206)) (node (lf 864796144030826654) (lf 1117002666804314164) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 1103512760522489876) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 864776897476165660) (lf 936857586492899398) (lf 15235063971)) (node (lf 15503794375) (lf 100062672486454) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 1130507971080994852) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 7453178237092054122508) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3539327) (lf 7674755343157132083220) (lf 319495)) (node (lf 130304007577765) (lf 918844280247222312) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1103496270666399806) (lf 2007267) (lf 2007267))) (node (node (lf 7600842271574581133446) (lf 136348502523956) (lf 11811881008) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 9150485875051465343020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 1130517864806744072) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986864191) (lf 7010429355525432049672) (lf 7986864191) (lf 7986864191))) (node (node (lf 85232590957989897477251082) (lf 85765799608348) (lf 8191147093527231856678) (lf 85232590957989897477251082)) (node (lf 1153027620231151792) (lf 1117012562409111604) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967070927) (lf 1103509462121775126) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 855785093397463048) (lf 3260711) (lf 3260711))) (node (node (lf 94569074278532) (lf 981870487385358364) (lf 7674737355146901635140) (lf 94569074278532)) (node (lf 57729796874309) (lf 1008918473160097850) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498665) (lf 1130500274633703462) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 828755799320117260) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960827576454) (lf 94560953106439) (lf 738672808166719510) (lf 109960827576454)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 1117009263874310228) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 1103496271203270726) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 13288276038) (lf 1812127763)) (node (lf 136902151184567) (lf 900819985864507444) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104726) (lf 1103478675124649996) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293443) (lf 828747002958528520) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 819740897712701468) (lf 1044926379995103270) (lf 103914386137229)) (node (lf 15235342531) (lf 1008906378532044854) (lf 15235342531) (lf 15235342531)) (node (lf 140752589652176) (lf 16845668388) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309873) (lf 882780299661443080) (lf 3309873) (lf 3309873))) (node (node (lf 88859811120685952419553286) (lf 954857684640038952) (lf 1044943972181147718) (lf 88859811120685952419553286)) (node (lf 114912455614601) (lf 123152416636986) (lf 114912455614601) (lf 114912455614601)) (node (lf 16644907238) (lf 1130534359494672422) (lf 16644907238) (lf 16644907238)) (node (lf 3375461) (lf 90169885884436) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 104463537258516) (lf 286739)) (node (lf 127005875364007) (lf 94565113888808) (lf 1071984262045827160) (lf 127005875364007)) (node (lf 128107132035209) (lf 1117019159478976570) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076801099) (lf 1130511270018580522) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 352267) (lf 9328558120) (lf 792716003695263766) (lf 352267)) (node (lf 11879702699) (lf 1008926169741606952) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 1035947768177016922) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 1103509465343000646) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 123154631229498) (lf 127557308317776) (lf 12013707411)) (node (lf 136352328261814) (lf 1035927976698888244) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 12349145096) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873420) (lf 954848888547082268) (lf 7674638261661448142890) (lf 990895282651873420)) (node (lf 55530505150531) (lf 7822284278442500816950) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181492323) (lf 16443113520) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 891787498916200456) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3359091) (lf 7674584206371291693076) (lf 1335443)) (node (lf 10920940888539839889416) (lf 900819985864507432) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 120410416455883) (lf 9150566950839874437184) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927759) (lf 1130512369932877872) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552835717) (lf 126452897726504) (lf 10335485978) (lf 112711552835717)) (node (lf 4362477609) (lf 864785690750517292) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556881) (lf 138002668888144) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 1103512764549021776) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 954848892909928580) (lf 981901276059746388) (lf 765702102512386084) (lf 954848892909928580)) (node (lf 4362592287) (lf 1008911876090232884) (lf 4362592287) (lf 4362592287)) (node (lf 1558297154224209946) (lf 1103478675661520916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8560027915313891016712) (lf 3211535) (lf 3211535))) (node (node (lf 1335331) (lf 981870486714007580) (lf 936845485422542896) (lf 1335331)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 16443490398) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 7231790286609372577804) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 891813891221798932) (lf 11074084997)) (node (lf 26941055082509) (lf 7114014760) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 981894676641169480) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 138001998348358) (lf 958547) (lf 958547))) (node (node (lf 1433745) (lf 105557411659787) (lf 107763280150566) (lf 1433745)) (node (lf 12282388643) (lf 981879282807029804) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1103478674856214536) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 7231754255613330292744) (lf 2105581) (lf 2105581))) (node (node (lf 153937533648916) (lf 126452897726564) (lf 1071957877390688292) (lf 153937533648916)) (node (lf 21475369008) (lf 112157300195380) (lf 21475369008) (lf 21475369008)) (node (lf 15101304989) (lf 1103472078725873686) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 7305676339897124077576) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 9150485866255372320796) (lf 999910180299456586) (lf 15235113123)) (node (lf 44535120453701) (lf 981890277923356730) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 1130514568150859812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424585) (lf 12349177868) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 85771235524636) (lf 91269531746326) (lf 1630343)) (node (lf 8707709976289488486564) (lf 1035937872303685672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 112157300392012) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 1130534361105285182) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 954863185621057590) (lf 13960151120) (lf 3288473609)) (node (lf 105015777091735) (lf 954857685714108460) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 1130531058946473992) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 210014640521278) (lf 8191020976244990836744) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8043492070650799079562) (lf 981870486713860124) (lf 101166210547750) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 126450683117620) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 1130496975293464602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522857) (lf 101164197281800) (lf 3522857) (lf 3522857))) (node (node (lf 11544076420) (lf 9150593952646429409308) (lf 909834882774548548) (lf 11544076420)) (node (lf 57730333810761) (lf 116554944118842) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032805) (lf 1103490771497566246) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 882806691430170636) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 114359142055956) (lf 1106053)) (node (lf 1035927981531652230) (lf 105557411659816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044945627757707400) (lf 900825485301841984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1630363545429098538) (lf 138000118513706) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 105557411561483) (lf 891795195497594902) (lf 1400971)) (node (lf 11745452199) (lf 123152013983784) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 126450951569508) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 1103496271471706186) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 7114014731) (lf 127558247841886) (lf 14161207443)) (node (lf 32439015923739) (lf 109955995090996) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 1103496267310956556) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 111059801817096) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1035913683047710748) (lf 1044936280029069354) (lf 2080595991)) (node (lf 55531042086981) (lf 8486367065097252634678) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 2056376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 7674755336560062316552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7010510426915794632724) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1008906378532012072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1035933474257403968) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 1130517867491098672) (lf 16040706222) (lf 16040706222))) (node (node (lf 7527046280383705464964) (lf 136347495235591) (lf 96768029491236) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 981879282806980652) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 1103463281693196296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284712) (lf 134706147213400) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116558702747780) (lf 1117009265149542484) (lf 7305703376888051138596) (lf 116558702747780)) (node (lf 96111964126363120197550110) (lf 1116998268757737524) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 1130511268542185492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 828753600028393480) (lf 3326223) (lf 3326223))) (node (node (lf 3422871587) (lf 1116978477548388380) (lf 999903583229689918) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 981884781439172662) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 108203214755541699262988326) (lf 1103473179177041956) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 6272568601973985820684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 1071957876316946452) (lf 13221601413)) (node (lf 1351106279510409228) (lf 954868679756480552) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 974899) (lf 16443179096) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 116557292929076) (lf 122056931524646) (lf 1695883)) (node (lf 1387172460461703188) (lf 7527136367765052981292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569923) (lf 1130507969201946632) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 630578720528236552) (lf 2007261) (lf 2007261))) (node (node (lf 50029859676187) (lf 1117019160485757030) (lf 8560226089090658467876) (lf 50029859676187)) (node (lf 141300197744825) (lf 116554944118836) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 138001058545686) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 7231916385199915925512) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 9150503880653881835548) (lf 122058139484248) (lf 29140078370853)) (node (lf 48933703852103) (lf 105560230330426) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076843046387410583718) (lf 1130525563267301412) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260747) (lf 111060070252556) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926016521) (lf 864776894657298443) (lf 108861718052886) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 981896874993221672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 981901273710936148) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130517868833275972) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 15973417070) (lf 11879456909)) (node (lf 135801968320663) (lf 1008900881242652716) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005383) (lf 1130488178260787212) (lf 14967005383) (lf 14967005383)) (node (lf 17248821441) (lf 6124994647185017716744) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 85769020833820) (lf 882796792335859750) (lf 1286173)) (node (lf 6644392003) (lf 1117019159478976564) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212113) (lf 1130511268944838682) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309867) (lf 7305766411889671651336) (lf 3309867) (lf 3309867))) (node (node (lf 30239724216359) (lf 1116978477548781596) (lf 1044942872669519940) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 1008926169741606970) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738601) (lf 1103496269055787046) (lf 66527500738601) (lf 66527500738601)) (node (lf 3318163) (lf 7674728317161321299980) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 130851816718356) (lf 1597573)) (node (lf 57727112241189) (lf 119852807651368) (lf 57727112241189) (lf 57727112241189)) (node (lf 50032947060803) (lf 8265096213702441074752) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906472108) (lf 1130534359763107882) (lf 15906472108) (lf 15906472108))) (node (node (lf 42334217805837) (lf 116553870016519) (lf 91269800181786) (lf 42334217805837)) (node (lf 16040452263) (lf 126450683117608) (lf 16040452263) (lf 16040452263)) (node (lf 6510223437) (lf 137998105485324) (lf 6510223437) (lf 6510223437)) (node (lf 2040055) (lf 1130525565817438282) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465171) (lf 105562445217856) (lf 7305658340891777351716) (lf 29139004465171)) (node (lf 1414162721943142426) (lf 6711361588) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901705) (lf 1103512759985618956) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 127552476479496) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 891813893100847152) (lf 6375596055)) (node (lf 117111747289283) (lf 900819987743703094) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604255219358924836) (lf 16845946950) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3440955) (lf 8781587002582412951560) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 747678907909849108) (lf 4630585349)) (node (lf 783720904639398026) (lf 1116992771199516712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1116998268758081600) (lf 1679437) (lf 1679437)) (node (lf 7449944113) (lf 1103509463866605616) (lf 7449944113) (lf 7449944113))) (node (node (lf 385041) (lf 94561892663307) (lf 111061680865316) (lf 385041)) (node (lf 864788446912544912) (lf 94565113954348) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 16442785800) (lf 1728595) (lf 1728595)) (node (lf 1153058410180968632) (lf 1130534363923857512) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10671546515) (lf 1117012563415990362) (lf 8560081973902582349860) (lf 10671546515)) (node (lf 105565935550638) (lf 1008916274136809524) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224362949183415074970) (lf 134700107235348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 7453232278088559411208) (lf 3408153) (lf 3408153))) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 936856486981271620) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1008906379203444790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777095) (lf 1130500274499485732) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 7674521151578461880332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3441023) (lf 7674728321559367811092) (lf 1105927)) (node (lf 103915460059301) (lf 1035933474257109032) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 1117002666804592712) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 1130511271360757822) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433759) (lf 9328951348) (lf 107763951239216) (lf 1433759)) (node (lf 34638307581975) (lf 864785693569187884) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1103492968507588616) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 6272559592575707807752) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 774704900767809564) (lf 828759099599880230) (lf 50031738740763)) (node (lf 869299194305118384) (lf 1008926169741606964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321435) (lf 1103496267982045206) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 8191147077034557440008) (lf 3162407) (lf 3162407))) (node (node (lf 55528894275589) (lf 8486457122796149047324) (lf 1071984267011932264) (lf 55528894275589)) (node (lf 48933166964745) (lf 1008916274136809530) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274597) (lf 1103475378334548006) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 828752500785184780) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900799099506311300) (lf 85770967482396) (lf 6272631657866327261206) (lf 900799099506311300)) (node (lf 4228259887) (lf 112157300195368) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 9150593983432754987092) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1103512763743715396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1035927979182309430) (lf 114362363281476) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1116987273641754668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 1103473177566429196) (lf 14966907031) (lf 14966907031)) (node (lf 3195139) (lf 8191029983444245594120) (lf 3195139) (lf 3195139))) (node (node (lf 156132597465100) (lf 7822194192156302082076) (lf 8560199068592405823526) (lf 156132597465100)) (node (lf 15235326147) (lf 918834384642457654) (lf 15235326147) (lf 15235326147)) (node (lf 140752589668572) (lf 1130525562596212762) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178801) (lf 7305793433487435923464) (lf 3178801) (lf 3178801))) (node (node (lf 88858040197222780681601030) (lf 864785690750451752) (lf 8191291226307494019142) (lf 88858040197222780681601030)) (node (lf 128106595147973) (lf 1117012562409111610) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 1103509463195516966) (lf 7047028777) (lf 7047028777)) (node (lf 3473761) (lf 675621313871790100) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 828752501322055700) (lf 1597575)) (node (lf 26940786647049) (lf 7113965608) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 9150539929242110165056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 1130507971886301232) (lf 7449960527) (lf 7449960527))) (node (node (lf 86321394720901) (lf 123154362794024) (lf 107762474844186) (lf 86321394720901)) (node (lf 3288719401) (lf 1117019159478976552) (lf 3288719401) (lf 3288719401)) (node (lf 114912858317001) (lf 138000118751274) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023607) (lf 1130534361910591562) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 981896878281670732) (lf 6494019616045590200356) (lf 46732801187861)) (node (lf 1564735) (lf 900825483422728244) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 828752500516749320) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 9150404801462079504412) (lf 1071957878195994672) (lf 14966579355)) (node (lf 954875284611965122) (lf 8486421108292781178934) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273252903) (lf 16846028880) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 81373255860236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7231916391796985692180) (lf 4630683653)) (node (lf 1417261) (lf 119852807700520) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8265096218100487585864) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317522337840) (lf 104465953628222) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 81605370723245044590002182) (lf 100064618266676) (lf 127554355527716) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 819749696892747820) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 1103473177297993736) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 6124949611188743929864) (lf 2056429) (lf 2056429))) (node (node (lf 1543675913) (lf 1035951068926492768) (lf 909828290805055524) (lf 1543675913)) (node (lf 105015575691422) (lf 954875276826345524) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853197) (lf 1130534358286712852) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 8560036922513145774088) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 9150449837458353291292) (lf 108863999901766) (lf 11476983971)) (node (lf 15503777987) (lf 1116992771199893558) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526599) (lf 1103489671851704356) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 90169349013516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 85764591550471) (lf 936830092259754004) (lf 581639)) (node (lf 130304007577741) (lf 954873077803057192) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 981896875664425036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130517868430622782) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 136347495333899) (lf 12752191550) (lf 1187857)) (node (lf 11437512780695877238806) (lf 918828888695078956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486509076) (lf 134699301928968) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986733119) (lf 7231790284410349322248) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897410068490) (lf 864776894657396764) (lf 8560081975002093977638) (lf 85232590957989897410068490)) (node (lf 1153027620231119024) (lf 123152013983796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070879) (lf 1130534358420930582) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 882806691161735176) (lf 3309863) (lf 3309863))) (node (node (lf 11544076450) (lf 981870487788011548) (lf 891820484265033796) (lf 11544076450)) (node (lf 44535120437257) (lf 1035940071326974010) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 138001058676774) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 765688908372852748) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 94567060045864) (lf 747680007421476886) (lf 109960827576452)) (node (lf 7449468971) (lf 116554944118824) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 1008926170010091610) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1130517868967493702) (lf 958549) (lf 958549))) (node (node (lf 3422773267) (lf 105557411708939) (lf 127556637229126) (lf 3422773267)) (node (lf 12886417590) (lf 954863182198259764) (lf 12886417590) (lf 12886417590)) (node (lf 135254024700054) (lf 1130500272888872972) (lf 135254024700054) (lf 135254024700054)) (node (lf 3318163) (lf 7305604282303086018568) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 85765799706652) (lf 1071947978161979430) (lf 121506572181645)) (node (lf 14161633475) (lf 100062269489206) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 16443031590) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 8560172030501967134728) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 981879282806915112) (lf 8781695125257353756746) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1117015860944044090) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 1103478677137915946) (lf 15638249672) (lf 15638249672)) (node (lf 3391845) (lf 91269397528596) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p36023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ce6715927b1c4d05b6046816ca66f49ec74252cb81f203f49808d668e0736b438192cb1b1d49260239248a66b18e47265333808a01d2965d31525ce0a5403286b905ca0cfc10480cb01b206940ce802b036e10d46c48d831b364b2c120824319e94cc64178730a65f20bc3944703a63a1c0a996c0bf0e521be439881348efb1bfc3be532b831e064c6ad5329800a0ec2993c6091aa9353604280871acd1f3e0db92ae8e070a5436186bd0e060cec19f82e506c11c0e6be8d891b5a0a5404593250e061f3c0ce81a501b21b0c35f826700ca09046a6808b0d7218e472692cb25ea39226a7c29500ca353617282088f9f0a54032820905ca380a381c6c30d7e0a54045932504ce36b435c801500561c0c6a780c501b206340d280af015610d421b816f1b06009c98080150d861afc14a932504ce01940438d4d1afa4c9c6b48e351c5603f423b851f0c12108c3e7815a8e8320643a05327843e0904965807519b14b2e35c860915da358470ec51f1b51353e14a8065067e0b9496580751b76387410f8ccc9a9b1b0c35f8295264a099c6a6833f05ca0bb46a74d4d804e4c0401586b901b206940d084351a9a35246a08d551ab60904304851f15d91c0e36186bf052a022c99282671b5a1c0c1728205264e4cac9948e02a5971b0c35e80c525954cae3108a9ca65308b43118a44a64f281c3118a048e0700ac14a808b264a07a435c831f067e03640d284350d861afc1338d831b36182451a86b90c12281c5238a8b058a1a4416d878d0e061e54189851f1b9e090471a5325837e08f2991c3f507454c861a682e5066d49c693882aaa63f09d402e80bf25c21ca41a086f9066e1d6c16a81f6a5fb4bf43ab531d809a4c6e0db81e2a6330aac93881f6a62f20fc3ab53158d861afc135826f011e0a44989c1b9047948fe21b86b924f611342238e8d1cf23aa402f846706ca0f1c9878eb3090615842b1923ea62320fc3dd530f88ce017c0c980bf0e524c3637c87bf075d4c2e42087268f9f1d0440c87cea59b1b0c35e92cca6131ae4983c08d02d14c1636186bd066e0cfc1458360a5b319bc331806300ca0bdc96c530381da01d2980c19d258d4bfe081813ca5fb20fc38752fb85ca0cfa97cc3fd09f14bde21b841ea5cf023c97352f5888e10c292bc09124ad4bce0218074a5e31ba430692ef90aa4bb64238812a5d70b9c09e52e98ebe02fc37f872c82db1ae40b652e7852208e20efc1df002a079a972c08d02d902ee05e80bb25c706b40fb416d821605b2970c2ab017e1ddc41f8724a5bf012c05552dd8d7211cc23792db9d1a49ec74f52d981a2034c19f52d7818a031c19f52d5852a4b4e0db820880f7018403d52d180ca0a540db820aa59f2164410c63f0e0f1c1c41052cd818e03cc965c3610675100e0248402a593210c37252c78d724b16046816ca5870eac27f52178d12485a960c66d0cc60f0c24384fc867319b433184fe866f0ce406b83368f231a141cc854909c91c2e3858790a53f4a7c3c952bf8d0a1aca0e0c1c1038619da95ec6830bf21aba353c4db0fbe1a9c384c70910754aee0aa817290a320c4386c70d10a24ae634486e6a56f20cc3c0c8470f014a8e35d856b25462112421c8510e1a1f7642186ba8e0b1f74382884990921aea95ac6990d061bb417e86b2a567193437352b1a4b200b2957c04d03c14ab6386885125571a4437352a98e1a1e941a2478b90a61e2a953c567254b1f6c951c8470fe51e0e3c183450e0a1ea2950c851253f214c3bf529d859e496e35d925b0f05489e33d9226a53719ec35348299052195a94cc749252f20dc3ee529580a207823f2c8530fc94a4e382878f05b94a469458676a51f1d24946c8370f054a2e01380290b194a2618d86d8897f12e425f9287872200343d9883f0de54a16371863d10a2214c40d52838ace12d641a88370fe912ae25580c909694a060098029074149fe03080f300e949f60838124a4770de491d527b812212041bc8434a4f3040c0924c6b8b6619da632cc650bae179c6354c6598d2177c6325277a4ee3e4c1e88f868d6f1bac35b5277a4d23e541ea8f84a4eb049401381e2a4e71bac30252718eae20fc3bb526f818a03242b0526d8d2e1ad2935c3190db149a61f383cf1f15499e033869b07854996033848124c70f0c2ddc5b30b7619da930c0cf01aa00b292fc67d0b2e497635d880124b720dc4245259837606f433b44fb8d3613ec03384810785495e2418434a4ab1a5c357525389160372928c6650ce213f2927c6950d6949360308074a4971514230524980c2101c03c52478c2a1b62922c47d0965490e03080f300f14906030840500f148fe1d7849d0f7620fc3e9523d851a18c291dc091090210b291cc66309f91406280866709f548de35e86c10af948d62b8856f0db148ce66c851f19c548ae0488373245548c623d806707ea0dc41e1522f88fa1582916c06108f60ff41e1440380c203d42018076a457110423c842ca4531aec1a18845108e1e9a913c68d0a2a1a9a912c6150cda197c911c54d063a1b62910c523243f1aec3f2921d90a6210a90dc67b0d4a164c41987ff908e1ffa90cc66d0cbe18542a286d88947128c25480dca42f1a9437292159062484e4298850a423044c0b3520f898a131c016520d854a190a905c1bf051e0842351c67b0d45482624a849918c5) (ReplayFast.packedGroup 6 0x5b416e8d1d023a2c6a353c67b0972143c35347098e121f7a3c9c28925a50b766b081310cda0b746908b1b0d82196c3368115023a139c5f540b5816a364216ec105258e067c91c40b5a60a0b745c18b1b066e25bc488890d016a4ef436186c11a3e061408c89ac816b1b0c35f92eb1ad61e4c6b48ac11ac6073c10980b51aca099c14a932495834bac3c98d6925ae4b540288d65043201d465a4793869a0cda16ec2dd0f26072c5768b088f271e4c9dd82dd1b1e2ef40ce833f05222e441a6896f0d861afc1338b0915821a0416081cf26fd2ef65c8834d12de2ef414c938d270d2ef6331866d26ea0cfc0d284fc8f270b745848ca105ba25bc16083130f26214c3bf82cd03a62ef29e0c6890d494c16982819d1ad54ea6013801303c54e366b48219196a4ea49c647e7908e1f9a3c6c6630cda13f216ec2dd27821e3216ec2c50d220b7409893c325564f0442a53c38cc619b42a784fca783211c3ca8e54a77f0fec25753bd82da0d340ce930125ae0cfc009829900ea35140998dbb271a33229ddc96f277a0b149dd53bd92de2c2416093bb86261e4c42987a527730a9c1a152a9a5521e4a41ac83710694ede39680be92df1af450f86b915161b046b0816d1a8a25bc6908105258e067c6d48551276d25be36186c10cb619b408a811d023204fc541896f197213ac0c5804911564c0c09f8cb8a76f15dc54947db908e1f6a9dac68105820b3a9d8c0f326654ebe1a093b1275d4ece5e793b186520c8c5c853af864a2e0a9c8d34326831664314533585820b32966ce5b08e2399a924c19d067d05b60cd816c9cab0b1419483129b7704fc6904d738532155623f862e82d305a46d685552721359e6b386091ae5155614e81690e0636b405a8ddf0426086410d8dbb199a39542aa9233818a4b322aad249266905a605a8299275e15546ef8213043236ec666804702d121f69198cb48aab4b9c9a086630cde0a6419f80b5275e0bdc0b68d4d271e0cec1a086b913ea27fc43e862f08c6121423f848b0aaa4b840758ea31d22147c6ba455582ae15546bb53af85324d0419f82ed0c56198c33685c50a064eb6245862ea6830a6405a829d0cc619b406c81a1034a18cc9c59340a75711fc06e538f84e609d46ec52cb891615820cbc05b1c224b2c0cb8134816b0a7405a938f270d4e9e239846f27014e3e14c93750cc619b46c0806505ca0cfc10781a527171714281537583420b9c19f535981da4d6298fc2990c5d4bae0829300a5bf031406592dea4e334846b0817119e12bb634093a6816b02d45768299053a4e2c0b4c06100ea032431740b5816a2bb4973937502d2004c9808d4d1b0649c410c8cb883cf018c0d092ea82d34b9c0b493011a9a2bb49ba80b51b0649c40f3938ea4e30a640d680bb263d05a6576829902d2220606c862e82d3009c576829926ea02d413a805d06760d040ee938f11024b8405dc4630c5d02d6576829904ea4b9c36186c10d72063405a8d83067e0cec16a82e706824dcc04692c702d2009c00d8013020a062c0ee9303271e49c405d4aeda74a2bb49d4818d258e0414009808d0d7205a403086c30d824c0c0c553a980c206349d4801325d64dca9d4c06126e60b9c96b8074a74f0b049bf4aeda74a063435c93a715da281c5658219271e055c65a92c7004e004c0f053a78c3a36b29b9d3731a894e9614e938c8c4f0174395875d017e189c0ff539f84624dc605f930b0ed136ce6d9937119f54e7635c8e0b24f6382237cc05d04f202fc39486f90eb64e729c6d3871b5a1c0c35c866b0cc64e349ba8cb904324e7c6cd927b0ba6365c2d393a38c3a2a729cfc05d04f2022423880bf0e521be43ad939f1b064e860478291047208f411f81a7263d4e7e02e8279273b18849a1539b8d7210c49bb84370062026a9ccc1ad0b4e07fa9cbd32f25c54e56417875aa72703f499653918c3a281a9c7c213043232f26d9c247048636ca9c6c061271601d407a86391b3d4e2e36186c10026010c023804526024c5467881871afa34846b08171048e084c4ab538983420b9c96b833f019a036c14893891b051c4e4178712a71305b46b0816d00c61b0c36086b9027a004c014810300ea10d40c286b91972366c10c8609148e2a2c0aa896ea70f1c0c6c053858c1237b29c1c6b908e211d49c0cded24f637a2996c05b26594dfe166929f06254df64298792a6f716742d38e88a6f3036419f53778d72024493d84311a12111c73f537581ce32e29b9c18f1ac14dc61208cf4a6df18845e0536d9bda169c73d471b90821c6a90ec6570d764874413536b90861b9a9b4c67b10864ae29b3ce7f09ee3a8a9b2c0f126c7013405553618eb221043b4532fa65e1d6a9afc05d26854d7605f809b26b71c9441f8718a6b3022c02180aaa6af187460253298d861b04021804503114bd623c92f48e0311c423a8e7a8dff1f0c05f87010e5d1bd63ab875f0dea1bfc38787c126514d5637c8729017d4d4e31c8e0ca6a302fc39287290dea1be438787bf26534ca4039534f817e0ec4394934d905e1efa9a5c75f0fde1f029a4c05d00be37a29a3c2790c7237c473f934308ea1d7c37f87c107694d160d3823ca68706b40fc533f8b4e4cfa97ac08b0d724bd29a0c6c30d7a19bc33182f706c20cda99fc369076d4cf602e81f725c6069c700829104794cee35c847108ea)) (q (ReplayFast.packedGroup 6 0x500ca0ec0c501ae0ad29e7d3cd08ee4ecc6a69415031a01649f993e7017e1cac40c87a10e5220bc3df9403018a035c06883b10b3235e610782b105aa0d041974d6780b202fc39588190f421ca441787bf0e4e21043b483cd06ca0ec42cc820b041e069c16a822f279e0cba05ac47727664f3405a8d671af110963048424a7cf09f49f3541ba82a4fcc9e68477276635340c680d901ae034406580590d7210c421a84412836385c7038285282e02faa0dd415279a11dc9d98d4d031a035c068805904fa02fca0b8d92a833153c1d586630cda140aa0bc729105e1efc1b1802b00b20f349f183b0a82b4fcc23a8daca82710d47055411a6423942a07c27d061a0024005815f083a08d2a01cd8901b2035c3179402a81b08941ec935180b24d42a04c6ff0769500e23b87031b22500c23b93b30e064f949e68d4d031a016436186bd1b5a1e7c05f87291ac2360c1ae882f061a2f3c3df86092811500ea018daca8170ebc1e68e78a80701649e684770e064ecc9f28d911a9a0634a018d830c121e7c05f8729105e1efca04c79f01b2032c02c86b90c46366c93d84351b2e0d8c1b983b1280f0f346c954039a9a3584a018d82a7274e4c6a55403831a0c34a01876910821c9c3cf80bea80b49ec74b540384660a8452347018e023a342368e9ea7ff1c9405f53fda5ea396a9f2d3ed04ee381223bc0d901ae18bc23b4e399c7216dc7134bbd8d7211bc2398e5b24f6396223bcbbd034211dc9e9d3d305060a146f053d39bfa0a0473344779b5a4f4c5de81a108ee4f3435c93fd1bea398c6bb93ff1c220c349f2847108ea4cde99b8e96a7cb4ffc70881ad279a35dc042818d01b2032c02c86b9017e1c9c3948841105e1da43df82350c123a5c93d84351d0a0d8c1b985a727ca39ca9ffd3cd1aee02140c680d901ae034406580590d7208f401581a7037210d46e78e97042a00d4238875d017e16642d387251d0a20fc38793fea7fb2ef40d086e11b214fee02c8d811b2e364c9efc5a727c9189e18786db0c4d4ba635c92e91b214f6e3048bf4a7a72ef40d08477279a035c35c80e701c203a46b08d911b5236b46c48cf11b3e095497a8d8325d3366c18686090a3e2fd25dec4770f191d7697481f88c4f0db41b7921c88ef11dc0d18d4488ef36043ae862708ed1e7e35c847108ea4f6a313c28105ae189c9ef93cd1ac1189e9e68d61042a086416b8281031a036406b8059010a36245de93d7035a0c34197879f0f4220bc40c875b0c4e07fc9f88dac88ef11dc6c853c38c12381223bd4011b5236049e68d6127864fec9e68d61010a063406c80d71b1e0d346c480e727a6362423b93a10df2360a9e1c0c501ae08646c793c31b111d763ae93fd280306946c853ff87860f1403953fd82621e329fdcd8101b2035c19b82d527be0a0c9e953df80b203f40c693df0e6b1d7c3f7873502691d761a08d81279a1d746b053f98646288a3aec2d705021d729fbc1ad061a4f7611f822e8ebb03f40c680c501ae016409a873310321d749ef8219057236225d7c32527b92e2635c8b8906522f1a30fc61f175d4fd6186832ea7e7036406b862ea7e3166431953ef9c2e09446ea53ed84fa09cc70f53eb8b8a18ca9f4c6091d2d4e9e35c93a6a7cf0a1470b53e5879a0ec29f1c59904154f861a082b8a7bf035c06592e303ee4d146c152dd88ee4b72997d32f03f94f7635c832316f54f6e6cd93d5a4f6365a9e6d3d527994f663708e16a7af360c1288d7c977b031406b80e11afa2ef467853d5833e036406b8da90dc24f4e3178daca7a3031406b82b8a79f0d0411f82b0a79b06746c8533185164922989d3310e7d4c2e00680bf26161bda3b7c7ef0edd36de6db8e01011e4c4a9e5d3cb1af109460dc8250a7970c3470b47b7905e1eda9e4c1b904d54f1e08181e6a78b1e8c3e153c3869a0ae212ac08b04aa08e29e0c28d0c5d4d6e9ad80bea77b013412c81b903b94eee700830d1c3d4ece0478bea84a3023c128823a9a9f06dc6a753b1861a05629c6c7130e394e2e186822e8f2701943c9537f833a4d8e145833aa64b021c117531b8cf64f02982d2c7020a062a96ac2a1068d4b4e1918342a4730a1c11e40b59ac205b405a866f0cc648e40ce82fb02da06740cf80d901ae198c3368d911b521b846d6938b0c6548e66dd8d608f2b211c3ca4dbba58e04140b68da59b7635126b5c05103c535a606282b892df25bc6d24d6380a24c6a6a0c06127611f5e3eb8d218f461c8a68fc2890571347604580ef04b64d8a5fec8350f512fae0df828f04791bf63b7800d0fde1bf25dec25b05692bb6144820891f31a943b2c6bb1066211c42242dd90461d9205ac0b505ba0ca447d8aed016a0b7447c93af27660c7c36186c10d721af41ae8d611a4205b46a2813f197203cc03a8b918026010c0c5816a95db02d416e93af27660c7c35c8d61020a4b1c0cf8da906522ebc37085511b5a2bb45db496f9a8a050c65c48f9865223e2486c0c501a24cca16ec0b5275e4ecc18f86b917ea243416e896f1a822e44081813d03462ff46bb4b9192de347c5de8b9117d52ef636186c1030a2ef25fec6e10aa235e45768bfc977b046c4d64b918d82196c33684e695db1b0c36086bd06ba15e4560c28d0aa925be0b682dd016a25bc08292c701ae03640cf8d5b0dc218bc6af496f8d82196c33684e717d6) (q (ReplayFast.packedGroup 6 0x343428f86630cda122424293cd0a0534362aa8d0c9aeb023c11e801d28053436a108cef04fa50b428f81931aea021402c94171d2203f40748469017e1c943938729107e210441787d30e7a1da43df875b02b234343198599286239ec9f58ded05ae06b40ff4d0d9d2211a407480cf01aa03242448e7b07a64c9c686822e99df147c35c8d9b19de0244242801f086950b62aa942ca8071b0c35f808f047208f406e81b9280550b60318d7519de09f4a10851f0326021402c8e9101d211a405f8729105e1efc3ad942d0c661664a188e7b27d616dc6f68e9b043a4d0aa18c46900b20f4c1da542d810a147c74880e90326016423480bf0e5220bc3df872710821da439e8725107e1f4c03180cf0192122473d83d3264e08bc686815927c700241d7532780b2069c00581ad07624f8c6f64d0d82de1b0435f823f1a1a02ac058804f08b5343674884691a1a025c2a8849c99df147c6cd93fd19de4e726bacda902aa055c0428059264e35d4247942d04e20a3414c82930dfa38145de8e1f01c200c4121935b013150be00f80dc9aeb4c9c04286c10d721afca098091090a10c421a836306e61184049942d04e20a6437e8d75282950b6a109412a85709040b454138a3e366a993c51f0d720c34993801d0032007c06980d5047a504aa10c4850c5d4f3672d829926ea3922993c51f02ae0214186932727c2023c5f58293047a069c0dc93fd1cf64f3423d862ea80703c413753fd811e0a4c11e802b0d72121421a53cd80b239ec7488ded1b8e122407484690502085431985990eb94c9e1868cef99de4ba46c1530f84e218ba974c47f255f0a4c3174cef8a3e02d436086b90d7e366c0488485086210d4015836306e611840498cef1b2611dc149823c9b2702146bac0e907a64c3a677c27104ee037411e80ef1c010cbe05f8215006a02de394871300e502d606b80d9279a0cbc07080e9016e33bc6ba92f50c5e02d26becd1325ea3a8a6b8cd1925ea3aa237ece631cbe340c28f93fc88ef384467d8e0d0a3e4bd470540b7865e039c23b8d891ade0cbc0708cf101d2367c97a8d9b08ee4ecc6c193f31b5a182435c8d91016e0c341b38bf51b26105c22a8be0816f0cbc0708cf101d2367c97a8d9b08ee4ecc6c193f31b5a18240738d89016e4f346a68d9125d20c346d481a31a8a03f437e8d7d036e096c95746fd80b200d40d586fd04690cbe23b93cd01b2035c35c832f264e35c493d93eb0169399e6af8e6701fa4f76186815ea64f4fcca0181a5264e0cbc35c93dd2842365c93d92cd28530c345fa86251b5950869ee93f301ae036423b832f280606949d881a3264e4f349d98d4d031a016435c80bf0e4e210439e87690f9636b46cb927b284e03f4a10815ea84f35446aa940f084950969908e02a8074fcc23b9403065e4c9c9d98d6f284636b46c886b9061a365c5fa927b27d31b849f454239c0a4f64708541b8e5e02faa0bcd5b0a3e3552993c32f08ee036406b941b034a4ec4993941727d6507aa00cd5f08e235529d8d3b104fa09fc72c93eb1ccd4ec69d98e051c124fac9f35327a802506c0d181a5065e4f3423b93b31a9a063406c80d700b21ae405f872710821cf43b493b124f64fac9ee942302b2001c07e8235264e357aa11d41b27ba0694a10c30d1b214ec66a98e091cb203f49d85401a8024fcca0fc79f1b595006a0d81a508ee4ecca0f9401279f4f9c9e75401a836507c0aa816f065e4f3423b93b31a9a063406280cb00b21ae405f872710821cf43b487cb27ba365c93d8dad2802366ca078609084208cc21b8097047e02c4678541f865e11dc06c80d727d6365aa0dcda90d72147ca0b927b1b35505e1978d96a5b71ae496d54158d723964731927b0a3e396a9f0d39d0a3e38429e7ce0504fe399a6d2c435282e0dcc72b432f865e500c23b8d6fa642363a197cd9108ee4fcc9e693b31a9a50540c6805927ce02fc197941527e611dc9e680d901ae034406586b9016a10d4a0b83731add0cbe23b93b31b060cbc9e6847727663534a0a818d00b24fcc9f380bf0e4e21043b4873d2806031406b830d02b2001c117823f0569341621b8430865f4f3423b93b31a9a50540c6805927e64f9c05f872710821da439e9403018a035c06880cb02de369419792711b060c346b3815f000e03ec1178d2f047e013c055432f9b4a05bc9f093cd08ee4ecc6a69415031a01649f993e7017e1cac40c87a10e4e21043b4873d2806031406593dd061a0cbc0af941f0012001c682822f047e02ac9e783d31a214f7623b92dfa766360a6d2c47727664f346a693f327ce50540c68059017e1c9c420876902aa500c39588190f420cbca0f816f2836068c6d293cd08ee4ecc6a68cf11b0635f496f81ab27b9507e6c18d7d03560914117541b82aa506a682c47727664fcc9f3941528064f346a6818d018a035c0688053009633ec6b38d04a83711dc9d993f327ce0c7ca0a9403279a35340c680d9018a035c06880cb0d7236b46c18da91ace4ba46c9837308690cbe23b93b327ce063406280d701a206dc19753e188ee4ecc6c193f3283602d49e6847727663534a0a818d00b24f9c05f872710821da418693e1045e08fca0f53e1a7e6506c05a830d279a11dc9d98d4d282a063402c93e7017e1cac40c87a12806031406b80d1034e4ecc9f3832f84120b549f0832ea83f) (ReplayFast.packedGroup 6 0x3acc13f86b924f63a1423a809100b202fc392883f0e32379471a86391d464bd423c8d051a25379635c927b1bca3acc742847504fe016405f8729105e1efc73980650e4e21043b480b50512364c75193752866166410581a70c4608d29bac27f0016187411a4e739d663a1423a80591bea169c1da4e23843238d26f2c6b924f63a141e683d31ce648ac7514db38b363012686cdf51d6619ac3318e850ba61bf62d38c0484ab0a1c12a46f99bea50443814197832e36a2303c0b50516343419d45a58c0e48722d0c5a50b4248722a9c5a7076d105ea1e8099082e07860a9800c832f154c05a9413032e1be40f08db301c203a437e82951bbe1c0a6d9c1970aa6504c37c81e11b5a09fc04892dd0326021402c86b9017e1c9441f87191b661c0c70f86391cbe379437e4d05848634126d9c55325ba02140c9819728261be40f08dad04fe016405f8729105e1efc392883f0fa602d41448d9327b2397c9908e4c83c3064c0428db3051251146d9828903c136ce9ba827d1b66078637092dd04fa016405f8729105e1efc392883f0fa61c6435c927b1d1a38f40f080910d7235c47548de5848611e4682cd05287936ce37080b51b264b7402c80bf0e5220bc3df8725107e1f4c35c927b1d1a07847544cff806a01ca37cd4130aa636cc6f286f901ce038407486fd051633fa37cc5532826065c6d98de51b5a024435c80db086a0dcc1b1827124f64b740c9808500b202fc394882f0f7e4f7c14586f91c46169c9c353df8aa636b402c94151bc24f7c72b4de581221ae406d843506e60d8c138927b25ba064c04280591bca02fc9bac0e101d21b846b84de58dc21ca441787bf25ba0164a058e8c9b67504c05a8db301ce03a467f8ddf9b26367a6d9c1970aa636cc6d6827f0d72504c93d809125ba064c0428059017e1ca4417875b26ea1be49f08ddf245611e421a83631bca500e2d38d80a7c34b7404281931b5a09fc02c80bf0e5220bc3df93e10b4e50c29f0d3871bc11be66d68de90df2389a9bac55325ba02140c981971b6636b413f8059017e1ca4417875b0f7e1c9441f87d30d72504c93d80b51b264dd49ecc6b924f602d40f093cd9cb20cec1a68e46a6eb377c73f5355816a27b66f089ed067548fe16a833e9b27024435c8d929bbf09fc05a80591be2397c0d685a7067e0b540ff4db38aa6504c0cb8193010a0c343708db301c203a46b84db39bfa06b413e86b924f6024496e8059017e1c943938729107e2104417870f0fa61da43df822f1b6638f4a20824306e6346422684329b671ae493d8e8d01224b7405a81e11d52364e23c80f7285e10d20f0c05907a6024435c8551075e12741b184370865065e35c941324f602d4331866d03c2065c9d98e05052a11de19f82ed0a05065e2a981e11b5a504c04892dd0326021435c819708ee036c1388291050e10d4a0a8de11c3e0dcc2d380e70432500c72b4477832e154c6d69413016a50fc23b93d304f20a0c19d8ddd13db0d346ef44778d72024411e802b086610dc21a8479037208e411f866324f619ac2e992dd0326021402c80bf0e4a20fc38c943d247e02a416cc61d0c424d5c0aa89ec832f0784a09855325ba064c04280591c2e3764702828305b250fc9aa819685b3154c70b8dd90506078470293e12826024435c80db051610d41b183731b264f320cbc731016a0cfc16a81971a964dd470141e1a82602442a992dd0326021402c86c30d721afc16c80db04e210c421a84370056005c1b1837327b24ecc14493e11c0e38046c9803701ce11dc05f80930e4a09ac41f8719013a07846d953d9a8260b6406d827127b20a1ca21944581ce03a467fccff25ea38baa21c5530d72504c93d8091086a0dcc96e8193010a016405f8725107e1c3c370944180b237f47468e3d1cf2086401b83cd00e54f662a993d885b3504c2a9943f05b24ecc9ec543f812202d406f80e701c203a423b823d003a037423c8e2f04aa344216cc553063e4f4ca0992dd0326021402c80bf0e4a20fc38c86e105b150f6018809ca47f344467c8d0919ea0f4c2d3821526a10b660488085016a1ae470b8239047a08fc01581b90866375421b923f006a027468c41b1817e1ca4417875b0eba07f40d882d9243950ee06482b88df3086437c54398c7238aaa1bc05925c60864724834d1c5550d63708e9ea85b119402c8369285950ce02c942d87a60ec2993d2e319de1bd22a9c5531b5134361a68e5099df1664315432f80b22fac11e8df503720a041978dce8aa733bc2478d0d05260a5c146827101b6033428f8193010a1ae4993927b08624bd4220843506c64f3467f80590c5216647118de90aa6389a711c05908e64d546f24cff81ce038467f4de580b21efc3ad83b1079a379471181ad043207e29e6c51f0326021402c84771c024e746ec8e0701c200c4239821928594c9e1498297051a09c406d80591c1638ac6f680e70aa708640d686290b32154c3ae4cef9a1a0a6413880db019a147c35c8cef282a396c72f843506c6364a677cd0d052e0a3413880db019a147c0c980850d7233bc993927b086a0d8c1b99341279950b61e680b7816e02fa9e6c193010a4f346f88e2f1cfe39bc10c80e708e6500e1e69350a79b064c042805901d211a46c98de91c4e06b410c875ca64f01647488e2b1bda03a423481ad04324d043ae4d0d8c5e)))) (q (q (ReplayFast.packedGroup 6 0x367a737c065051203720d9c197090606ca71cc3ab0cd6198c9e085d31b3636b46c086090df91d5e6c1825519e10dae68882551c1906ce0d780e901c2039c05c819700b211f42a98e911c5e34441b482551c1a0c3430481b310821ef41d7806f148d06ce39e87690f9606ca0d7c36b035e1d5a562c46b27c24b6a3abc6b927a906be71c819706d6120c0d7847508ce36b49f086f381221ae4241843506e60d8c014801f016a1584218830d04560c7c36186bd0d7e4f0437992f5094a09ac1ae8d89280e2b141528bc28de709f404280b500b237c47178e6f035a086401b83cd00e61c3c41f86f30eae003497180fd05aa04f46ac4e398d72065c05a836b090615842b18091086a0dcc1b18431086e49ec0d7827d0322021402c80bf0e4a1ca441f882f0e321f4c3df8e391cd600dc7418d811d2a389c910937704860272910c3df09393a5604886b9086a0dcc00f84310d7e0a246c980dd01de492a741c36b01221ae40cb8483086a0dcc93d80b50ac210c421b8363035e09f4042819100b202fc392883f0fa61ca441787bf1c7239ac01b872710821bdc38c8563035a00340a9939b1d060fa424e4e3980b2501c1d7436b86d6366a64ec29727d50dae0cb81af06d6325c231830d08e2106c64e93e11b59383e27b896e993b118c18f866f0cc6383c9e08701193a37f427b82d705f62e0a707c31f0d8619bc33186bd1b2e13dc17d93af06ba2f3a64bc46d1b350dae0d7827d0322021402c80bf0e4e210439e87690f960dac0d98d9a86d70dac0cb85a91b5a4f8464b4d71851218ba64bc1970b5206bc13e808503220c346c081ad0df2327464b8d49994a18a267fd3671ab1329602c85990eba086410e8e38992f0a3464b4c9d9d1a13dc6af46f98322021437c4c978b520c7c05a866f0cc618bc746806709ee50c417d8d5f05ae238a2d4c48709163a321b5c1af04fa02140c88059017e1ca441787bf0e4e21043e587690e7a065c2a785a903663294210836b075d10861eb8e9486d70dac91041b58192036c15a41b3861a09f40c880850a42503c3048421046a24441198437000e06ac0da81b3047e1b740ac816f012e487464b8c9d009a02ca64cd36d26ad16a60cb85a919323a7c24593e0993306bc13e80850322016405f8729105e1efc39388410ed21cf4a078d49052e32622d4ccff035e09f4042819100b202fc394882f0eb61c9c4208769061a065c2a78d711bda38ac0d68219046a4d0c2c3860d0b52204e409884710aa1b8a6b8c1af04fa02140c88059017e1ca441787bf0e4e21043b4873d04560c7c0cb940f0362154c3a8829b26820eda6a4c1af04fa02140c88059017e1ca441787bf0e4e21043b4873d032e503c0d8875099ff065c67f8de51d3d33fe0d7827d010a064402c80bf0e5220bc3df872710821da439e8197281e06c43a8828d193350441d7475180b2154c1d783b707ae16643198eb08aa711f42458ea8836301640d841af8322065c04286b9035e024493d8483086210d421b802b06e6154c6c18beb27fa08f411d8287047e365c35c927b08ea119c73c8d71288200dc9c6809c8aa71ae42418091086a0dcc1b1802b24f60c7c02c855317d64ff411e93d3050e02fc3928729107e20bc38787bf27f651022a9c6b90906024421a8363082a01649ce85530f7e20bc39480bf04e250849f341afa82606bc2388d9a835f4b7c0d745a1a7660da42a9c059075e0f5c70741b187a60eba0d7d413050a02140c881971ce607842a98d81035e39ec27b86f91aa906be0cb8191010a3604290808f050a016405f8729105e1d6c392883f0eee0c7c33786630b42034c6cb84f705f6362410c8751047608fc15593af0c361d740fe81af05ae32640d847518e5220bc3ad8725107e1c3c02c802b034e06e40fc81f70b320b5c9608d49078a33fa2d0c08f016a1b0435c86bd047208f411f81a70372168424385611aea15f22d0c729105e1d6c392883f0ea20a1402c8ca31c4e370c10c803503b207e40fb82bf0b41154e14280850322016405f8729105e1d6c3df83ab082e37b49b68e2b043207e400583b6882f021402c80bf0e5220bc3df8369082e154c1d7543f811e1c9441f870f00b208f40dc8db1006a087c039855387ae37ca20bc36900b202fc394882f0f7e154a0f0c08f010a016405f8197016a0a1c1288255047208f411f801d034e0784a1884171cf550c636086b90d7a121c2b080dd19eb03dc2be44178e4e210437b8725107e1c6404280591b86342401a841683c3021402c80bf0e4e210437b8725107e1c6467a8035285e37b467c836903c150be02c85a7042a1d7267ac72710821bdc392883f0e32021402c8dc719ea0da401881e183c20262739c285010a064402c80bf0e5220bc3df8e0b1bb250bc70484f71ce550be02c933ea827065c9ef8daca8170da4a05941187ae3ac2a05c059075d4fbe394882f0eb6385c0478beb1bfa0c7c9e980b500b24fbc1438215035208f40fb801d004e0b5416b813d1abd4f8614b862ea7bf122c9578d82a7b34f6473d8e0908ca4ba473f53d988da119c70592e91d214dd613b82811bb939ce37c8d4a9c4701646f48e091c4e023c149823d0432069c0fc4de589164f0237cc0fd05ae4cb2303ceb30df209fc23a808500b206b430385a71c461d726becd7d010a06441868de49afb03840748d7c9bcb) (ReplayFast.packedGroup 6 0x1c9c42087690e7a064404292db27de503c9ab53899bea4dce3708dfc865f4d5419753578e4e21043e5873d0322118c06480cf01be021496d93ef083e0c3421b84390876057473c8d1902de013c056432f8d7249ec39388410f96037c19793ef061a0eec5ea432f8322118c06d80cf01be0214370832f1d2e109470853558e4e210439e8725107e1c3c0c880df010a0164002800900e6057c10a830d27ad4d4e74286e11d194d1e0c8846301b6033c0428485091239ec6f48281017e1c94393883f10821c6439e87690f9637cc20f8005281e39ae70482550472342411f809c9be70a0406480cf010a10dc21c843b1cd6342412a804f1c124fdc0574dc38322021402c8005281e01cc704821504a2370a119c08500b2119c1e9823327824f4c9a38e63032637ca9a3c23327824f4c1e98467010a01640c88df3817e1ca441787bf0f8534866ec825519f11f0e1d583af076a0d8c1b48e4d26da3a7a119c3d308ce021402c82331cc637840c987c31b5a4f4c2d394088f87036c23380df010a01642428e5b06d21f0c3e9ccef28591f0e3de87bf108220bc3e58729083e02fc21d827b1a060954702423388ce021402c819104664f4c05f8729105e1efc39388410e7a06441e9846701be021402c83af076a00240af830d28064fba119c4850322036c06783d308ce021402c81b1017e09f41408d9b1bb20da412a8239075e33e411f87c308763484a1e41b180b21ca441787bf032e0eba0d7c19101b6033c042802701f208f40af830d1b05065e1b48d9a81bf02d40cb81af0362037c07380e101d236446c48cf105160cec0458d9f069a11f43e941b1832e06c41198df3052a4eb43814233836202d403482891be60cfc176896e836308cc0cb8069036237cc9a38e0f0cc619b46f48e2709fe4e2472353479be608cc0cb80b50cde198c145833b067e0d3417b8cf589ee365a0d8c1b119ea36b26f9c1af1b2108ce0d881af046637cc9f087031b214c8600283ae9be708cc1d581b1010a016433586631be636b42e9847508562f7c3df882f0e5202fc0ab8d891b02169c10c8a449be706c467ac1af0c5e0a646c847c187a6119c02c862f04e20a641498e051bc2387c0d682190f820ebc1b183691c9a396a3e0c7c10fde1d7c9a081f884670eac35c8197016a06c42b081af010a0164331866d04663a541448d711b5a1c0471c827f261a02fc67a8df31cb54c360a593731b224b06176833e99eb0da41448065016a016436086bd0e5220bc3df83b70b32082c0118cf51cdd38e69d986630cda38146f9c33f05da13fa6efc0ef1cdd08ce0d780b5046637cc6cd8d910516377a6f9c1b1278236b423a8085016a08cc6f9805908561efc4178729017e053c0ab87bb107e1c640a586c30d82105471c8757012600c404d8419030e26b2215c47507560164215836306d239349b684210769393635c8435812210d26f9c27104fe0a0c9e9833b1bb237c41a6808f01ee1f4e96c80dc885711d402c83af076e0f5c2d38df2846706c49e08dad280601640d881970d7202d42b08563035e0eac9e08dad07a6393421584750cc619ac2e9808504664d5a215c47507561ae43928729107e20bc3e987bf093a0ebc1da843706c610ac9b64e4d87a606bc1d581b1278236b423a86630cd6174c042805906d20ebc3df882f0e523924119c157017e09c414193548363065c243848b1b5a06c474182330c72389a119c0b501b606bc0cb8487279a06c60d78197091636b4243847d0cd6198c0d88e5f046638bc3818df10ba6169c10c93a2846702d406d81af032e11f40d88e5f06760d3472641b1835e065c2458dad046606c4381923f8c72387a0d8c197091611f41198dad036209fc1e98483090e118c04280590cd6198c2e98be113da02fc0ab8e498c424d5a5f0c0591c5637b49b68219268d27b6394882f0f7e1dae1e9805917c108ce0d78197090627b41198e5b26423922119d23f13da065c2458dad036209fc1e984630192036c06a808500b20da430482330416069c11a930d0ed508ce2cc942d0f7a0ad4420823f0ed208ca91fc1970906366c2318085032e122c6d681b104fe01640ab8cfb817e1ca441787bf07a62f861b483ae93db06bc0cb81b10906036c05a8be113da396c19d834d1c9127b60cb848b0cc6121c33585d3035e36b406d80b50c1230142d389ec97c306bc0cb848b1b5a06c413f848308c6036c04280b500b2055c05f8729105e1efc3ad9355035a169ca1681ff247e396a0d8c197091606bc0d88be127661c0c7024be1832e122c0d88dad0906121c231866b0cc6174c20b815726ae169c31c8ddc882f2f7c20b943897bf09e41418ddc83c34d4c70041b1835e06c49d994251c0906c60cb848b1b5a120c243847d0cd6198c2e981b119321d5c0d9c6c10d7e024c21d845d17c2188c5ef41b1835e118c06d8085016a055c0aa81e1036206cc12a8e0506760d3470141b3832e122c6d6848308c633ec0d98cf883c3065c2458dad0906118c7058ded03670a0c0f041b180620da421d809b0e3a20bc3df81b0835f065c05a866f0cc60c7c0d780df01ce03840748d890eae0c34678808b03663a0c73793771b36365c6c084f727820bec6a28dad24970b5c910c60917053a0e23e84871cfd06ce0d780e101d233c404580e71b121d5c18680df016a06cc7378e3925ea)) (q (ReplayFast.packedGroup 6 0x1c9c42087cb2766037c35c9357273632847028dad1cb249ec3138e5a9ae3123411993b301be021405a80590d720f4c6d28d71279e02fc39388410f964ebc7028dad1cc64d142b08e951cb54ebe394882f0f7e1c9c42087cb0e7a08cc9d980df010a02d402c86b91afa158474a83af0b4200249ee4d7d81be02147598e111afa4d1474b4da5891a08cc14493b300ca037c04280590d724d5c9e780bf0e4e21043e5939b1c0a36b49a28e5b012236929cdc6e11b594d5e2468d719ae208ca48fc43b123d12361198d6f0919391e2448e46a68b0da421246078c0e38425eac48b0a0512362468bd503224d442438e5897ab123411993b3268a4f3c06f808500b21ae405f872710821f2c5ea8ca11c0a39646d6927b090e396c73186278c124ebc3138bf497ab08cc9d99345279e021402c80bf091a037c35c93570dc22f541868d798c3a2fd25eace11090e3822246d3450466037c042805907a612340c8818f26a236b46a884831cb60da49d787cd105e1efc5ea448d84664ecc9a293cf01be021402c80bf091a1c9c42087cb1af2398c6d684831cb60da49d74d7984664ecc9a293cf010a016405f872b10321e84394882f0f7e1c9c42087690e7a1234064828900ca037c9aa830d02be00240039433045e166411f8d78a6ab4ecc70884830b431ca441787bf27661684705448d87a64d14119808500b202fc394882f0f7e1234a0c8bd5a6aa3902246c08500b202fc39388410e7a123c1d5854f091a0f4c06480cf04660a2403280df0d724e241868d6717aa05740af86e11cf205bc07c80fb06e634fc21980530732049a9c4c6e127dd4d56144806505d2083c2cc83b4a68b08cc9d980df010a016435c848b090a12249a893451cb2328c7048e851cf64d4e186827d1d572fd405f860b0dbe1c9c420873d1d56057a9a8c1910326398a9a2c48504664ecc0428059268a02fc6c8827d1b054d161198289266f33bc997c729105e1efc0cb94329b1f02d46c74233816a08cc6c7c28b06760d346c74e6ba65e02fa6f9c1931b51187e13d92e2846708cc6c845a38d72023c9e189348863371c6d642338466037c35c866f0cc6168c2318df3278210c46cb927b09ee0beca008dad27060b5c30f44318d72118c05a856101be052c1d584750e023aa404884311b2648ac2528287280e4f2c5ea4df38d7237cc96e8eb308ea11c4a0293529be7118c9e045a38b4608cc6f98191010a01649e093d3017e1ca441787bf1b5a10ac0348e0f1b2d37ce06f86b90cd6198c23e84870916154c7418df31be1168e73593c1271206440428059046639ac9e093d3017e037c35c85a3075649ec99b9345061a4fa45fa534580ce02d43708ea31c2203dc3b553378322021402c80bf0e4e21043e587690e7a037c35c8ea927de4b6c07b830d035a503c20f890502ba08bc21b809702de08fc0588d188b47037c35c866b0cc6174c9a985a31b8f169c6e345a38e4e210439e819101be021435c8eb319524fbc186815f17e61b7c08080ff0b464872735c2331cd64f4c99b935308f63a8c3708ea8a66f19ac33183ab0ba64e240c8808500b202fc394882f0eb6036c06780df0d724cdc2d38bf3061a0ca43708e11268a07fa99bc191010a016405f872710821cf406f86b91d6632a475493ef08f250d41868bf502be182c36f8eab820203fc90e4e6b81b60644119808500b2121423f84891d2237c473f8369050202fc394882f0f7e33bc1db4233846636426f9c5a70ba6371e30e8c869b871ef4187c8410f9508ce119846308ce11ac23293c125b508ce119848f016a1b0435c86bd061e1f0e2be85608ed7023c14380dc8b530244218436f80b20f4c3e1430f832208cc0428059090e122c24193d3017e1ca441787bf061e37a43b58dec861f02140c88059017e1c9c42087cb0ed21c9441f87190906121c06d80cf01be0c3c1e985a91cf637cc211841f0c120014735430f810a064402c80bf0e4e21043e587690e7a1c9441f870f0916121c24180df061e39ec6f98dc3083d0c3e042819100b202fc394882f0f7e1c9c420873d01be0c3c1868363a7c6057a187c0850322016405f8729105e1efc9f78e730b4e09449a8942d042a371a119c48f01be021402c86b904660c3c36d836f1cc6378472c819300ce49ec72d93c127a636b405f87250e4e20fc420870f0e7a1f2c9d7836300164e6c1e293548db71ae42348465266d0dbe187823327824f4c9a993890d7249ec042819100b202fc39388410f96037c36d83e9279a0dbc7558eb0a79b0f140338085032201641b1800b26ab0f0c2cc80710eb91b6e35c927b0e4e21043e580df010a4d5436d8dad1d5710949a346db8d7249ec1b7c72710821f2c06f80851d564fba1b6c0ef01b90cbe02c80bf0e4a20fc387807300061d72187c23301be021402c86b9019e036c231832f1cc6328472c819324f6122472d93d31b5a02fc3928727107e210438c873d0f964ebc002800906da0dbc0af93cd1c0a0c3c36d921ca79b095411c8d03047e10ec04e53af884a107c702843b04aa340a9cdc6b924f6396c06f808500b21b0435f8363000a00241b3807302b6395c10e821502de39946de83f700aa347422e83a2a68f1b8474b4eab8dc23a5c708841f04aa10ec689432f8466016406f934708c602140c893d3017e4d5c9a99389065e0fa43708eaaa6af) (q (ReplayFast.packedGroup 6 0x122c242848926a2328c73d8e851cb235bc7044363817a0d8c0c8818f26a2396427b8d5086c702f41978363046602141b78de1255e09d40d88e0486df021402c80bd065e09dc05f872710821f2c3b4873d0e4a20fc38783630466037c35c862906de0c3423b815f0012001c24a8ca5083e4e021b7c0bd065e0d8c31485990c5e0a4c0428059017e1ca4417875b0466388c13f85b707d638521b1c233010a016406d848b09124d446f48e590502086405f8729105e1d6c6778de900b24d0c711432f8466021470f8e27032212249578c9d1c0237749ba81b1835a352205ec23301be1ae43358663075606c405e87031b5a174c31c8dc71bb902f60d880bd2766037c1198416817b08cc0d880bd010a01649e9832f017e064491f8dac865f1ca441787bf06dd06c605e931f046602f49f081b103221f020d8c3d30466021402c81b127da02fc39287270e5220fc420882f0e1e1cf43b487bf065e11dc1868de104324c84039432f810a016411993ed017e1ca441787bf0e4e210439e822b01be4eec1b141b1846606c4197937504ea3782197c1b1017a0f4c0428059017e09fc9fe829327e24cba13fc0851bb208649a0832e836308cc70f8e0127fa09fa05ec0df046602f49d981b10e06105e20b848d8c7236b223bc0df010a01640af8001000e01cc151822e882f1ae49dd8d791c7906c605e80db016a122c0d8935125824caa0d8c48b017a036c1d580b50cc619b423b84850466021402c841727da02fc1e981b0882f121405e93b307a6123205ec3d30756123c11980df0d7219ac33180bd0ba6189420b8191032636b431c8e1f1bba38d43dd85a70906321c3048be08f77036c02c8ddd1b6e359c2d382150de9105e11980bd0c4a036c04280b500b202fc20b8729105e1d6c3dd833f1b5a0b549cc93868f7708cc05e8625082e08ac0428059017e0eac331866b0ba60f4c06f87bb17be1f4c6fa8de11bfa120c18689ed19312f7e1d586630cd6174c35c8ddd277638f42d38bf28f7708cc31287bb0fa64dcc6f047d3810a086419785a71b591eee70f86e11c7918965ef8dac882f1afc361823301b6033c24780bd03c208e411e81b904de00ac0428059017e1c94394883f105e1c3c3df86250f76105ca058e9e8f770eac35c8433089a18e4a2041e183c2385a312cddd1b6e38f40d4942e817b036c1e98233016a01642458625017a064c9a88df51c6a0cec19f821906820b543dd93271c211eee06d80cf047a08e40d3823f2631189611987bb045618949c7827b1bb918963dd80b501b6189419f82d5067612140428059017e1ca4417875b0fa650dc6f647d3810a016467d47bb81b6189424280cf07a608cc0428059194e08f40dc8d711afa09d46f68db1006a087c039870f107e1eec3e94d7d81b608cc02c8ddd1c5636dc1b48035042a01cc387883f0f760eba6b8c0db019e0f4c05a833b0682329c11c823f090a016405f8729105e1efc3ad8d670c564b842cc8219285a37b26b3c0b501b60cfc16a80cf1bba36dc10a933c994f38046ec8275043233bc1974bd5861a28fa312c48501b6033c1e98233010a01645ea8625047a06e413f8de11c3e36f413a8219006a02da13fc3d30466021402c937504fd2f5624280db0466021402c93ed266e02fa312c485091b08cc04280591c02381413b827f836202fa119c0df016a1ae41198065051209fc231848d0c5e4b746d684710c4e03dc06e86251269189e35c8ea31d223a542b0448d88c61ae4233846b08ca1b6c96d8561193a3a5473d427f84660a2405a8627091a08cc14493b300ca037c05a86b904fe2f543178dad1b06367c07b8d9301ba24d43048d9a97ab367c23d8d968ea3397c6d680f71b264d5c06e45539d0610842a985a10c0f1b8465045a19cbe11ec72c455388423aa423d8e8c884311fc2448e7e84ff08cc1448085016a0eac210831f067e0b542a993c11b5a1d4407e8e3904fe4cb22a9c421046602d4144833f05da12349d980df010a01642a98dad2832181c23e84831c1a3a4413f85a08ea3108411980b505120cfc176848d2766037c04280591ab2352c6c9827f1aaa168605f9345061e1c9a2a9c3ab0cc619b45ea4421891a08cc14493b301be021405a80590d72154c31793cf017e1c9c3948841105e1f2c3df8d67194e4ebc6be85611d2a16842108369268a1d42653c08500b208cc9d98289091a154c31793cf017e019406f80b50d724e2418689050dc2037407b8ea88aa7123411993b3010a01646538ca9279e02fc2a98e5f08fa398a2a9c72710821f2c2468ca904664ecc06f808526aa35f423e84830aa64d147484ca9891611fc7514ca7891a08cc14493b301be021405a8059194e4f3c05f872710821f2c6548d679c0a397c6d68d93268a396a654c08500b202fc39388410e7a032424682330512019406f86b927120c345fa8d6702be1b8436f8e79020203fc6548ea9245650d4305921c994f021435c848508fe3a4472f8ca726a638326b7c30d1d5512361198289016a1234313c191261912362468d6f0465123624682330512019406f80b50d7235c431393e11b4a36b47318e5924f650c49abc5a31cb5369614493b300ca037c05a86b9194215846d68e951b060c345fa89050c1250c473d4ca18d723a147088eb324f60c349ed8e968c4f021402c848d04660a246b893b1017e) (ReplayFast.packedGroup 6 0x57418680df0d7228fa05ec27f036205746c8800108e611b405e823301be0c3419786f3192d0cbe11586c30d721afc74b92f504d6344c1218ac684ff05740008463017a037c35c866f0cc6397c9f0830d1be209fc73f927b1d2211bc67f936705ae0bec5bd427f8002118c9f080bd08da11cc74886f31d4506c6000846327c208cc70f815d0002037c361866f0cc61af40d88e27082e11bc71a84f706ba0bec118cbaf171106c600080bd046611b42398e2b0de638d20aec00102ba507a0cbd33b1c7905760008d8308c64aba004ce2f1c020a4c6ba40018466037c1978001001236b41b780b18d721874545400980020a6405e80b5067e0cbc00482730162155416a80851be20bb46ac80fd031e4cb2058c32f001209cc05a800105320cfc16a80bd010a016410c92e30ebe1fbc39680bf032632a43174009865e02f400082991ae602d419f82d506760d0402c8e0d011e2fac973823d1be208fc0d3821904ea4c62000c32f017a08cc06f808500b21ae4235800127664f9405f872710821cf43b487cb032e06c4210815d1cbe36b472c927b1cb6168c304842508460024005843702b608c40b7823f0486340c07880b082bb154c9f2846b010a1ae41868bf5120a057c0ae827f000e03ec07e816f045e08fc121824126ee0d8ca1386e10c12328427b8e7a884306c40cb80bd08d6021402c832f046600049d993e5017e1c9c42087cb0e4a20fc38c80df0d72108472f8dad268a396c04892f508f2341468144218362065c05e846b010a0164197823300024ecc9f280bf0e5220bc3df872710821da439e80df0d720c345fa890502be0574004800701f605bc117823f0486090413f83630c460eda1b1cd3f1a323754028836284ff1ae45fa861d1d5106c600093b31c0600049d98e0508d60cbc11993e501be1b0c35e81b1175e0d745c441b1a766021416a82e92725065e05e846b010a0164197823300024ecc9f280bf0e4e21043b4873d052e065c0d88e5f08fe18cc64e85990b723964a068e6483630a5c05e80df010a1ae4186890502be057400380fb02de08bc11f82430482155469a8d111b964f8402880c90155065e14b93b31c1a11fc3198c9d0b3216e4704940d1c29000605e846b065e037c04280590d72065c9e980bf0e4e1ca4420882f0e7a1da43e5875b0362000413f8e5f1cb237846d6927b0432396c9a184250b320d9c9188e5684ff037c05e822b0aa64f4c23580850d720c345fa815f000e08bc121937704fe4e146fe427f88d6021406f830d02be03e435c8903016a016410c92e326860b54310813d1ccd00060d880bd08d6021402c819727a602fc392883f0e1e0cbc11980df016a1ae40008e5f1cb216846f08e0524f635d410c8e5b018e09fc9188e57006e01cc1f18e6084ff02fc39388410f9619ac33185990b961d741fd8476800336040d880bd08d6021402c819727a60cbc06f8219084210ac047827f0b3218841978219010a016405f8725107e1c3c96d8e8d000248c40398e7907c63ac2215c1b1032e037c70b939d082a39cc30344219c1a3aa4310827f811e02fc392883f0eee39ac3ae82d5034e2ebc11d823f055506c605e846b010a01640cb93d3017e1ca4417875b0e4e21043b4873d0e4a20fc387832f01be0eac0d8827f08420c346f08dad0432169c9a144218cc619ac2e9823301be021435c8bf5120a057c0ae8bf3000e03ec0b78623045e34fca20823f0486014c68c836381e202aa13fc19708d6021402c93d3017e1ca441787bf065e09fc6fe8dd90856036ca1f427f832e198c33583ab0ba6037c35c84308363198c33583ab0ba61ae46f88dc71d51065e05e846b046602140cb842104fe4fb41b1862503623782312c08500b202fc39388410ed21cf405e8421065e08cc06f86b9061a24140af815d000e05bc117823f048609046a4862486c702f42358085046609fc9f68197084206c46f8427f817a11ac0cb842104fe4abc702427f86c602f4235819708420cbc13b92af273a376413f83c5010a016405f872710821f2c05e84210466037c3178629018e329423bc4af00164bda235c1911b21065e0cb846b04664fb419780df010a016435c80bf0e4e210439e876908ee3784186890502be0574003816f045e08fc12182410c4b33e49b28db088ef1ca4417875b08fe016410c939088d70cbc05e80df0d7237c423b8e5e832f0cbc06f808500b21ae41b1847f25d24c3c7028191017e09fc39383c5079a210470387cb2456065c3178d9b018e107c21b84ae86c70cbc05e8df11c1a397c140808f052608f411c8191034e08fc1b140bd8466037c35c866f0cc602f4231846708d6119436d92db158a4c7c20b87bb24f613dc72d8ded0c4a4f7a3ddc46b08ce119496d80df0d7237a472c8e7b04324ff45ea8d828c4b0bec6aa848d861a0b5c5bd447784322f5220bc6b926710dbe10c9386817b02f4246832e8003021402c80bf0e4e21043e5873d01be00bc0028001000600c420f815b06c6346421b816f047e02ca1b1c08500b202fc394882f0eb6037c10c92e103ee0b545d7432f8466362205ec0bd016a0cbc14c833f06c64f841728e4686c708cc1b1931f016a0a6419f82d5010a016424584891bd23a1410c827503264e8405f93971c110d8e7138489263d0cbe05e823301be021402c86b9065e0d8c9d993e127ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc74f400982be001c06c93c10cc619ac2e986c30d8219bc00482fb06c602ec12a8187065e00041b7841d1bd233042cd80ff1bf110761b781af01fe4dea1b7c6b917022eb40aa899c835f000465c40bb8cc619ac2e98197017603fc0d78de91bb237e418686091b650d8e331866b0ba6000436186c10d7233ac6fe8d5f1d1a03fc16b8eb70b3e2e045d693cb02aa09540c3899c82bf198c00380d9278219ac2e9866f02be37b474f936d04fe0c2e17d8d5505ae18745e0427f83464d1a0afc00701b24f04331866b0ba619bc00482fb02be09546d680bb1b0206be16b830b061a352a05dc0bb061a48820cbc001198a0c3413f415f8cc619ac2e98dad1b021afc360845d084210741b74009800e03649e080d70196068c1b1815f032e508a003c0090002001c65a419786d608f2004c0090002333c003c0f3000e023c1438197047900260428009000e023c143823d003a08e411f825504a206440d78425084610aa23bc36f0c364dba235c0f3003a0054218c3ff00f110ae00080b119b1109607b847b01b9108e003808f050e08f400e81af002a03cc06e83bb00f102c60008ceb08e2330402e80b088430b5c6ac8ced065206ca1b7c6b906de2eb220ec5a71cfe342421d862317410dbe5e08419173d06be042819100121c049a48007011e0a1c11e801d047208fc12a825106de105c1b581ae882f03dc23e80dc86df0024003808f050e08f41b1836b81e6065a1b1c00119d61b846714009800e023c143823d00020d8c0648009032e32d2004c00706c61224064808f050e08f40008009032e333a1b1c2870c5d002604280091582001c0478287047208fc11e825504a208ac9a493c127b203240cb81af800202c466c4197803a055e00a8074816300046608cdd197a32b414080390876039404ad35b0139001e3358663000e00246b08191031e4d4472d8de11c0a36b46a884f70c12174c72c81970b4e055c6024009812a35b46f28008812b37949a840079a9a001c0d78d611b063644337866305f602c418680951bda355474f805d035a03f416b8b830c461cd40ff40958cde198c17d80b1061a09fc0798095065f360416b8d44816b147ca0b82d71be9025618686b911c2238c5bd8b83083602d4304841d01fa37f40d686f9026a1ccc3988819105e1bec3b6873f001a08bc0ac802f012a08fc0b780ab1a310c2e16b8d531abe02d437e427f80023304659924b19d508d602180788177385c64f86b90cd6198c70485d301762e045d68bc10616148436e85a4835f358456080070d821ae435e8235035e019c1d584890f862b04146866f0cc60bec36086b90d7e09fc07980dd011611741978e5b282a397c48f8d02865f1ae418688e3120a2444480941708320b5c6f6427f8cde198c17d80010d7233046598ccf10fa123211acac1051a19bc33182fb00021b0435c86bf198a38147058dd91a96018407982d7035e122406e808b11f623ac22e841911c906be331866d1bca140a003c0071ac1057e18681010c121b846864101a7363aca003cd9b000e360c08084f71b220c34331866b0ba636b43048c051b02169c6cb41019b524e6c6c840ff880e17fa003cd6127822b046c180b11a9a118c2458489035e36446cd8da9061a4d2435e86c10af21ae428f800717de21043de8d971b3e0da424d83ae800f1da439e851f061a001c11a815f0dbe182c08080ff1936487203fc04900fd06c60219302816302c413e827b1bc102c60588e04835f12249a484631a9a02fc39387290e56210441788190e7a1d6c3d08d83035e06c2119c51f1ca106c6064828d0571001e00381ad02be37b428f8df4835f122c0648063000206c416a81af046632d20d7c0c900c600040d78ccf046701d4009813c835f03240318001027a004c0d7807510f906c61a08489269208cc9fa81b11ac908ce24493491bc206c614681ad19de07fa05ed37f26620d3417b40b5817a357a000c001016a36ea000c0011ac1037e9f693e51c0102f63048d4a8177385c2d38dd881630a046ec406fa6221c3a004c1950332356c0b68d76800300040738d891b1e00040738d89017a02d406f800101ce0384074800901761ae40d882891b2602c46d68e5b0c122a2c04280df000202e405e8009016236b407480b503620a2403287510b42039c07080bb1b26396c9a287cd105e1efc1b4805900de0eba0d8c0bd016a037c00080e701c203a400480bb0d7202c46818dad1bc24bd472d8609032e2a2c05e80091b5a02d406f800101ce038407480bb1a064bd472d86090d7201bc10e8c4907f639920cbcde11b5a1ae433586630ba639642d38c8682bb20943d887af068d02c635c80df016202f600080e71b120004070875681771ae433586631c5e397c754836b061a1b845fa8ea30c12188c7488bf324f6120c31385d2801302ec23f93c10002039c05a86b901be03a400480b11c3d02ee00080e901c2039c06f86b91c5e397c1b580b1861a28fc036800181be08cc00080bb017a36b438181972706086405840bd81760004231931e8177000406f86b902ba02eca14800101761ae49668dad24f611d46cb40bb800202f414b80ba817b000403480bd03622ef47318e0f1cb106c605e823301be1b0c33786630d7a06c41ae823119ea0bea0d8c27f0d72037c0ae830d036237d410c8a3e84ff00040d893a70432) (ReplayFast.packedGroup 6 0x20dc3e34731906e1e3a397c8370e711cb641b88008c17211c305472b908e1dc2394c8470e8d1c9e41787548e4b20fc9ff47198f621eba381c7b10f391c063d887888dfb1ec43ba46fb8f621d9a37cc7b10e9d1bde3d8873a8de71fec3fc46df8ff61fb236ec7fb0fbd1b6e3fd87c88d771fec3a646b79046205a35ac823101d1ace41188028b47214c2d146b190a62042357c8531011196e3d187b8801b2104006465790821ed2313c8410ea5189642786ba8c3f213435d460b908a1aea303c84b0d75172e41686568b4b20ac32b45a3904e195a006c6f70019168602e861e8af3019457645558d024cd22a9c695257914e634b92be8a6f1a0c35b45358d06493a299c05124f910b6048842c8167022c05940af811602ba104c065041110be048842e88670244219421180ca0842106c0650419082e032820a841f0194107423d811e08f211bc08f046d08ee047823a8a631a0c35744e78d0a139a290c6b90a6513b635c853489d71ae429b44e98d7214c21e1c067078504f6031813c80fb018403e40ad811602b2055c08b0155139634284ec89371a14274448d8d0a139223bc68509d501e6030807888d71a0c35844638d061ad2218c6830d6510ae046921082cf02340b34165811a05920b5c08d02d5108e35c853880ef105403b4421811e48e220ec0472485106e032920a86df0004675435f800233821abc00119b10cbe0008cd48617000466442d98002331213fc001197909460008cb2847300046584233800232b20f0c00119cd06c692c81e48307018c97f41818f0a05b6411877282af060c36b818081ff185413340bf9f9e05c480640bd8ac2132429b40b58d921b5c1ac40b186be1b2c1ab4077800e19bc331807702da02f203bc077000e0a2c19f81a1034a1e3203bc00700ee4b6405880f3016a023c0ab9238816b02c400386630cde01dc17b92d90cd602fc05a80ff09ee37942e98dad1ac21b0c360818701e61ae4999927105b2277a07fcd610d861b040c380f325b21ae499992710466277a05fc00725b206c205ac0b51bca36b43048d82816b358400380b1051601dc96c80bf0d861b040c380f30d7202d428f80ff10e902d6067862f016902fe0038df3016203cc331866f00ee0bdc0d092d90516022406e84631b0236a46c18cf100ba09ec28f86091b5a2b04244832f1b3e365c05f843b06d21cbc20f81b38f461f42058c0df00ef001c145834d1ad20cea03ac08301c6091c01c8098800f001c0d781b30162018436186c100ea4c0c06280768367041448692c682bf09b407782b8816b02d4708410180520e9a06fc001199902c6022808d0d861b0435c8b9080ef062c98440079ac236446cd800700ca06bc06f80f525be0c3405881b3000e06bc03b80df25be0c34058830d01ea0194335866300f2101c2e48e491b59037e0038239035e4ecc03b81e1061a02c4080806500ea1b0435c86bd018a03243e14077800e0a5c2aa807681631b0435c86bf008a010c994804924e2117c4d389ad0832268a03bc00704a20a5c11c81af03224ecc06f8d4d27c20324245815f1b0609fc6c4804301621c9c3948841105e1cf43b487bf281e18ac128827f00ca16642dc807706160ec473f863b1d110d8e1de84fe865f367c0728cf0861711b42328e7e8473001c11c81ae84ff017c6cb42518912327211cc6c3046a03cc14493b300ca1afc15a92f304d908d6023927e800f35840038d9084630a4c319422f80c2011c03c4197890e174a05ac6091d65001e6cd8007016a3624117819726ea06440428d811b5a1e7c678805d01c602fc37c87291a8a20bc27b87bf267e365a117c0b5020103fe9999270816b366c00380ff0526220435f86c3011e0a4c11c823d037209bc0d38027003a02d424580dd01da06ba05acd89035e03b406e847f09124d246c0808503224dd40588729105e1d6c35e86c306ba19bc331822f05f608c428f80b51b9e084c0fb422f810a06449ba80b10e5220bc3ad8cef03fe0b5409e41b387fa01e207fcd9b1b02001c9ba80ff032f02ec0d740ff80ba064404286c30d7e09ac6c1830d035a362407f8cf10486038c565822f08364dc20afc6c30d7e09ac6c1830d1b12387407fc6b9158e090c6784077878a01da05dc04300c24c0a058cd9f08ca02fc0758d8880130fe427c40079ac23644004800701ae032c000866f0cd6198c0af80b119b237b474f80bb05f6355416b80ff1c1608f4015846b0b963a6c91686351d2103fe74f830d0c3a2e0a05dc15f01623a7c13f80068163057c004800701ae032c3358663017608f401580b1065e06ba058c00701ae032c05d823d047208fc360825504a208ac337866306160bec0af8009010a063432d866b0d7a1afc058845d08d6172c35780ff08ee0ca46a282d71be206cc69040ff9d52346475b843b18c902ee003866f0cc60c2c17d815f00120314068819701760ff411a866f0cc60bec0cb86c30d82061c6c1830d1b5a18244d6890d24e102ee0cb80c501a219ac33180ff008610c42e58d83061a392433586630b961afc3608dfd1abe3adc16b8b810176116c2f083f916e90cbe23585cb24590c2e00381a302be04066d486e10201057e9f9800681ff1b0435f845d1b060c3419780bb8d722e0c5bd841916ed00266c88663000e03649e0866b0ba619bc0048ded1d3e4db418580d92782)) (q (ReplayFast.packedGroup 6 0x23c6aa8d4d02e240026a6c08b011e3f0a483c0cd0196024419f8006920b1d94477c5f50d4923ae2a381868f131e2418d880091d3074446b48e38bd6164a468c11d059e35b4460c50910e712e426d47898046008416586ed1a3221cc0108011024a033c012868309822b1c34b8b7709fe1b043c48530913b0244046853d1ad121ce0108011024a03049268d1910ce227447188c111d20b0416787870dba3fcc6ba8091097223ac4078d7311dd219e433811b02322342433c867023a21ca44ec9050042004409280cd0046082468c889d018200449268906920b00840088125019a008c10480c1249a34644828863120f3ffc7688ff305ae0864803834d200524160108011024a03049268d191a9a230c15f82cf0f0e1b7448380911fe6203c48284b91aeb136c0a18ed0920f35cc4834d4d8042004409280cd01960cfc1948d4c9ae714248084d7189b635be1678d6d8e021f82400c08b00420044046880102ad35a626184ea9acf0ae41324d658c0e1c1c31e4d5f83c609b2410c8210c0d356e3038d598d6616426aac08f011a4262420c46d1081354e008802303c5354648f860e9a9b022c0468d4ba13a401c0b88fc89a934a4c42b470b8e1620f26a2c4b308b934fe160929c9a6b13242754d218da61b540c34d198042032c09e47098e12136a689c69708613446383860693db27b44244d0d8e0a1362684c6d706c1240633d89009a0b05c47e94d03851e06fc10541c794fe29b41c58a5e838b07140e3867699ff021c13993b699f706dc10547ef86e21fba67cc47106d2169c1db4cf58a7e268a678c0e31d7533be87c856521f533b634786e499d712e4292437d899613d41be8676999b018c6664ce78b061652671c43b08723e9a670c2a52451337631f8cd98e0e20e266ac6eb199f1a5c17f8430999b019c280483788ce0f4c41b83b482b3014409540fd831e03f40ac4cc98de6187a662c08f05220372660c295041132f63d38344997301540f14cb58b121a7433b4cb381b60324105801500f11fae36f885b0fd61adc30e860d0c961b8a15dc25f01de02ba159c2bb018e0aca658d28d0f5132b6116861d232132a62a680a90315329e6528a210bd62daa652c5f50bce286a650cca106c1328e31085e30c7d328620b857c993f16042c94c9d8b5a326e35787fc993315a4379885a992f1bb436c4c878a861232097c10502c904a609780130251319630e86e498931bac39e4c058d6e18425fac4c309192fce33f860697d703c42584be18bfe14c25efc59107531cb440a439f873e005c1d44bd58c0e1c1c3214bc181e202ba5dec2bf0e020b325d7c5570aed2eb62a88568974314f426184e6973f194c2c84b918cf6182a5c4c7db0ffe164432884d8862b0c8c18a4b838d3e140a5bdc69f05e92dde260849a95db181c35b86129597150c563c4c109cd1e5e3cb928d2769184630e8610958b1aec30f4ac18fe6159a293c5510a4d2a2e3f489eda52e136a4efc689253526b6148833a93471324290424b854a092a48fc6b70c0d240e3ee82c126fa0c5a480c7650d452396160831691c31d9494d4881810a020c0ba487d8522492243ac08b030d214e36a86d708b5213e29f84ea8b4b16b435a85a4909b013c056484b8e361ef2423c0e901c2039c7f14845844a21061b483d9107f0ec441bc06f00e520be01b80e7044a0f94039482d8a8e062a415c043015920a62ae84c909d1209e0cd810b02c9208e30a845e903314bc215457b8192031c31745758af61b242ba481780924902408c19b0279203e264853b0aae13a2406c0e5007610fc04e45c3806a01ca2dfc5bf0b8619da404c58d0ced0dee1be837b0ced200e145834d0ff12006095854b030d1fee260848c8f1f097c3c747c38f8607ea3fcc0f705711fbe1fb83c28fdb009c09247df86a61b6212dc25b03bd1f4e0d1813c8fa30ff403c47cb8a921b6220bc28b034a105a14cc1a505311f2626087908f8f0d941d742998532494a3e1d34b07690c4616083108f83101403d47bf8a92139a3ddc0f524991ee601581e284c711ec256426184c6098436c434f869e1b623dad37d0fb91ec601583a28f5f0a6431847a380e64bf42d047a18e2601ca3cfc37107851e761b283b08f1f115c05742698342060a132c2690daa09923c6d25d0b291e261fb87568eef03c422a80ae8eeb0dc41d24773804e07923b8c6250e320d121bac37706ea19da3b6c2db0f161dfa3b4c8430dc51d9e022924c8ebf187c3aec6f30acd1d6e34f82fa85f31a7c17942f185e219a417c413581fa04d204ac083012912fe02e875c897b12f425f475780ce498a37ac05f0de913ee27d84fc8eab0de49324753810e4e2a3a8c68324d91d3e2ea92768e9b014493a442580ce10923a3c08328791cfe1f4926880e7016403945958cfa16520acc08502b107de02e81f6813b020c04e415b810a056a1d9c05f07650ec602f83b08133020c04c43af80be0eba1dbc05f076d0ed602f83b483f701740fd41ff80ba07fa0fcc05d03f107f602e81fc826b016c09a441f8112107a04dc08301350b4634082d0859f1a0416742d38d020b4a26fc67f09bd137633f84dc89b719fc26d42cd8d020b32352c67b0d491aa633d86a889b319fc26c45978cfa165a2c8c67d0b21164e33e85928e7b1a0c92a473b80c64cca39cc83710511cd641b880c8e67) (q (ReplayFast.packedGroup 6 0x3a0c2f6894291db23b42e88e8312860f1406a80c300c224a4285914d1c7a3df41e38f3e9c7b174474189431252142c030914d078a019c1c28e3d0e9e4184354514d8ba23a0c4a189290a1623b41e28f15079a0f4c1e280d5018612cc8f448eda29a174474189430be6019c0308f8b078a18122f6c93b0bda174474189431d1a235434f931b11da20cc8c8c7811b0145668ac83e907d647f28acd1f507da47e28a6c5d122b1253e4a780672015418641987db09bd253e4a785d1078a418471e83d322994566038889ea29b45347239026a29b019481a8215113d41861e2894f079a0f5c5658f1520b1253e030894f1d063b941e490611dbd253e2e88061129e0f2476f90610a2e250a830c3c515963c524a7c0611dc917462b185d109320f1406a80c300ce01844a784b31f093e5e18d812487970f2c7bd4f3f89663e4a4a7c5d1078a035406184b3129d399e338866509fd396e72d8f3e929f126474180d501a601940308f391f2614448ac894f0b4e18c47cb45d1a0c2175424c8e6707ae42642e8509d8b0216422e8ce6707ae174424c83c51d0603540618065003a12cc8bd8d6b229a08544584e679d06464484e85110a0a253c4968e8d11ba1a1c34f88fd1b02399c3bf509d89320f1484e519189320f14741909d22b31444282892d222f1a6c746509d81aa030c0339116a0c312641e280d50186019c830909d07da445e25991f4a13b0f1406a80c300ce12cc8fc506187ae0f6424c83c501aa030c25992028ba312641e280d5018642742e883d90966418287dc78105a5370e6e183b68ba312641e280d50186019c87d45cd8ba219942e650fb8966416a850c549158d42761e28e830c09426694186a8a1170f348db417d82fa02aa7e6d0a102e23f32837c06700c641bc09f900aa0a71a243714ff58c2a02a42304dc39b86107a7f1c32325713f764198fc98f020b327e1c1d30aa9365e6cb86a89f6f3b4475d81711df120fe7d38f608007002c001883e9f670f4c1ef905291cf3b841e38ede9133239c44c4fa787a60f7c8d9484b9096026a78ac01f001e0e926ecc69905fa3762777c69708d53ade08e84de9d671e043d38eb1854e0d1a755c06700ca018479a9117043e4562754c8f103e6251a751c213042a3d5274fcc9f1d37360c1664e8981aa034403380631d113a5e34b8e8c9d2b01948664e9180ca018c0308e911dde05147fa4e9180ca01840a181411da93a3603380631257130427f48e7925607cc4734e8989fe13242b04e858c5e1742741cccd01aa034403380630ac21a5c26484fe9cff018c73c8e7b80c23c1a73cd005027e41a2739c01b001e04aa735c0611e291d763ae86e69ccf484c732c6210dc51d763ae885a9cc70c949558e618686397e38c885c9cb7084c7ac4ca9863a32a272cc0d301860ae272bc5410db139466b693b49c93086410a91289c8f003c00e81e2958337f45604e3d81aa030c2594e39a49a005410444bf84ea12fa37ac6f503f11f36338867503911ede088810703091c4e1b283c9075d11be0d4828303f10e4e070846f0a3e0d9c21e841f0f9a06cc38987b70e4601cc1c981d1013938d609581251c5f152c24647a1893a1e843ea4e1580863852715c4650872107c1c887b70f99389e93083c2891312241e149118c122442711c373085914be29792c4826b063c09a4e1f89960e0433b4e1d802a04920ffc27b03fd385e0298411074520a60bc812e884f14fc21388289c2b03b403c4e118ae633342514e0f863a061c41681052589383630386b70c19382e7058119023a2752705c98d02362d3a467c8cf10ca047443848cf823604644674e0990661ffc2c84e078d161a8a702c4c10d3e19da701c6ef24d53806022807a9ae3160c2c848138c9a193c6b847eb8bce1fac35985930c96194c35292b705a11fae3c2883905a2193c35245238aa2148c328864d10261832291c5510fd6148a6fec5050bd20e345c44df38d3e13e25cfd28d0e5a2e7c1674bdf8c3a160c5ef860c8a4715442914de5863a1854054826a8203004c0804d77864a0d1247dc04f016522b63408d768c5b1e2431688ad0d2e18b2456c6ed086118b62fe8de50f1223ec45480cf019a22b4316861b23ad23ee6f28789019e0334048808f11f6463c8e4862d129a18248eb48fb9bca03343c480cf0c5a033401182091be623ec8eb4df58e5a207a47dc61b11f537ce0f991689bcb1e242ea8de51be637646fa8df992a2178c4594df39bca37cc6fac5f50bbe22a26f9cde51be61a5c4594df38baa178c4a88df18dda1cf26f2cde50d2a37a46f04ded877a173a6f2cde51bd3179c2fa88a49bcb1e242ea8dd91bc322cc2f5894a9bbb1a546ecc6ed08d5375607080310129373e1238fdc9b9707442cb4dc79b8e3edc21c8fb29b8f10ec21e908a9b7b12646b24dbb819a36de01182089b670b2c33b4db1999215a26d6c6ed1a2536a6252857c9b4b484c3724d9f81160084008808d025606222e5c6dd0b95366e2a6845c9b2f20cc3c093b49b270b3c6c8c701107a4a6a6afc08b0022023c0118d5e9b1f022c0478d5304c936262c98d838d661e126c0c2bf059d23ae18d808b011a23aa6bec4c106c71a6c1b14d798cf60ca490b4d77a4b615526bac8331ad31e042aa47898f120c12474c8e9039e075445248e991d2221a482c67b120935562c185929a9b) (ReplayFast.packedGroup 6 0x4a3416752358cf619fc5aa522d8c4233b2910c5e7243b182c419931a9197015c46549058d12241248fc91f0c212bb633e8aec9b4f4ed45e84da39b4615946d3521789b6485632a82ce95db160c576520b8d1223823b2c7650d5133be905856519de135c809520ba1ee135c8074e9f8bae3a7a3d0c0e90f41383e2a38e0e872700d41c9484588da2112389c5d70e251f7e2ec87de88a31a3c2284e2b86ce38aa41bc0e9106d314e2478c528adf00e42b7477980ba1de271cc2891c710f2e1ec83ca8a4718742914e058d0a38123a9c27d0ea547f633d92169d572b2c7554ff58a9a3fd28fdc5d7193d47de19292aa9023042c408478f81e21e3a3a3c0e10e8d47b635c816b00524c1c06c8435033a001a297c19f0a5d478e3758d129033067c40c40038b4e000a8f0c6d30d8e15ca8eac48b052603728e4c48f0af909360ea824ca38f247c04480870c21238e0e988e2a31f20d498d518d8bba074464f51598512083a8a6c3a521420e8a884c1b7041943d633985cea123039c001508f8cea0bda37ac3650765000e00186f4a11b122c843c1a50ac107fe0d681fea0fb47248eb8609231d341668290a698ab17a483e45e18bd217842f98c9098a70f4c43f4a678c421874629474f8e9e177c2fa8a668e9f29ac2f18c54826704cc3a7508581e60ae239fc1331f2a1cfc7cc41338266456283fd07d18a217d4532507d8bee17cc54d4a5d871e0e3452e506f9bea18fa297c1130a5d20ae076882aa0c3130c290412f833e04ba7dcc67706ea3e5e2c5802c891316dc2444f8f8216079a4bccf8f1f2e25cc0e989789f2f073c0e8898c9f1f255c4b581d512b1327608182e3027918ae34d85c88c5318a406d862a8fab188437288570e621cd416d86530b591c4e2c08c9f0c42327232bc3db087e00ec072846706ca1c4c3de934d0cae1f541c88509093938261b28467101a1c749a683ae8fbf1a2c2c08e090d49015e03180570fbe3e3c1eb90709f1f018c0308eec9eb315340c547278e3a1c9c0ed4f3f8a9211da78ac4b909b138f63719215253512fe0d484be99ff04545654cc9999215b23b7d3250ede33fa02bc057027e38f2755c06300ce140406a80d11742158271ec057028238f274ac3470ada1bcc3d64e3d80c23c4a6c8d1d5238e18248c64cf197fa1aa24a7c2a5068d21fe43f83df07ca47e243fd1dd07d6478a3efc0570fbe045483747df80ce01847864779810e06b400645d18a962b1a2b8c54909c90f2e1e883ca8adf091c04e435586aa1f7a228c6210b550e86310832519d90d4e38082d280af015c2a78ccc856f1a9495b82ce846f1bbc2bb41f787a6472a0bec3e9237904ce1eb83d307b2480a02bc3c5129e174411b857108a20f4c1e683d70266015c2be83c507a60f341eb81331c7a15c400080d30186006c007817d1b221b6404a8f97056d05f671e80d501a6030c8dc87f906a612ba099c3a123da15bc8f44057846e17442b8857d046e11441eb83cd21f2253c2e8823708a20f5c3bc806500c6007402b908720fe35ac10c907d012a05f47dc824710fd025600d800f1e29015e11b845107ae437411b845107ae3a5411b8451129e04cc04a8455047e015a04ac2370432253c0fb8094911b07541698d830b2d07de678888c82670f147554095843221fa02bc3d7086e3f4c13a821901ce0f5c02b801d0062027438e93951ad642ec0d48095026607da3bcc3c5079a0f5c71e85711e7e1de271ece3d1ce13cfe1eb83cd00020f1436c8d9121f11de61eb83d9079a0f4c1e292031f1e47a2228c94f046e11440339159078a1de213dc27b26bd1146033845121f93aae06a80c3095d364606a80c31b21114611b83e300ce114487a435386a6491c15a445181860f1406a84af0ba2253c11b84510ade15c4000801d1c7a35ac22986d91e7e33c47558f59063a21fc446c2a511193d664a7801b001e0492755c29d04323aaa79fc0010db2006c0078f9700ce018c72c8143210911462b883c500ce47ec1f183e923c247dc22885768ae33cfc1e983d7221215c48824f3f9e7e019c0a190fc9e7f019c031908f21220fa42b8908c846f253c1e2806700c208dc3a78f3f0ef23e2a79fc06700c21d3c1e28f3f0ef23e6279fc06700c21d3c1e283cf0ef23e5273dc85126351de679f8e728743007c00784e30a8a0e8211bce7b078a03540618237095d1c863138778875b10f420f4237846e1c8204ac2750352091c04a417d8186003c0be4095812a02741d6871d272a07e219ac3351edd1c8603087211e253c5618e812499e3006c0078f968e43019c0308f0d00c20f2478544bf842612fa1abc4c1190d08de8a6894f0ba2333421b845508a60f1471e82371e2a3a5c184423786720d5c39082368673019c03183388e4315bc00e8e0325290d5e033806106ae48d41a98f591ea20f547aa435780c20d5c185423786820a7411b831904dd08de830806119e2034c00e823723fa482c780806500c200e404e87210efa0aac908c2131e05482e032806104ea09cc79551fd80c23aea830c0d300c2007411f823720c23af41208ec0a29b0f147c750618486091c78d4f8f9e2a3cfe88b8e970bf538f600f800f0d0a0e92228c01f001e114427183a09b23114c2574929a8560b621abc0d500ca018400f8e4d00ef01dc1ab48ed9f1e10f476645ed9b224ed22e8c8ed0ba2)))) (q (q (ReplayFast.packedGroup 6 0x2e1aa41c32506462e125c1c13b17051cc63988856a903041c0848676a8e351c48ab821d1e951d7e33f875e90471534411547f8a8213a21c1c4cb070551f616082bf16f935d66ba931aa8f704140c354798cee043427f547780c6034419d82f0a8eb02840c3547386462832a38c21b044a3cbaa37c1f315f151b628291e8a8d70a9c410518fa31e414aa34c61d250936260ea8d88a44319f491054678a1e145c56d4445888a1b62a32c38d24b9518e27f87d309f1102620884092499454e18482f6a297449c8a5860922a551862c1860ca8bf153c8fb535b83aa4d6a936c7ff24d9517637785470af92a2e5458524a57b215c3734da98d2a1bac95e46b18dd636a2253c5d70c361ac2250c4a709420372a2dc54b09cd516615f9454a8af04549f25455a87e139aa29c2bd27853e5e34d86770b1316247cb54518a1e2b92a27c39708ed3a6e32a852490a31a244284ce79d36339aa17c67d03aa2124396928d05a60b3408a8653285e11daa26c385091906c602a81b08e730afc3488738a64f132442752ad8c3a17ac35847d98aa24ab43ec462b8ce618aa358c67d0c161f74993881d0d6218fc12094288edf09cc3b7544b9ada1372a24c2bf288f4f0ca22c115158d36966d2881aa88717ac51740a5814a3d62a20c72d23f550fe08a93c2a5e70afc979538583a64e12a1ec5d50e792b062828ac08db717c403886db1b9550e664c86e68ee701443b954378a1215a2326c64d0a4950d624b8cc8a527142408e884927864a5c9495431854e50c2a19c11d06a550c62f5863e929f1e9c4a7542f870a1652a15c2a709320572a14c5830c1d509e340936b0c9e4f0aa12c68f26d5508e0ea8e9b1aa905760ae8642a41b0a949068343a80e0d0a560c49915814ec624c93b0a83f0d14a0cccb1059d1cde3c08736a82f161c349861b257f07cc2d64f1589ba4afc6b84ceb9e2a33aaa0ac3850ff52e2608e93e4900b2e243e283f28db7201436d83f2a6cf19f49b354138cfa4c9aa08d2bf0b2d479e27e84ff090e15827f8c38923d2479c21d8ff0a81f06140c3940d809604aaa05c2bf11a150262898c42a80f1c1c3d5540581b212b2a01c50d166d50061bf8432a7ff0a941518a4ea7fb120c2d453fb854618fa9fbc4cb0ced4fd600a93f1804e04aa78ac7e9252e3c529f7c04f03112b4e152863e94032b4c1538a00a7d70a949f553ed823a4f0a9f5c2a314a54e9e30588550dd1381e241842e99b34e9c66c8e06907320e435a85aca7d304744604ded8d3637b29f3c3bd08214f9615f93c2a7c70ef43155283a5064a6a90fd21f19d54f862788676a7bf49ec27c53dd8d221b926dec61d1b794f6e284850d189d4f6634d856109de122c2e953d78d221f52604cc09182d4f561508342981314446044d458116024406080cf1a894f4e24b849916614f3e24b93b0a79b125c31e53cb8cf61d929e1c68125394eee1b9842ea76f1a246c953b38c3a414a291c4190a454ec62898cc8a42b485429253af8a961fea9d3c6210bbe18f29d0c11f02e54d160e79344a73b1a34996539b8c161e9c1a34fc98d123f229ccc3730865486e26092649f934c6c90d88330ca63f229cbc55126d54e4e3408ac495db08ac576539183aa074c500538f8d3a162c33b538b83aa074c504538980e2052291cc67b24714e1e0e98a0491c319ec470538583aa27fa9c1c3732703014c1d1520b8cf6482a91cd32d1092193c91c537f839e2a3a9bdd35719cd36266c482d2902b205439a85aca6ef01540288476977b1a045de53758d02182a977d33f25de4dc29b9c1d503a627da92ed25d1ae14dc6311868f0dc54dbe25c9350a6db0e3c5c4536783aa4c9a9b2c6590cba17229afc1cf14fd38e60798e389adf35bc26f5333a66620122d1c2bf0d26168a9adc1d313f94d5e6c182d2a6ab1a249965353899237ca9a8c67f1a194d2616982cf0caa193c26e858f0d491bde3f086f7028d4d1e34d83bd09f14cbe345932ea68b0afc166435386a618929a1c6070d6e4cfa9a0c1d505a54cfe2c386230c192ef65de8624890b121406e529f8a0e047c94f533d864a1dc299dcd8305a14cd640288070e021b7499a82d0a673141c94fc813253d4cde2648b82a66b195426e53338dba137a998c14b13454cbe2ec86a4a65b1a04470532b96d217bc50f532986f2120421744098812012420853278b064c8692e85929c1b160c706531f8d3619da98cc47909654c3e9da82cf057e2dfa986c0d906794c2618c8c96a60719ec33e8b6aa5ff04549da48e58296239297bc029002e04aa97ac2bf05a14bce08e82cea5d31a2435352e38d061bac36c52df899600b2353c11d0d4d4b7634883250dc94b6e34d84f8a5b31a6c2e952cd8d0234fa960c4dd257f1b7440252b7a76a4adc98d518fa31e215a703c5df1c0d4abe338866509f1042e0cd810b02cd4a7e94d921790661e043ed9216a527195426d4fdd9fba1aa293fce1f086949de2c085d71ab549d638284dca4e34bb4936c81d0c7939963478e64a4d747ec31f9269842616b2932c69709f11cfe2668676826704cc39f52638ce2140a92ac10b0a05494e658834699df33bc808524f82361a9a925c01703c54926157826e992f1a0c64b44b58ada12d4354524791ca4a7c2aa485190a24a6a920c0d3005948fe909922ca09f179c3b25045a08a413c370904aa473) (q (ReplayFast.packedGroup 6 0xe1c6ad51ff820a042429051f38a9611da5c7cbcd06522e3a001c47500051b8e070807285270a4c11e464d8aa2484c3f2864d0dc547c61c585909cbf397c6bb51798cfe182a8bbd17122ee47c42d391fea2e347cc8b8859b22f147ce2cf859d23e5427e84f81711f95542e0b8909aaa0f542ca838a9b0bae2a7aa87ca9b14420754504550d839e07445b5550b8bea179c2ef8a9695472a8c58281cf157d2a8e0e981d1154554261948d4aaa0f17ac2f18c908e4f00e412387270add36de6db80dcaa0b49646b555038a862b2c37785770aae040c0d1805301264b9409295018636061a7c4cf890a3e3e0aa7fc4831c4553f6a408124a9f70e8c01481248e4b0a0439254f986d211b41d854f7818a036425753bb88f24eeaa7ac5430af953be00994ee858b0b1418954f3833e0592a78c0f50af953be01483a2a90f00ac01494868e47100c2be465b8cb61c8aa76c04703c553ae07a840709663854255847908bd53a6375857ca45f068c91741bf837e0a3c10454e7818e4932087d429041e043c06b813c9a3f03cc68f54e5808a04aa3e8c0f70fa1398691682a71cc148f6146943b2479538e1b98e06a9c30a5c10754dfa51e4aea0f2c05503c90e06338852109d60e0470354dd890610b2578caeb0a122bc2a28c51528a135e631085df1af1536e30e926d1aa9536631e8df50b21535e907848ca7bf1ad442c432d83320cb493852e1899a13fa90ec67b243949c6075846925c124ee2c186b30d6e24ec2c95257a4e218325f5d25727bd111e2238beaa8e31bac298519d80d251c48ce543f8b4e16748e0509184ea42426a4c6911a924aaa05bc059016d50a60e0820ca543023c04582651105489e2368369075d24b649687a6a0c314f483050738fb61f12809c0e700e53a7e0e98e9e9cd7018c7359013027e41ca8c8d19110a93aae95093b49cff397c8e74e73825639fa496c79511e923f608f8d8091eb0b0418948f18a2a364a46ec2c505b520c61e691ea8fbf1a5c49687df11ba1a5c34f88fd057e50fc75547df925a1a6c34f866701aa034441887df11ea33342b0853d28b122fe2a4848c8fbf24b434f869b10621a7c06a80d1199a15845fa83850fbe14f433394588fbf1f7c4784831913e236445f92271062484c666854f1cc924b644f892d00c6018400d800f0a2a04aca54492d8d2e227c0318061125a39cc28494a89d0704fc78b48d580ca018c332c6730cca0bda44fc8d5113d1c2638486a292871ffc9768c9f127750a40e5822b04cd235646a893b03a63a0c4a185f51f9149ae2c0885510ae21643ff87350e0e49aaa6ac69d0ba5534e0e2823c8e271a3c38948238152208a358c5450d6115be071856e9cf314ec73c4bf58a7a2fd2981c68126054d2e33e8db099f3169c67c934b03f9494e92993b4a9a319f430554cf855e0ab406e54cd808a01e2a65c2a72451532608f93b49b2704646c952998972046c26d929925755066a0c91cea98f09bc13682ad047953162a892aaa493028492454c3809201ea43ac08d10e95306045809108bd52fe09c8e66a97b04e427f926109f952ee09c82f6a91f3d5ca4754b98cea2dea057c0ed015d49060669240905b0c6c41654b789721372a5ac54f0aed52ce0d2833aa7ef1a742e744c78986131c962518b8866001a8c4c18b030e04140ac5163a2c608547ae517d8d3e4fda8a8d1511f3208548be4c598a2a3162124c22d049139e62ab89a2846739e47834169861605a41195183858252c2893c64f0dcd4486370913a8e7f1a6c39f4cb1864632c27f2c6cb0315373e8c18dcf22413f7e8c5919904863fb245dc88300e222ea7eccfd923123f9412291349fb33f6412082471fbd3f667ec8243224d52c61918312a95f0c2c003892904fd52b606080cd0561501618482f2a60b1b649828186a5cf02f427642d9818a50120b4d2e702d2090c16c54ab80e23df2975c19d25892f5e19c818703160234980810525d6014c0038373005914462888bd70a162f92288c5070a2152a680894a7a0e204fc7895497852208f2494d2e712514c0601580270d724b1498080d92907393400347838f060b32a3fcf67233208648b352358d0248d29eace891999498624383c2a39f0c8c1a24cb1a7aa32c42aa41638a82058a268d1ad239e1b848e8416389a2058c93093f99c0e13aa930c54128fe1484217816324c105860b08520a2af00d441b4e498d3a3d5c33b4b93a9062e4a512d49727f228925e9d1571e3e392488a45118a222f4aa52c1cf0aa9528e60f832317d952860d28500a93f031c062833aa93b46648a082412315526e17184fea9330f441f58f60a91f1a7c39f4f57858e3d5aa3bc06501a651da3bbc04f0eed4576264947ea2af523c8ab4f57859200b279ecf5722ba089479e4f57843608747ab5497864a0ca451c549580ae224aa49c297041530fe2878515187d301e37186e90d1e301c1918c349c7b1a2471e54918a96130c275817917412e4e5e88329172550268b39141042a3d9a9edd3db281231daa47c21f04263cba8ced19d043245a2a46c69f099a0b2433b508d8a96483c016812109cd1d6e846856103461d6a7eec2c11fb9366e0548d9a92071a04481548b8a0e2de2604cc091822307c2828c2c981330242858507181952261538a18a2af455c7248f4aa90f0b2c1ba548580a604aa5c3cbc50652) (ReplayFast.packedGroup 6 0x11ce7e6900a88d73b042358ebd04823b0a235c243048a3c72211c323011e0a9465691a11282154449a43b78cd243d219ac08b011e3e8c7d082411f490cbe06780cb0122023434b94710a621b2497342d785ae0304008924c861f0c3c19785d712410cbe2eb893d1292148c498430f927e2534499852312450b5e16b830f019a032c2ea832f12a2242c6ec833b12320c8c06680110046082c45481e31e62085c790432f85ae0c3c19785d50b3e0cd42ee88b3019a032c0118dd90676082c44588c91e610cd606680cb0046252c4848dd90676245c191820b1e610b5e187832f066a167c16b894c875b1bb4a1e42d7819a032c19f82d6866b03340678631019a008c10880911e6e023c1d68f410b36253216bcd19019a008c10880cf011e18cc16b8335075a167c47b832912150eb679586091e810cd67a286091ee90b5e0668023042202447b88ef31e6e45c416b88f6861f03340658dbb061e1a7419f430f875a146418781310baa0cd493185c8875b024404684231b760edc2ea83ad0d720cbc06780cd01960304048808d017a1b2429f869b0ea612c431783cb0b9a2474764846a876f024404685d50a7613ac3338671066a17221d6c89d01220094008808d264e0e9a187c599065e11cc2568519113a146c0488ef306d211b40458eb9004a004404684c9076e213c3de83a7061e0eb47784519895a033c06585d50ac23b1434d892b129624bc49244ad9b760cbc06780cd0196022c01280110baa1a6c27884ad0ac23b142b1894b12722514497892509a6123456383a3278e0f1428c8ecf2a060cea28cc0910a321f8c98892271ec524be2ea85e9123a12942084925925e252c1978025002217541d38925081e0e3c48e83d51ef925162a285431dfe2552256c0cf0182024404580250022023444e8d351cf2213c36483a70a62103c4978945124a247425685051fe111ce23985d51b76032c010813d019e033434e82ed1d0911ce2cc832f012202342ea8eeb1dee3bcc28f847306d2370c77b80911de60234775851f01163ae40128011086e10ec21e8ef51de23bec1d18f2312713bee0488ef301163ae406780c1004a004421b843d1de20e8c6d484b09b7736ec6f04ec5819e032c62485609b7717547628695019e03346dd8e849d8b17546ec80110046078c76288c91212222c46181d31e012326008802303c6023c0468323122e232444881d31df53b16008802303c6023c0458ec51e8a3c841228f1b1e420334060822105723d3278dc0cd01820ae49504efb9df60c3478d4f23812202343a984ec9d833b0478d82471e853bfe497894b012200940088925074e0e3c20c8f788ea7033c0608025002214ec44e853f09620e9c206432faaae0cbc3a989549d93033406592fa8ea7023c7a380911f0618247c68335819e0334317432f811a3bfc0478f4701223e0c19780cf019a032c2ea8695066a11ac36486eb0c5e02f47c68f8909da556219ac08b019a0304008808f0046175419a8dd903c63c8c6b3808b1d92023c7a38245295a220c1108f50866b16643c480cd0046082479a801129e6023c7a38217066a4d8413d4335811e3d1c0d6808d1dfe022c76480cd019609143a98334aaaf555c2eb85e31149108e2648422aab3182449a555791520334008802304163cd410b94f383c63c8a267c029099e213ca7984e8aaab2604471895e9f9317bc7e4555388c211741c2841517bd5546136954f81de02b2496c323125a473aaa6cce52a9a3a92a9cc3d307be54e4743554d87a63a1aaa5c5e70bbe2d9aaa4c3ff09fd551e07480e71c5907ee0d4821503f54e4603783b4a6ff28645af81d115611ee602a87b907492bbe9c8937f15dd55160e98970859b194c166553b8d0617f2a8ec3fb0c09523e34186049a87523c36786d10d8a1a0c0a081452a3a143c28a8d8d1a8636ac65b8309060a0b9c1ae823501e635ec03e953b080e15f2aa1c1d1155954ee3428c7314fa074c5a6551d828a0454a8e86cf0da2550c0c5551daa765472aa1c0bb196d55060379226aa7f153c951553d875613e2a9dc6830a1e047408d8992aa7339d402a9522aa6f0a0c13a8e3aaa6b06a4a99c27503f136766d18d9caa634c443d9552f889a0e9aa96c4551099212e07292270876212aa95c68316d6047c4f555298b02356aa93c55b0aed54960248774aa471a143ba55218bce3102708c5591c21547e28a8c74aa3b1a0c3428b5502322762a8dc9d9023a264aa47d48f0a1e546c341948f023a2882a8dc5eb291e1a0c2fa811d16d554661de95178d06541aa47c6830d0a523c2f585f518f9523e341868514fe179c54252bf8d3a0bea8d2c3bd0c0935d60e98d74a2bf1a4c95f493b853a24ea296c1d11aa90dfe1bf852d086944de09784e88f6300543d840b3809602ca1c3c387158d446e1de85c89f93074c7e448dd87be4692385d48f00591796194868d0bca2374385931a9e4f153c90d48dd83e6237272dd11b1cb63c9a88dd11b0432085489b511ba236087c8af55158d861afc13394ae8e430a9c4fe41ab81ce09cc0d580350482087c155872103b1544e29d854702cd535e36986d704d502be2a594d68087010c0574aa595922a940e989f4aa23520c1b98006aa171304563848d00a649e22c2cacb0a860e1e029848c83b7542c7e3400b848e002c00287590e36189c2b781db0b0a))) (q (ReplayFast.packedGroup 6 0xb0436b94549fcb14544ef4fd58a2a4d527e6c60b0f4e473a7d8c68128653eb634092929f574b3c3744fa9823204744d94fa58aaa0b4c7d1c119023a269270ecf190b1a4a2c70e4fa18b72538274dd2b909072154189c7950fce3a6c1894435890610d27bccf7b08763de252ecdc72111071e52e81c714e53e2602992f707493e0e049894920ee091c84142438126090c6e74f7596723dc65988f51871e2cca0e3c1c714ba0e245324a5d94ba071a443c887023604645a84f47a4763d1c2054f4d8dae1b2c2bb4f4788f210b27a2c187009606127a1c10925bd3cfe2ac857508f6140279ed1371a692b1656292ba9e6f440421e8fd0815b012c056474f8e6e4ed22f0c5e10e9d3cd624a815c9e0b3cd479b8f05042a430a79bc21f24213cd68578f01043242b2798c04700f53cbe2f5862120de4632441c8832302455410a8f9c9107220c7a08223223921fe43f90bf1e2e08548684f2d871e1642795c39d1e7d3c8e36484609e4304649294343868618fa78fc119278510d61b984349e3b501c31f4f1b823627b278cc029002e049277fc11b023a262a77dcefb13a204645a54efb823604744c444858122019414b84849def143ca8f4ef59dea090c122912d087e44ca77acef5048e461421f91869deb448c21f91249de7067c9624815a67e161c40a4ef18dde0c6c1ad4eef995a0f7c7c3416586360592775c615095d3b262eb858129b1366e2ef8b6c8e870e1420a8822815703c405547418cfe487a38fc6151b35107e310882083671f7c9ea415b86360d72002c46901ca10ec28f815b0e861d040d9871f083e001404d4ec58d923f92761c03707be335a295c52b02cd3b060db8cb89bf312bc6fc84b30c2a380a75ec1bf0f2609b275cc0351d0b550403941fb83f636ee01a8dba9cbf07041054cb380924932492c0791966249272dc1b729d9389e2038dd88f8301243e0479d88ce0f1c3ce448986e21222706c0f70ff20d5430a82b49bf312bc2a284b29bbb03dc6ee45c78a3610d22e0c5c10b8e19da6f4c5572589378610c90129bbb0a349d54dd981ea01f23e3c3c70f8d370e0d094a0816f03a405b4dbba5fa01ca6dbc3ff0b7a32cc1e14d8f80c203cc06e41fda5fa07f2671c40700f9335e0748072876b11d41da437f89060dfa3cbc441277504d63cb88f481fb04d498980fc89130fdc2444cad995a3df41e991e8995b0f1c1e68f92987f4f6c28b8c3e971f143c28a8c7283b7076c8024b8d864628f25becc1906462f9a578caf1171a0ca45e54af1864a0c8c5bf4977971e0c941918b8092ab43a4783814320d125465c989510646213c192948a92a32e1c283894d97160ca45e4494b828605147f94949929209141208fb092933eb41219078928b141c5938507023e26da4a0cc1f137e047c597493fa8a22bc249ec13b12731a7c27e4935926a25dc08e8972926b046408d8aac82c315040b0493399c6415a498c93120ba10f47d54931887e10e47d4492f99a2248466b48f791ee393a492c017078504b6025812c9243013c34289209247014c096492186e654ba48cc507151d242e34183091a5123de6a18d289193350c75648bb9a8634c2459c8b30b3a167c74548b39bf6166c6f348a98cba196488d4891809e548a445c88b228a45a410a8f6a9117222c10e82171e3d222e88a82231e5d221e4eb811d131d220e10b821d1e5121fe43f90ad043a3c0243fc223042e3c0a427c323064a2df237fc11102c9054672d884f02a21bfc72d884f02a23c72433c0f52999218e507937314a9213e72d82210446085c79646ff84363c6234ec3d3078e3dfa294c0f300f91126224852929fd12b61d2802b03c9108e00a802b07490cf6260931e865f125c2b6430f823e4f0a16bcd05202102fe048808b011a02fc85140019bd2000215cc2c111a1049e72f91f68003378416b8001004a008400880230baa0ae4713873d0d7a0cbc09387c9061d049e06680cb0baa004401180210572033c39e86ed0d7a0b5c19a833b01820244318808d0d9202f43a8812710ce0bfc19e820b095a493437f8f3d1dd21b8476e42b98572175439e83358d921b2c43a42b98d2a0b5c06585d505722274260853123ce1b24a8542b9875a030406682b90022008409388670d3a108c01181e306691bfe10e822520590cd600880c100f2022c04782651da222ec1d883348d3b023c8004423877a00021d8c2450486407216bc5d518923782158c67d1c1909f630a922281030b04a0c40198baa0f6443f400185ae03340608de10d3a000415c8d8e8003108c000869d018203341588223044a0164048808b010200440478023011a077400c9129226242a48978fd5223e082c17482e508da0da41ec80e10b3241e489583b1031e09f437f47e38232400a3a9cfbf212a05c47fe44ed82323ff2211c69d067a0334065833a867b222c443868105820cf408a929c867b022c046833d02ae218a19ec08f011a04647fc9001061a401a000c69d05fe000200cc0cd0182004401182b103ba0542000c0190196033c06080cd1b6e1a742ea833d1dde175400080cf019a032c06080910116023c04686c70d921b2c375862f017a0ae4276826b233a030406682b91122222c21188828d3b17546ec87891bba18b20a8c21d044a088c889414d829a0544985451982e23f02256c0cd0182175415c8dd91bf1) (q (ReplayFast.packedGroup 6 0x4a7c6014cd78cd21984337867529a50446088816a995b0ca49554c958d1e444a34ec5d722010f461e8869c867b1a1419e44cf8852133a603c5ef1ae9058e013816297fb0c6c9244b1b8a8e2c6a1a8c3eb06a12f5e377911e8f8f119c3e34b718a92513a0b4d31502d11b8e0458dde83cb06f40f2447980621b8a223c479088d161626085848337066c972436da58e041436191ed0d820ce404680292906062c145836c96db03c4a964b69a0a6301a5b1c4c927b12d6e1e38e0896a70c64a63475b89161d6a5a3c67f24b52cee1418cf882c7004c0b14b2d8d862f5a58dc6cb175d1ce63408738908b039c4224b09858e4e3a55bc1df03c606e4a6b452b80a24ac2177c1250252014c5fa4211805200ac177813d01ae0efc10842ef85d60bbc1bd444d809e0dcc22683a286a300d41118cd682f7067c082817b0a550d2e1a583510db1199e333908e8c4f189c65683d7079e0f247bd46278c4e2adc1f183db1f092ade8ee83e91eed189e31391de907f20fc8de4a1f824604842c44991880e10147fa4819870a54a23fbc295041d1a961b893228c9719ec303860b0d6620cc352864b0c9e16449e18385022a126a3ead1cf17fa3f923b2c55125451b6e56d85388a6f04a408d901082bb2da433e815d165a182c3d38c95068d0eb614e815a82bb1b6c5a9853709823c6c59d815d16c60eb45b8867b0f922d1c24b8cdd268e2db46cd85678c4235921d6c5371e362cec37683ad0acd1b6e3fb85378a6e1d945b845378dda0eb429b85679a26154c17e8b6d143e2c240f9869316360ca43ea4537967614dc5a9815d16c612642b387f30ad9159e0ae8b631bfa2da229bc15d16c62cec24c8819132214dc2a6831b275e2b1c1c2805300f62da450f835f0db62adc64b4537968e482c5b883ad0dda05745b1849716b6153c29b85670c961a3c3f98b6d0ffe154c59d91f116d12d6e5a3920b16e21bb40ae8b63092e360c5ad85510ace1fc49098e6516da154c25592009b07482c5b8881913224574264932924c91d9633d932b0ec9206640c8ef10fe520660ae8b6302de15b424c849716762d1c3e48b530252046c8328b710d12206441a8d82a0cb1bb42a99064a13306e41494f358aa21d7278dc15d0a262d8a777c6211b49347e2f5910a849f05b41274cdd8a9e1a2429b4ac18c7243ba40cd32b0d451d6640c84fe8a6f14dc5b44709840e4eb229bc5370bd6287a29bc53716da287c3848b530eb22cec33e860b02ba2d8c24c87f30a26159a3acc15d16c61f245a3849729a21fcc2b547098cfa1c2430c87688e1305745b18ac116761c243fb8759091e0ef42a985f9240e1bb42e684110c72347c8d447f782ba14245b1470982ba2d8c284815d16c6159c84c87f716e21c1c2a986430dda0a9c59645378cfa210c732415d8a6e153c3848b711dde057459d8da916da287c66c8b6882bb3bbc66e8b091e362cb450f82a70e122dc479a8b470a8a1bac8e4815c9e371c2495a8b7099bb14dc3488b690cfa153c66e936a9de353445b44eef8e122dc4777870916e21754a384cdd86522c6a66cc68f194318849358e64889f113c70349058dde151c18d8ca11de1240666e86a48e134cac90e45378a6e287c375890516e11c1633f8f1a8a6f1c1429b8b2d223e264488e870916e215dc2a1854516a604a408d890120ca417c6d48a1f19b22cec1cf8b6901ea0e34a5549018a1a2cec4808b6899b3287c8328da9167601f40388ee492034ad45848da916da287c3108581157a18f2384c705223e264488e86890e1224045b68cd90a1e2d4c5b494151f5d240688e89012796145c59d9123877a1a6c26084f892031a245a9850f12011c262a1853b16a62d6c28784b902361c2288ed11d26562dc288fc5470aed44762ea85311ddf1a5450f85e316d914de1a08eef0baa4cac5b885370a621a6417f4eef8e0a287c153815c8e0b123c3828b530a8615ca55bc615156d1c16247867f0ae6151c2a2853b13222d1c5ad811b0e0a3bba832cb6d0c52188483250898b02457a777c4b909ba0e3c5b44d838cfe212264ac2a7143d1d664808b708c4f3bbc8fa4593837a35aa161c1d5193d07662c98d832111045e30e8621192900e623f84b28017084c0d4805d048e00e4041875900161c6c313800d00ea076416181172785446e34d84fea22b06841768182a227161c31185ac82c3157c0b04f2f85463cba880c5811cca4f7c22850f58c3a49b46b84da59b4a18f27d7c6211d913e0e043939e92933e0c4a48faea187155c40787970ae942a627f810328c5428e2f19416a1130b041685083a6ae47ea83cc1d326ae238a17ac2f505ee0a5472f506fa47e1ff264ec2a727352ba608c93e495c7160479649ed8cfe27b256dc4c1158e123402983a300520ddc1b9837109f213fc0d181e7027a32740038e04955b14248378aad0a26175456d85f915ce27f457485810d1e1884935863f1cca207c2a785510e6a1a5c5718451099254f247cc68d0cf623e2556c509155941de0e9900295a3188433f860b1aca21542b28e64957b207c39a915e955b144c56d89fd0e422b4483785f9256a2b9c5748abd0b021a4c0f98aad03a6238c15f87fd100e1e2c38082df02820b42837c563127d417634087708cb70b043c1409b80760e4432d809aa0071a0430386250d661c0416685929fe74ed46c18d709fe3) (ReplayFast.packedGroup 6 0x1dc490e89770bb22bc2288c319063a116c097869f0a22148433d86870dfe2c3457d832926d62e842a78cf88dff132436b882728b22dca2f2c2bf11e114865c983370a4217943b889bf17a21b9e1608f1e8bcb1dc45974521860638fa288c12f0d3e1a1c22d83190a2248d429086d70c161f743d3937d0dce17949b5854f1346052c4e488f52416141c5e24521a46a1484373c7710bcb2e4c4a8920a8a432cbc90585071645144622d812f0d361a7c2888b6516c22c546bc8b028a2304bc34f831d28fa14444d4830f17c91446097869f28fa116c18e869b0a220c3c4f389e5133217944b44511825e1a7c22d869b18ee31d45d385e514f904be36b84c9025e14842a7845b06320c74288870d15c61b9c37f8ba109920bbc08184ff17162c7434085130c164a8c5ed87a710aa0ef41a3863916d12e2e1918ff10a262cf41de9303284a2dba37fcba1022a2d940408bfe8dcf1b5c26485210a9e116c18e86ff06462e2c32286810dce32645b24b8ba6d6193c6d88b651e3e279a571cbd1165e209e3408849251a4bfc5d0470d8dae1324290845b06320c7491a8849251a1c344a08bd08e1b0c6418e845b0a9e48d43868ae32946209c9d34ae3863a116c2a7870d246a182c3f99436904f48d4951863924511c3691a8849251a31dc5b28bff2992279a288c8270a221a2418c831d136e2f2459382c11b260c642888b2717920b0418e89b70dae04bc386830f182d1c365e484c90a42153c5d081150e1a3aac1d58ae3077a30a434e8c2a95c7145c606470d964e0b045c582cf06521c343bf45118cf61b5c264812f0a42153c18c8511104e210c6cd48278dae132409785210a9e209a470c32326d1209e33d85151b61144636b84c9025e14842a79369243a0c8c7ea85f5148104be18c831d0992052c4138ae30a9e04bc618867b0c161fcc42a88e11a6a30249aa921d09fe2e8428883bd17d2141c2ef8bfa97d3177c5f44c099b3615a42838ba116212386618867b06320c74571854f025e182c42a8c0911c2366c905850717422c8a604c9b72416141c5d089b291c30c6422d831d104e2b8c0978c310a9e35d433d860b10aa414c34484c909fe2e844708c090a0e0ef460d4d7597920b041878ba1182d30c618e8ae3025e153c0a5845b063230c269ac3230fba4dac9be864f296130c65d08c308dff2ffc37f8b1c986348d430588490fba187c42a928d26fa1aec61889af163a4e845f64c3192820c8c5eed127296125064a093b5165d2b8e264831d20c9274e36886c31fc91ed63da8e54939327245c28b9311e9272672a8d7717a11be619082c48abf1a0408f904f135d116e18e845b0d2e132473c855720c9116e36586d7063a116c4e483190abe1be45868795962245e43d38347054e283237cc319063a116c2af86cb0dae27243ca89d30d020c7436586d71392189437c871906322f142648d7716f204a47d1900502e6052c69a8e070a41274e36586d71392157c3ca86810d2e181c18786b30ca614c42ea8fad17ba3cb45fc479593523eb44d2455f8d961b5c4e4855f13a60c8c8e787710f4e1e9432286490f2a484c3738ff52961274e5908b27164619fc30386b313a62c7c2a9873d16522cac2ea8ae293a745e43f984930a0a15b22afc55f13931a5c26487fb158e1cf429c8ef11e7a2b6c24083bd0fdd157e4e4855313a6291c4eb92cd1366157c4b249d385821a044e949c985821a044e489d3861e30c24e4c681148e27244e993cf1381116e34b86cb08b614c2618d2cd0c4a1c6408c91cf1365299608c87050caa4f0a523c2c127d91bfe3408db08abf444c7d144fba02a3a0c83a44cf8cfe1a04591445b86320c7422d86d70da21b0c36584c90d2e133c21384fb0abe1bfc69a8415211e153c2ea8a4702ba29946ba8c31167250ac50d4d7594323eac58a4c318c3a0ac2532cb1f164e2ca424c861d0b06495a37fc8270dfe35d2523c5d50d02291c5328c310b0641dc525911d14a530c66148dbd181d2996618907714b1291e2ea8681148e32745478a6509324a8a7d5c2a70c3a0c8c7d5511d8c3a126492b478386461e0a523c681223a41dc3b88323148d44762c1911d20ee2904191861d25e1447634087711b624a8c83b925d06460f6c51d44fb899213ea568c67f0d02285222dc69709921b5c36585530e7a423c22d841515a2153c83289a295a31cf42ea85530f92447488f912522562a7454c8a8315a22a4a895c61d25de0ac454b445b884e132436b84eb08b6209c27f51258d02327288fc15d224a286c153911ea24b447c1538a1d142a2864568cad12695447e30e8fab0c7e0c8c40e91791621447639e85d50aa644745078b2b19b22ca288ec7c90e7a17542a986810fba18949098701223a41dc70593b51795447652b937114b131662878c58a2270c8c730445b8dae1b543f783fb08b5381e34f86d10d86381c994949b1c3d30ee28685091875307608e90509837306c3118c1c9d2b0a9c24c8e94a2031b4436185c105f513ee27d84e8a11f133c40785570ae6129427d5065904e13f27fac54f26613f962e082f69e370c641844ef18d2e542c27f4eab9742132434f84ff02060bba27dc4c91346209c27d4e099d563f8a6fed2311ccd377e19188509b372c547f18b269b0726e408f8c189aeb1d5c27f4cf98dae0c748ff82ee99bb2c5c5f38bf91356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55427691828f370c8c333811515961e6a333cb0112fa199c585479b8f36267c28789968f37047c5d2879582aa24b237bc0bf06323352374c3e307923b82276c79b0e061b7c42e92b30a49136e2ad893c86ff0a9c4b842578416340c1448264835b0c8c04083450f4e1e94394921325722d7495d8992817f0c74097805b0a2202fc0d6837f04ae09c622d8f4d0a9e238212bc0bf0a220c74097805b035a0dfc36b86cb296a136c12b850f04e2261a12bcb5d04ae264a26dc323284d0dfe34f84c10b0a2b2c08a8125020624ac27e854f01020c8c13889930a2e39ec4c185e70bbe0ef45b342718646095c5ae8e7f2571095e191815525761d14909937d17b906b618e86d70da21b0c0d68585159609c40108124835b144418e812f0d961b5c2bb854f017e0dfc0d68257054e3c8496989d50f4e074c6b4437f8646473c3d2837da4261ba4170c61d02b9095e53d896502aa136a0d6c11d010102fe18e86f71892175405f895d12fe41dc4d540bf863a1b0c36886d70dee02fc1388511035a1e52129cb11054e19fc9cd41ad863a1b2c37b86c30da21b5c02d80bf04e216fc2bb8559035a095c129837d0afa1a0436586c30da21b5c13885bf0aee04a462485d523c6123c71382e10c323592170d01705aa13b417087e31da2403417484f7043e3ffc59d900a86fb04bc37b91e30d3e0df41bf867524f613fa1bfc12f0d861b4434f927e86fb1a7c36886c305c649fa0d6c6cb0dee478c09786d7035a0df42bb855906fd0b8636b86cb0afa389c170437f8d3e1b44361927f06fe526a1bec12f24f509c6624869f0982161456583571d1a542c27e8ef11e320fdc2ac8f570ead06b628886f718921b2c02d91e3063a0c6436b86d10d8608fc3f288270aee15641388e27035a13dc1be82c905c204a42c28124835b1a7c16a883d2a160ba4094900d1ffe402c7689001202e401c238805d050206b459d806d0c120c9c7c1483d925604a417045a18c3a3592170c94b1da109c636b86cb0aee15642ad8c4923c61a7c16a82e105ce4d8c19d949f052a09c4671837d125604a42d0437d8da21b0c27783fb06fa1d5a413c6cb0dae15f23f2c57d0d3e0b5423f862f018e09c4146829719c61684094858506ae542c49588f10fd116863f18ed120023ffc10c81ad0b424d8499240bf863a004401080cd019e21b44618125023202fc6a689110c5e405a37bc6f7122a000490e470d8bce41fa37bcf1b0d3e0c7418c86d10d8651dc37b84c10b0a2b2c78c81250fd23d5c08194bf13a60bd237bc05b063a1bdc2df812920091bde4d2850f135d03f634f80fc8a231bdc386851106321b0c3f28827057a0afc7028b72904f1444565811527861c323f4d48d02491f962888acb022a4b343864749a4c2399a37bc51106ae15fc38686c30da21b5c18c831d0dee0e1456581150e924b345e547498d02045430386250d661c042c885e71b4d1c3618c831d0d861b4436b85110dee1bfe597921d0bce2ca237bc3571596161426086970dee3122352cc1920ee293a288cf4d00b604bc18e83190d96153c2888c150a1e14346138c0b1892154c2ea8c23184a336452845118a222f1459186e71365136e08c84da8a231b2c35289a1130214347d4851113624ed42a98785137226ec35985812aa91a9636586a50a1e14345e88bc31892154c2ea8bcb179a336451c46a58972055429287e90dbe4a3442d86a50a1e2502352d4c90a1a2c7c2a98e651655199e0aa8e9a81fb13fca5c82950ccd025608f8bec80b70c7407e85851596049408290a701fa2b2c18e8095025e0c6411f805a88db130419e85b32235016e5658585024a041c081802106ae130436b86cb0aee15f42ad922b08062db437f86a5086e1284138907122063c4c7e9805b031e11b46ea46ff95961614092810309823bc4495869f060643a207ec12f063a3d342ad9307025203f480885bf214e055477d45bf8232046c588446d8da21b0c236847121fa44342df923089b705cc3a48745251a1f9490a40fd863a0c6407e86cb12fe260436b86d10d861bfc4c986971892136c09484c1190e161437bcef12a16209a26dc57d0dee136a37fc6d70d961c3237bc97f13020c8c8f182ff05ce43c226dc97f130215dca54854f01ea377c4c98ce3189103f618e83190dae1b2c7a6854f01fa0c7c19b949f0afa136c42889af0dee20f226dc6d70d963d3418e8319025e03f4a4f857d066e153c26d8ddf0dee2b2c37f883d9892478c1738ce329511bde36b86cb1e9a156c18e831901fa15f419d828b135a04a42608c8716da1d3413244db8dae1b2c7a6855b063a0c6409780fd0afa0cec14589ad12a213046438acb070a2db408a8265137a072c9bd89b881fb04bc18e8f4d0ab64c1c2ac86c30da21b5c18c84db0982321c2c28acb022a049408180fd276a1c043c0883d0f4e277c8e789bf0d2e312477888f1290103f64d090f1214e03f483844db8ab64c1c09490f12022136c1918fa889b7269c4d28fa311ea12e426d81310ded25464da89b31f52148247ac9a11f463fdc8288ffb01fb0c9407e48f18b661fba413c4fd1e320fdc0928487020e1d5a386d4b51bbd1bfe4f0845b13b214844d74687a9be4ed2290ce5110e514464da89b3137e4ba44c0445baa36046c08c8b54825f1b2c36b8baf06320c7422d812f0d361a7c29085110cf6) (ReplayFast.packedGroup 6 0x9c44d9431389da0522129cd6d10e50526085805b025e0c7418c86d70d960524138825316462c944c08b27062e2c32129c6cb0dae0c74085814904e2016c0978253062509c6138873c84a7094c50c8a17141a285418bc50925310b7616e94031699094e12982a7068e1e9c39494d1062d09c62608ac70ff63bc41388f1907ee498218bcb591c164aea189c31d12b20c744bf810b2226263a138c697098209c216ec5130a122cca0cec67d24b9052602d812f063a02540a48b1d13262d740aa8b65033a1fcc2b58499092e2cf45a487c90e822d520cecb1d13262d740aa87e70a4a191c305414980b602540978b5d0aa22d92085c09500b604bc085814916ca2d742a880950216052458e819d025e2d740aa8319165e0b741898cbc85bb2c741918b2e82930c6404a810b02922f440ce812f184e055402d8c2d06322f4434089030c3e1f7436f864d0a4e182461b416b8d0e32020a4c149012a042c04093750f4e0d1c1538a48829304640ce410b8dae0c640ce8149021605ac36587950d3614c42ea82c12786045408f8ac70d4909c6a8584fc83571a04664416b82161a6c18c86cb0a6217540b58bcb20ee28e20b5c6cb0d3614c42ea810b00b605ac520907717f105ae365810b0292154c3409125147612643b2410b8632042c5868a0d162e0446153867d2735042e0a4819d02aa1b2c2a9869b00b604bc18e83190dae1b443618111166e2c7c0d68afd021606ac28485311666130456387fb02d63bc20d5c155214d04460a4819d00b604bc18e831902222ca418c831d025e016c0ce814902222d7c18c831d025e016c0ce86cb0aa6052408882710a262d7a088c1550dae1b0c3658111035619f47e642d38646532a0d5c69b0a62175433e8b270a0a1264591860b0c4a21245ea84c10ff63bc4a85846d0f8a1c0c396838507560af42cb83f103560c5a088c6cb02aa1b5c36182d3164e0444591838d0aa233aa088c67d09821fec778873d2a1611b41c285bd0baa044424c925f2156283c1098bd485a71b2c36b86c305a62b1c3fd873d2a1611b4029927c85a719f41698b4d09720e3468642d38d96154c138ce9502aa06b4505810b214d06b619092a90df105260ce805b025e0c643658149178e2c946108a510aa6302c08c93b50e6e09c20a4c6cb0aa6067402d812f035a04640a48bef188a2a1c9da80710f0a0b7463f85f103a6141a0a4c119029214440e98eb305a509c62899388829309c40a48511810228fa138c6cb0aa6311a0a4c51300e205243a78bf0835b2d5c50b86cb0aa606b459a419d825e0c740ce8967063226d44c489a7058227740e98782833b025402d831d06321b5c36886c30d96067413889a91316279c2a989c312d201c44f181d30be215543c282dd0a0f0a9c11442718d960c6418e805b012a1b0c36886d7033a09c42838553135e27acaa288ac8a0f1b2c18c831d00b6025436186d10dae067428389c7063a144c74a89708a0f0c74365831900b6025436186d10dae067413884ed0a22270428985068a231b2c18e86d70da21b0c2608ac71de21cf408a8f190782514c3ab450792ca3a544e044ed89da1fcc3ed93e889db1544a1b42719326154c4c18959035b144c74a419d934226044df89b7058206744ca8981281626cc17f8538833b260446889b309822b1c3fd8ef10e7a05ae02987e9078223c205fc4970c85025605f816b012a4b320b5c19d017e016c0b584c117f2179c325419d817e016c0b5809517ca19ec305884910664a3494b934917f105ae05f80950a2a48e20a3c1c504c902fe02d812f02d62c545898515017e1fd45d640bf80b605ac58a8515025e2c4c04a88350e5e4a5c94d8147118202fc3458131162235f458c416b82d6016c0978319012a06745938b5725761aec3d691ce833b05ac0978319012a06743ea8b24833b19ec562416b80b60c744c58515063a04bc4c4805b131625fc18c81ac8227100ca75410b82d6044c014810a812b141c097831d012a13b477d4095863a016c1388507033a025418c87d5164513b6138831d00b6141c0ce8509012a0c6408d81ad835a26020ceceff1699042e34f8111260e042c06c819f1706067488083c284e309c404a805b063a0c6427684d3128a047c6c1895f0bde074c7ee44ed89da141e08a86d7158d13b618c827118323f245274271823209c225ad1412332084c8b34271a416045436b8ac7012a04bc18e832304e2141c32d8965096a15444e844b586463f8c73d885d0e3208849694271812a016c18e8969180e278a0d6c5511bbd025608a86d7158e025205fc05b162a2c3c24c85f30969025604a80bf0cf6413c58b4095863a02fc02d86a1012a157c66e4095863a0c6404a80bf147a17d46788eb0817f0c7408a86d7158e016c05f8fa3162102fe28389a9023e2c5204ac9a102322c3202dc31d0a221bdc02d8095022a2b2c13840958a22016c09786cb0dae1bdc18e85770a9e06b202dc05b0d961b5c05f86f70a22025427685770a9e0c9495c8e7b10aa1e042f3930f162d199e2ac857689db2c746c0877f0aee484ca2f40958a221bdc02d831d022a2b2c91a83250d22025496483251e9a153c73186371cf5025658e8095135d016e28880bf063a04bc02d86f709da2e143cd866710651e6e34488ef1445199e9ba8af889db0c8c7a6854f0cce1e6c704899f1762)) (q (ReplayFast.packedGroup 6 0x3ca6745ed801e4232250c00f094114860078f568947003c7dc442f801e1daa20bc00f19890a6600782988673003c20b40dd801e037215ac00f094500b6007802c84bb003c90741dd8c2a4c22031c0631aa906ce2f38bd881ab1854054826c80cf1c1c49d863e80c71be44034061871e3b2202bc397117d007607b8e6e80373de4763400f836617bc00e806700c6478c624869705fa333427f80570a9e12dc00787e3110a222445388a11cca160439c8856801f06cc00e80571892175400788cb20ee246a007c0d500c2003c2f7801d00363a5c09581b323c60bf47238da9113223644a3811d03a63ff206ac061003a06cc666854f189217542f791e305fa16643478ca11d510186007801d00363a5c095806300c21f9474894a681a70d941c8401d81a6007491088a081a7007445840d18c0a222a032c11d0bd90076069801d0fbe006c00783051d1a04ac03281dd11a6227c06a80d104b9077600e87df01a60c14032800f00363a34095889f01aa03440ee892704bb15842a88e6a83bb142408e93391226148449b4065803a3a2403240d3803a1f7c00d800f1d1a39ca061c213197d01960338063266d007e0f985e327ad0076413801f003a1fa200fc5430a8e21ec432886910e2233c2fa850f1b2d007641a85ef003a0ce4032806300c2391c00f8e030cc2196417d834d1e09007e41380d501a2007c30a842f0186097c069880f1c1d034e43d88771f922192061c01f0c2a035421785ef1c8e0c6441380d100ca018400d81510bfa030c88b940f101e4b12061c06500c205442fe887b10ee21940e987eb222e233a00ec8350bde1bbc19c806500c2003c00e883901860c6406986d904ba1e0a069c5470fe9030e06980c300ca0184007801d056a07745e9483980ca018c330865905ed097646a80d501a6019c032806104ba18bc44594d50bf920d6031806110630c144aa48279c8e003c00d816f024a20c44138ffc906305bc56588ce904f003c00d816f024a019403088199ffe085476847f580c2018c00d800f024a08ca3f4c0d301860ad40328061001e00740ee8f048fcf40b476c821520391f960328e91206d1f560f98ffe8bdf391c72c85ef00ca0184782446b88d63f640a189488f37186c56945ef8faa015c2f788a70f3622c43f1c5f911251f563ea80d300ce01942e680d50c5d1f5645385ef91421f54069859901aa18c42eb806700ca17ba3ebc94b1dda050476847d5a92a22842ea88ab0cfa019c030861b0c16207431e848f1032102a3cdc79b0d420c223e5c31d0152185413747ad8bae16046ac479b80c601844aa44318d2a10c23c1c1e317a51e062c088388ecb087c79d474f8b02175c2c8474980a64fba3a0c67d24ed0f461e88f95106247e239bc29119ad0f4662983d11f151cbe5a382cf0caa49d2396c54b09c91ca61f8863c89c31a14a4084e10a550ea61d494608e1b2bbc9bf470b9fa205c480747039eea2d3c1c48b428dfb1bdc72946f98dfa092237bc70d18aa41fc2f58a6a8dbf09047eb46a587f2530a343c05b04dd196e04180891f79127634f84ff1cce19b433a864c813b119421d849d0fae027223ac36508e919368be870a88eb017c23a934e8c972b0486a4647a3a218e48cc460d9b8e29747da843f212517ce50482a514b517be88890ff0b4e43422b5c7f901b605222afc04d03c5149e0a190cc8a4b1a0408f83528a2319c4957932909d1141e1ff8db70b7a00ac49280c7041513b604791d489670f4c848446d818a036425943f1887218321d8c6850f950dfe3a492508627441c17ac56522150ae626484fc84e3475ca1f916883b30ec47cf416b82ae062c2a092ea829303dc259412f955a2b92085c38f26663cb204ac5eb20ed016e18e86d7012a0524138805b135e0b04085944713b1042e1388095063a134c22d8095063a09c402d8149135e07649da87810f4e0dfc969405b80b6025409782710292042c5ff811902d5042e04a812f04e207640a4810b05ea0ae47598a8c85eb0524276810a857353245fb410b812a0c74138814902160c6436b86d10d860ae41898309023240149e184c1057a0afc5c2869f05ea04e409280530ff50c4e13881d9012a04bc0a48313151a0a9c790431382921e540ec42b983b202540978271029231c43ca8bec84e307640a4810b063a1b5c365827106260fc415c87951f5a28f47598fa503a62f9a15cc149063a1b2c36b810b04e20c4c1f882b9025211b215cc95d05722592236c46d0e7a175483b89d487e30c4c097831d0d961b5c085827102920fc44e8812908db04746b943f18d961b5c18e810b04e2052409783f10d961a5c29885d518de41dc53d43f186260c740858149023e1b2c36b8271064304a46b94313825e016c18e86cb0dae042c13881d902920c4c5f78a8713b631b475994c886271b2c36b827106262fec4d48be5023e29045fc83178b0241e2189c6970d961e5429885d513c641dc4b441d98292042c04a805b063a0c6436b86cb06262f244db8c2d185609c460b811f185216040ec8a52862704bc18c831d0292042c04a86d70d960c4c61389b5184a2f1c1388c15023e308c528858103b3074c2ee81d886270c6404a8313062e307c260810b186a1b5c0a486811866175ca269528862f1b2c36b8319063a02540858313062e05243408271178a04645624317937e) (q (ReplayFast.packedGroup 6 0x2baa4eac0d90305274e01483a493a3126424a8a7093933b140b5835c937b26f44e483dd07be3e624e4cf9307ca480a276cc3d092e313a0e4c1c909da174a28cd21d14d507de3a982150a3105f60be81f68b3f01541d144318dda10c22cec9c90b3a167c8e149c9a2ca166c8b549c393863ce41f1916c93870fa41ed8f3283ef46fc0fb8f66937f07cc28c49bda3de47a41f58f7c8af315e4660835c8ecb1d947518f25043244d23b2d15b0eca44624ddc0530749237646e91a693733cec8b783df22f526be4d790e68b5311842d4460988f605221d4c3a91aa90f467a48f9b0c123e4200cc01907a126de2f78264935326a44db83eb07ba3d7a4dbcf6b07be46ea47ac8f5136d26ce30e8da4907f20fc4d9908b1ec905f60be8f65079e3d820bec3d702f926de7b591cd07a647024daca7908322a324d9cfa7078e3d7a4d8c0db26f126be1ef90e0935719f4a3244df892a137a4d4d1cd1eca0f948db49a7957a4f324d2c5431892130456386970ff60fdc85449a18bae160408544df8712046c1f9907309bd267e261895f06e613aa37cccb50b121be24ccc7cb01aa0a1ca6949958ffe1f6c2c8898b8ca213724c4c08f011609b24bbd0c306ad257e26193f920c125762f2921c92a3316c24b8c7292973854700818a92934dcc43181d1154d251e24c8c60910b046c08e89828cd319a44424945863251d2121c68f04850a0e1e2828282c700a40b149418d822cb232dc0850cb524ee2628b70902b1b0c35f842184de1084136414d810a053236dc6970db5188e3118814926f17ac93549058ce22d8a121c5eb194107ee14e8242832708540fd400583260012141c3eb2a71000e14180028b471a042d148e180a60e9a281c69b077a1304a314435800e49ec21a85028fcb00a41df89048d430ef434d84c121522dda33dc547105a0414a8045e58bca17d42f380651461179633d85e50a96019447089132892552a33dc6a10fca17942fa85e70cf62a6430588550c3a4ecc96e854f17ae2952350c6a1273a329a493c6c70d96099a492c9fd054a293a2f2cca50d42541c49285e511c2150c0328910924b01942fa85e714fe25ac5188919823e4f922f2cca500ca179c2fa896b14622a3c34685e48a1f145428747e58bea179c48c87e4923b150c488491b80de53e248ac68d0d162eea28ccfff0a32425a287c50f174d244e2a589118d360ef426090a9158d2416265946291f3047c6b7485b8d42216a1d8c61507610f561ea8f6e9073156c18143cb8d0a20e200cc01907963ddc1ee8f8491eb52647b283d9237923b60948f9e91c31a8437b48d999c227c2077c0ef0159234668188d091ab0134028818a91a7151c377928886730d6c2bb83390af92346105828904cd0d3e06380db09610d261a4834e9187230c092407780ee001a467cb1506462c9a465c13905f5230e34f94bc91831a7c2608168916310649a148aba5165232453c3950bd92286a5c8e5e913f13042814409877610220b0c4c902c1176677b85d9171d22669c28a1682d31a1433b86c109cd01de03b816891270e1c01648899c2e1032442c67505d6140a43dc0bb10ef016c13648718a9619c43f184e690d30464802455f84ce157c135483d827204923fac58507460d5a032c5e700c91a9e15a857c80cb1a84a8386a10dee019434f80010baa0ef434486a70a861fec2c2892b072a04e4016858910d11a9e032883d0bea2a24353924f14fd127609c849c8d4f1a84a8386a10dee0ef403285f5000217543fa85470d4e29fc3fd8ac70b0a0e543f188690bd91a9e3448065077a20f42fa8a890d421a9a41ec55726a51a9e3538ca680cb019441e4869840a4fda032c5f50d42290c6538515058217d434493b710d2019408a8a89174229fa436c121005921a634485511c7a18d494148658666037241ec5f5151d1fd62fa896a8fcb17d453f476b89961daa241c329298a15440aa84828607150c2bb42c58aae0ae20d9c5450af906b618e80a90a9a061a032c50f00c9049e0d9885b18a22e645ed867d024e271c3da8c4b058a1f72093c6f70366216c6288b99024e2cf45ed81ad18960b143bf883c858b0ca4909937d2556153c43482c4835b2f6c33e83290d224e5c6278acb06ae04545eb8385173e153c95e41278366216c5cc8bdb182206b40938c4a835b216c608833717b62e641948303236239042fd88650366130434d885b167a314448e8685159616141ab811502421fd42518385111a0b2c0dd87e515b9049e09381ad0a9e21a60a5906090cb313c2a8812690b71bdc90e47b582aa1ed242bc6ef02b506ce0d98b3d17322e2462141b38366548490e41b3a44206cc5cb8b3910b6215c9ce485b9672047495b41b396ea06cc47c47df91d61f7c5eb48578a1e548211dc1c50475214633e8d5a907b3f0c535483989821daa12ec25d09cd116622c93ae906b20d441c843b08723f9a41cd1b5087e3fa200dc01b11da10e421f8eca906b3fac8e2843d236d1fa63f48a10904f4b14a8047f58a961a14273848d02461faea4383a28fd307544fc47e5838a035618e80d482bf057c13344e1a4b232e20d9c1b317b5003e00784e089db003c276449d801e1272326c00f0c9914ae007852a8fc7003c50f47df801e24123c1c00f1e85162600785888ed7003c7cb4739801e377237cc00f1c9102be00780ae8bdf) (ReplayFast.packedGroup 6 0x73c12742d185a24cd43c385950dba262a54fc095153d26d63408d510ca64f0a46ad3a911aa098460f81e284c309840ef486d9c16488422d43b98a961a1439e869709820ee456386bd03822fdc436494d8cfa305a3c0cbd116d51a2e3458781265d07660ec894c8fdb00543f6411f823e2ae2407d50f101e54349c58ab8901f2a6ca868af68b5325744da4557802e06bc70a8079019203d496b85a88887151c35c880f0aae2c6c221857293f327e442b47318a961b6a16dc69105b61cc49554bad8a122eb20c0c2a3039e09240c094a48a4729cc54c8a8f0a462a2256acc3115a931c633e868116712b5652a82a315a92c4e0088b1297571c648e7450f8a1e2eac2848bb88e3b1c749a6879d0b3217f2637c6c71e45002e0d4800b042654ca621ca3128162a224a4cc430315218e4a488631652073c56a4c6d89fe1404264926e885f1bb40ad426d8d961b1c15993d1085e09b2635cae726be2d3a3f4c055009e108222ecc110fd10246045809108b9147e7b18f690a3e3bf2631c1431e2d0d4e340835296cb0ef434d90a896ab2d942848b5498bb48845c742378aae14ec11b44458f6232e2221c44308891f5e3eb94a895a72b4c8784c5ba1b63f1486b865721b125d6153897498a7036ca1d4c4f9c4e53a2623c1bf22b209924e9c01313a5311605d8b8700f9271ea78807c90d3271c4348b3c988751eca724c3785924a42245c6c91a11109621285d2832f122c0cb4c358c42221a619d24d1cb648cc17949ad935a4d8c1354c31854e0a945014c2d863a1854054854d26091c2e38590a4984f2bec16b83c908e521ce2a892a710e514fe35c853f03b92eb66138bac985718843478c298a9e4a12613d2a510e524ce34f8932984b384406e4c218bc618846104853870a214a610cd1127f5307e980940e9837154462349298d02286a13fc92904fd305e33f8681169d3056a5c84fe823f2bac08f897a9823074c0e88aa8981b074caa14743a1ea1d0c92b4c0ba6a219444284aafa70e2ad2450c15d03a6228244cc899270a07445574a078cea0b1c164838709ce02bc092445f88be12aa450c15d03aa281a178c6990d06228417841d99f3e0764123903a981304644bd4933859252ea473c93311cd301e99d91fa97ff387c21946d58d8e1b541b04bfb97ee02ba3a4c54b02461d248f94bf782460e6c8f94bf186360ccc1ad4bef871a2cfa5f6c50d1d6d2cbe33e8b2e97d341bc3a74be580ae17b41ce812309c92f763df83a309352f6e1c68bcc97a3175c5b74bcd893251b25e4c1c51559034ea9880d2811f023c045826a914f504c0ae40af914e02ba5e3c3a51376029223cd38d08f12f1622984551282234a494c92906152f0e5d3852a97634fcc39c94210e3d2ebe43e8de4974f00ac925426184c24622511d3c71f1e061211ec23d0841267e1c784dc92bf139c1c394fb09191f4640889a28d47177484446038a7a267a262c53d12bd12ce10c84b280af131402b43398d7249ec0038487210e1af436081a50afa1b0c14594b3069a0ce4000866f09ee198c19f82f700221f440f083fb23c616f4301440981921022259c4670965188e34786228a17142c351483b857e0b0451146a990fa3482197c6a910761bcc19747298c3a1ca255ec0652439179e2f385f5140527d618d8abc91a30a9c4fa415f82be234204ec0e5013908f6025823c918723ac15a945c904f130456383871e32230a33dc5470cf6209a5d2c69f27c22dea5ccc2a50e411a8e08f8813242e1a8a5c5c11f289623f25c3c0f304dd093e1278784966f12549e98b3682bf340c100815e96f31a7c33b84ff05ce001a11ecaad015a031c11e4b75a05e3b7410a902095b3458c89d45f395b217ca54aca950a122a125b9c5b31ccd12a602284a896e3023c04580c1019a359a012c023004a1632250c4a103652da605d823504d51fe61a787f896c725c453c809714112b661538ad896c349644044b57950a17ac63e4b478c36106492b4b3b98c6142462e4ad985462b62597c38f2a5112a6254924c93eb0a944fa4805871a2012596d44110912c4e0608078928f12544a3478d8cfa1e32581cf3721ed27665758c5d012e276257dd09f20112be663e850919192bc63d883750b191e0e0168783020613f2258c413077612c24a6c1d9203516b62c085ac90a7123c429484f909e2532577c67d2a512b96608933d17312b8e62b8c3d0832312a56ec38f25823cb2569cf09028641aa254c4a90af92b16200857c88bf4c6422f4a6b9e0e29ac8704ac181b64c3255ec6b91cad2ab6aa8826694e32e1c191832516f113b690484ec94d70f3487149af935e3c1a52ec68f1ddd0ee61ca83b9081d296e1bd84fe94a70d5c1b887f48b531b0435c86bf000e54442d44a1f8c0a287a4d8c1a51362158251cc629147127564ea84fc9473299c8eb49c38d3616242e949b9938626e246ec8dd14720f8c1f491a294733d4c1ed8f4e91bb23747aa4a1f8dee07824fcc57d0aee03dc23e84ae81f749eca31802917d5001607d800493bf15f42ba855b2a2507de0fb8fb6936b26d455049bd8d3631ac85443e786e2499a1f0c9df137a0fb41f083e71ef51dae39f876b005924ce7d99057079a416a473c8e71dc524c6498893320a9279ea4b951493cb3b4c1098ed493bf26f44ef83e307b63e524efcf7f07d247aa4edd4670a1a)))) (q (q (ReplayFast.packedGroup 6 0x1f9e3f389e5043e086480c460d8c1a050c00d49db85460a9c56b49c9898242a24dfcc5b21b9149e2939066936743e4785814320d9269e85d8f01028a3ff2222cc8913c626fc5d940e9a14211145bb40e5934e03a40728eba934f3c440708fd088733f2c7e884391f9d17765cd8bb30bba2e544d389b2938b1f047008b7693670e2ca21925e859b18943c68701059926b608e8594934f074c51745dd82da48845dc86ed145e154c0e98bb50bba2edc6aa88070e02268e2aa83a0931741dc0b64985957e48845614961812a0202467c9850f22260a427d30318d232144588c92908f16f48844843908e03ac0718ecc8edb0afc3b68d8090730ca49ee48138a26143453e48059316046c08e8958865b223419647e1973e21223eecac70d9214e2129c2531b010f1e375884e81a70f1c069449d802612723ecc11b17591d568848c468e5b152c5f2448186f2120472687548393162c0e446a78dde1a9a309c4cb14b5183e2f189a68b970c6c4e444df8a1a137a2abcc59167514b65c78af889e30f144ed44ad80aa12b2238c38f0b29113e25c8081183e14340a58a8a85fb1bbc3428357107253d43ef8183178a0c1434b89a514a624aa0c4c2c115a24f0c3ee88ad022a262c9be81888103020452582fd064628ea040c081256a0c42040c081144d10c6376854713f10d1625c85cb296d020650882bf01024f0c5c481150ba2297a17ec3111422020421882fd14be152c26084e7256a0454525941f058228ea17ec43114220bf45318081023a14241a28a610a82113c2a7881328710d16508831127d21f8495a8719068a292a227c471142110c650882fd14c602045138431089e297c08e852d14c21504238c9a3179e28ea227c2fd14c6284451382bf06221a5c040854b098213f409888111a92268c23844319422289c2188a5f023a153c5089191255510c62ab84f11422289c15f82fd06221a5c040854b0ff6130427381152152507c1b89261149610c451d844f210d155e27881a501b60cfa296c7d927d11466294815a89e30bf404084f12986380439689ad21e113c656982fd06221a5c508808109e213dc854945b14be26b460e42fd81020c448f1851914960bf4513869128ba123c62485d5136629a228cd05d1421142e35c855723150206508850b1496258408c80811475142e18892b5144e2844574896088e315445304343958e1b2439e43118dee146209ac311181e04d45cb8343256a31421a1c135157a2e5a09ac311181e216c62886ed0686153c238852d08e2142c4e2854b0686153c59c906117b2052c1949445026914b660d83031899142e5748b3888e32ce45c48c40868731c45ec884319590c46638860b0f4e473c5ec42858a1629f2126c5f1100905b60ae8249049a0c645af858302da187414286b30d6e1c1c0338d710c2a1ca45a0428596be19f4303424d943209340ae861d164e0a144678342850b5224593424994320924126c5eb16bd09261708ab114320a8c0ae863f103a1ffc2968b5e83230ac46b2843910a105c62608bfa82db17ac50c403f83aa160c160822d0aaa491c67387850efe00fc0b686b726fa0934124860f0c260c440718171087a0a14238819126b92f3e0a58134962b13ec17390f284e3475c13893a2948317ac0e9933b0b2d0e865fc8b15012a2902196c74f0ffe20743fe92130c4248b47d78e6507420cb431f484f8dda213a3d4c19d1796187478e834689d72f3c6008b9f0f520d1a261c61d0c7d113e342853d0d720d2418f8ba1022a130c246813502964184275950106e6113a575cab9023a2baa648c80f11592a3604a8a8c990f521c9c04c8190764f0a614d45d17ae123c61449e18a861b6a351c6a3193642724e7c9ef13c210644e743d59a960f544f789e1139e10648ed459da242450a1eac3d507da0f5c8ec43d587aa3dca138c59d04e131de9b893df19292a8e5518a0b13e607545184c75901e36e2639c80f2289224e02b8892845718742a686150455311643e826a91db0ef434d92e10a05116e22d88ec9863046c08c8afe983f061c7a2875781e21d5a021c0431291305e70a894897a3012c082817902492f0e0f990c4978340ac81c82151dcd06260e5854d063a02a40c480d48f03552c3c04bb1823204744cd872d17512dbe2a292e2969b3db410c919e94fb2d34639809514f92c6e7988c448a4f149c78149ad94c6142452f48a7854a0a8c50745f392ba0acc0ef85f3101e0c24894469da006229a27ac4f50d3a3e7410f91548d3b08941108f2889eb46ac7ad822322710c4e189910e893b0084013849c88d72e4c86f43b98c424e8a0a8c2ff0ea102be58d83f70e7a1bb419a87510d961af4363868309ea13bc27b83f507f24f9c1b884870756153ca828b6f0f2202bc1dc81c505fe148417d9329034a421ca4889ad26c605442358a050d3a280a5b7cb1b07ee1cf419a86bd0d0613d41fa83f927ce0dc49f8802d2516520258dc4f715ef0fe43eb475788ae3bac5e0447b88f60fec3ab47c788f64efa069c7c7007610fc0694a9f9aa62f0a472d38d10191d0e69d8d390db108ae2c180a92aa6123c3a14063854607442f580628313062411588e4938327041468bb093831f2c84c8de4910b22144e081191665262e4b2811914291e861f487a085f3148417c472f99222a7c5b745958cfe1cba127c2a3268a) (ReplayFast.packedGroup 6 0x1ec5f585b302d6142c0ad84310ed60a743db83d102fd05ae0098029004e36b434b86830dda14c497085b3099a058c5f5855300f64ea41a694972a2a52043eb4157813e1bb434b85530e620e7c18d8dad256a1a0c0ab834d02d6096c12f81df0c2e27d44e092eb281e05fc70a8e010b95097e376855302ae027c6d6831b0e624ad42d7825f281a1f5a12fc34d0636161c0ac836e84b71bb4398831b04b505ae6d68157069a1bb434b85310aa61cc41cf831b03a604d40b5825b8a8e2f5c11b8ef3281d05ae255825b1c2a38040b5425b8c4e23742de82131371055e37685530d2e14c40ad8431053a0f443768553256a10c428c809f0d2e1cc41cf825b02ae15044e0817e82af096c95a831b0dda1a5c29885530e62027c28c815b0a1610c40ab8801192e185c12f818b025600542bc82ad215214040cf8904855b1bb434b8531078216dc2f7819f0759096e37685530e62027c28c81590fad055e14e839f0d2e503c2a089c107a205fc0ac815682ff12ac3eb90bb02fe0ab204fc6ed0d2e14c42a98731073e0c6c6d692b50d06204404f842f0a32142c0ad8431050e096c25587d31f4216f43c98627075a074c09a442f9446079c360828684b736b495a8811013e1bb434b85310aa61a0c14e834d0a1610c4143813d0fa64fcc2e984f307a20eb454f815784b6055a1e8c6810baa074c09a894717a90eb685990c10dc242f204fc6ed0d2e14c42a98731073e4ad434186710cd619cc2d992af137a518c04f8157275212ac05d8627026a074c4d342ad9026183461d8c38850f043439f40778212003c03b85a48493153405fc0bb129101de37686970a62175495a8a6920ee2eec5c48c78801f1bb434b8531256a1a0c0078a610aaa2d9c05f815d1632018c55a827d244a14fc4c880a901f601da05fc00f256a1bb434b85310aaa29a45a88b6711b62d141c780bf0a1205b42a38bd70dca2b14254855b030626ca05fc38f256a1bb434b853114d2003c53085d506364db440e824915620d7c05f816d0a8e2f5ca2e92e310ae156c15a82ad0c2d02fe1d680be84931f04203945d23d2125c0b6400f8dda154c18d800f026a01c4124854d12960f44143945d1f2612640b643d1a56a14342898b4f02da0bf485042879b5a0c6c2a6894b026a01c43768683151609f464b81df1566115c79282a31d9e3d541228e0d050e3d22124c6970a62154c09a873116860e7c5a784950a1a0e247be8e2723d1003e376855306364ad4341800f0e620924126854717ae51742ac88d50ab612bc07b80f1085e4c141b78616849b154c398839f09560b7459b860f1ea247a2124c6ed0d2e14c42a9800f0e620e7c18d8b310c3601c4286838d1efa380471385af0dca2f34124400f8dda154c34b853106364ad4341854d1296003c5eb945d08861b942ad81830cf625bc22b8c96801f1bb42a9831b0a9a252c0ae868302da003c16e8a8b04fa077c1e8807109323c941268c0c87a34ab4554400f9b5a05742c192b50dda1e2434b85310aa617549d784c1214221c41c290a90b2216dc3fe9213001e144c57e8b0f0c3a20e2007c057256a36b437686830f121cb418d854d12962a2c13e8c97001e0714225914b07a201c422e461b8e622cfa307c553086e0e2c39884ab073e47a22d7c94b0da62c6a084c1090b32169637685558d2e2f8204fc5590636151ca2e92e3105a12bc04f87568213186c6f88109256a16942ea8555157e16bc3c286b521462bd22d7d2b514d2169455f92f315cd0b7e15f86930f161abc2d182df0b5e12dc09892c28aab16040e988e3044e201c3808555157516963408c208b0f0c6c1a6818b02ae21f4a6b436f84de1aa413241098b324ad41b780bb0eaa08fc30d86ed0d2e1cf453485d5080e0ffc4c8945d021241dc3e080bb0b0e2ea44a881f32195161e2c381f3173a2ecc5d88509092e417a2c3c11d0a3b40d47cf903316b640c2084d4e5021242a21b7d2b51b5a37c453486ab0baa186c37d8227003e0ca45f3801f063e23cc15f8681023a18840f986930b324ad4341862918520dbc28e816102c6132409e94291e8245fc0a190808a3b18840f9869310e6161c3118c770b4a147463f860f18bd21ce6458c671906142424b88729383500407d48f38dda4ad4341827d244a14fc07d80068df741dc31092b511e61bb434186fb173a09f44e0836e8df71a3c95a8c2917664f349ba881c844f07cc15f86930b02074c47187fd100e1e2c37d870105be089c09f92f4956336b41a68765275205640f387d695171b044a5835e94d31a5c534461b8c360572531c26f008e2ada40dc3f728c51b9618d92b50a8e51740c28e2710221f5a30dc59914c218a430d881b063e1b940f990d28dcb4ad434786e5126e2c1240dc61b0b3218a453086ed0d2e14c42ea92b502b60a74531917f03e61a3c61484c302da207440d92ed24264cfc73284150a9e15448ae8b0094c71bb40ad829d0d2e14c42ea92b514c62f5ca2e854f091e1a3ca344a638c3617540b6850914c529a69d784c128b60fdc4e44a638b0e18fc40f881b0e6a484c22894171cca0eac7938afe94c34ad43fb9159085d297e9d4815894b7408c81483db204d292e22984aa94772a8c8414a27944e47941eb8f80944f0f241f18f8c94330e3ca08899e94231d0439749298cfa24a24fcc61d18512796182886d2099)) (q (ReplayFast.packedGroup 6 0x16402e854503ba077c0d985770fa6004c14380ab0b6a07dc03889791da5017637686950a6200ec01e85f9025204d4409901080b317e409a839f00b212ac4a380711dc5016611c86950fca17e43418059047213dc3e9855902fe239c9d484af0b6a03dc3f340598d0615d4a7b813d099a043423d9264807b00ec37686950a6217e495a87e50d061304a8586c1007a514c4de403daa1614f42a185490dae130495a88110dda2ddc5ee80e90f6253bc02787d30af207dc5e089e30aa2277201dc6ed0d2a14c42fc92b50d06045470590a116ee2b1c26087b129de1b04a3182cb0b7500362d2800f0dda4ad434b873d001a01643e4806b13921fb43a683ff041a00f495a85a50d2e1bb439e80590982003403589c907ee1fec02e803a80bf074c0e78ade80bb20440bd84fc807b012c01e403b8b4a01643e486ed0e7a1a5c95a800f001a01ac4e483f717ea3c641dd842d0fda08341fd83ff0e9a0f1402e803b217242d421f8438807736b400785a5078a1bb402c92b50f921a5c006806b13921cf41ff83f707f61fb41068bf51e320eec216805d0e9a134c32d90ad01ca42e484a90b51e0a42dc7df846500760d341b38e2b21660e4404d814f00be1eca02ec4c109a601dc036814d0cb63c2c7818ef91e223aec787803b00ba06a4715836702a64a1a0a6c215218e3f0484b90c90a4e0e4c27b90ce80ef006c10a90c71f8210f4864406d919e074c4e5406b89821bb439e8697256a1a0c5638b770d820fdc202942928c64ea440c8ffc80bf01743924059801a1694376873d001e4ad4094825f1022016405d87c1080e0ffc02f85a50dda1cf402c83ff080e1f0405d92b504be20440078129001a175403b866d0d7248dc03589b124c901ae02d86ed00d608d41ae405f80be3e7a035c0bb102204a4376805b00ee0d741b5881480b34ad412f800f0252003434b86830472043c02c81df0fce507409e802700521334086880880b31a0c6d692b50d2e097c006800f025208e408788110dda169402d806b069a016412a8d1d01262dd47ff814d00da09fc1868ff8829b05340c68329012a2eea0c6d3b50f0e1aec16081f31d3e05dc4cd4059a56a04a434186970472043c02c8fff00da05360a693e5170105360f9831716fd01b6a378b1880b336b495a86ed0252016c035834d0d061a5c11c810f1022253402c8fff00da05340f98b04829b01b40f9897d1f6e0854596406d931e5424583405982524ad437686830d2e08e4087873d276a025402c406b86ba08a40f34059902204a402c8ed51f6e27a40f9899a80b3204409487870dba1e143838f9f010617541e2806d1ffe085410c8059091e0fec200806b03e6266c23985a70c8101ae40889e9177611cc3a98afb0c8207bc9d48475031a04f202ccfff00da01ac02c82ad08160e140f689e918f22eec239870b09ba07bc0f5814c83db01b4035805903e207cc0f6899b175211cc38584dd029b119c25d814d1ff10ab61fb84f70aea11146778c790faa2ea212fc00f0252097c3eb427f9dae085480d425f801e04a400686ed0b4a1cf42ea8697256a02ec3e0840707fe3e7c00f84ff0cda01dc02fc1df044e017a03bcf9f047e016c3aa851d04be01dc0f9897d062e266a114c027275208343f3407780d2275c4f4899d131e074c87d82bf0ec601dc11489cd053a185453181dc84bf11cc57d8b5b0e15017e4bc805e844f11cc16b8afb0cae1c2a00fc811003d017e81490272046195c812401f8eb21402006c6ed0e7a175400792b5022a00345bb888704b6382c11392b504b6017c00f85be80bf25fc00fc329003d0036376873d0baa003c95a8385001a221c12d8e0b186a1a8a006d2b50d2e1694376873d07ee1004202800f04be04541e2868309821f24563839b2436518c27f86c1089203e4408942904fe0ab40a2800d007b553c782400d807a04540fb865b1e1e3c3402f922706d20b443de800d1e710b4602f922706d2212c3de8ebf001b06a400642ad807a1d94aa78d05055a08547678f871f22212c7c942ada2f645cc8ba884b1fb509fe08a89a684bf04540e593a904be130440d8b7684bf221c12d8e0b03e61c4a12dcc31132e04744be41b5899a00a40098bdc82ff1334a3c416b9e3204a41e19261098227520b1c7ed00a61e0a0abc9c90251042681a903707b640c204fd4c31c02139203bc1d3071e0b42007c1091b5a4ad40078077013e055c1a68163175e06b20b1c6831b5a0c6c34b86ed0a62154c2a6894b069a288c0b192b503be09fc64b825b02d6518c297850082d736b418d86970dda14c42a9854d12960d340ef85bd1e09058e2a684cd27521edc97087cb04fe16ea0abc6ed0d2e14c404f88f31b5a077c95a831b0f121f942a9854d12961a0c0ad829d283a06d40ab813d2906325c0b1801504b605fc9d7812b1eb2095437187cd02d505fe34b87e50aa615344a585310baa1a0c5e384c1079613f415e817e84b71534a0784591a4105fea31814b1de6110c0b583850eea428408a8a41026a0b3c3c2877f0e0e4df43218499176639541d0416b9c6a1f5a0b1c1b50d2e1f94a41941d0d0614c42a681570e5a00b4a0780a5059626f426492c482af009c0098029099a1edca4189bd0ed616ec0c288111ccd027e37686970a62154c18d92b50d061cc41cf8801013e055c0138013005213340b192e12752) (q (ReplayFast.packedGroup 6 0x235460b854f0ab6123c0408183185a14344b790bb11a62a8c227869128d22264641401f971228ba00dc00f0dda1a5c29885d5001a4ad400f8a69003620ec9f68a7f150628f49b3818913f9006e95a86ed0d2e14c453485530baa006c2848a6d092e2a04340856680371bb434b8531256a29a400d849714da2e24514401b8dda4ad42a9803d023a006c5198a9714ea0afc1c78d6e80371a5c95a875f0a9e006c2a087d10571006e08e801b1342310a00dc01b145100f637686970a624ad453485530d02175401dc5671501007e006801f0076020428985630dda1cc41cf81c714da124c25591e88077007c18d800d0102144c545800f0dda4ad4341854d04fa320408a8ac7112e2a0c53f889b147a00fc4fe401f801a003c95a811d1901006ea058a6e801f003400d92b50dda1a5c298800f1426007c0b68a0b0baa125c01d8a1d14ba0ca4506403b9426093450d401f801e0c6c95a8a0b0dda1a5c29885d50d06151c5eb945d0dca08dc333854f0ab6389c08a82fd142e060c3488c29142a25bc31088d3143a154c227401b801a003c95a8a0b0dda1a5c29885d502ba006c34889f880371a0c376800f141a05b40ae854d06361a5c29885d5256a286c00d8a1d0aa602044a584990a260d7c13e8c9713e208b44d58a15275e1304525823b2325006e50d816d02ba1a5c29886830b3217fc5348a1504921424253835f04fa27c2007d2b50dda1a5c29885d5001e154c50e8a1b0b02006c0948a15100a007c50986b11ae605b200fc10b15ba142425c816d142e0b144088e788037003c37686970a62286c2a98a1d256a26943e4816d1426125c00d8b77070a1d0200dc7c91426286c2c085d502ae0fdc5fa8a17168e0572007c00f0dda1a5c29892b50d06020400d8f1902ae05ac494874d007a4ec40b6401b8102006c00f8a15100a143482f803b0dda1264026c1b302d900ee04084951425007e04090a11596284c0b684930a26441200dc01b009a201200dc01b16da02044ac86ed0d2e14c495a803b003e016450a850d05ad016626081b528c500ee2478385010217541d58a1b00762854026d0a1159612aa01dc50d132a1f141f7401b81022ddc50a88050a1a41641c68a1a801f1bb434b8531256a003c37686970a62389c3e080bb12b24ad41ff801f02ae2ddc40282271f3d003e71387c1017601a44ac85d5010214a403e8e0100f63cc44e280c7002a285440282090a1a137c7cf8ffd0212410c82c81a9071a1c9a006c6ed256a1a0c007800d0d2a14c42fc87e5003600ec02694c31c2a01f4700807b138a376406280c9002a004c09e8b7300b205b416e805d25ae01dea418db280bb1324215807705ae2f6c4c3405980fa01ec00980c91bb21bb429889c51e62380470a94c30a521a0c62789df0aea06cc91b82370da61b5c2168b1b06ba016427789bf00ba0a8c554405d984e26fc151897280b319dc39b815d00b224c40ec8aaa80b34ab449a404d8dda1a5429885f9256a016402e8acb009a01c404d86710b6616c4a31815d13a618745138f9a813700ec02c805d159636b404e86ed256a096c026867d0d061f5c4088e790156026c143813d0fa6079ca0e8f4d06b902ae1af850d01ca261a04ec04d00e2016402e8acb0dda1a5429885f9007619f495a8ee50a1a2bfc4c3809d01561324072cb4b0f6a2c42055c6ed0d2a14c411c92b50d0619dc05594630b6e0b8477440ab821a1f5a04ecee50ce216cca3186e913a63b7a026c05900ba2b2c01d86ed0d2a14c42fc8683110a08e4026809d18223ff204ec6830dda1a5429885f90076016402e8acb110a08e402688cd013a026c3eb409d8b6616d495787e70ab2156c2f7409b8dda1a5429885f9256a1a0c143813d0fa6031406c8df90ae901365658b330ac617540e581df00b6013425b921914322cc2026c1df047e072c92c81e3005e01347cf815d29b6187404e83a880ef026c4c1405d82da016401d867d256a1a5437685310bf2017433885b3255e518c2a781b505ba36c202ec16d00b24ad434a86ed0a6217e4341805d00ee260c34a86830fae06bc14387d328c6486c264809b96661f6459a407780e2144c1af817f09323e4c236806d827a1f5a02ec16d00ba01c42898f1280bb016437686950a621f5c27992b5102205b43f285f91306017416e8885202101768508b7717ba12ac9e9804f0e15016695a86950fca1bb429885f90d0604a44e4874d078216f42d9805d007a05b402c898315fa2cd42418b0e80b305b403885130eca052424c8f92807b16cc02c812880774ad434a87e50dda14c42fc8683026a01c401e803b025227243a685b31e26144c0b6805986061614035403ba56a1bb434a85310bf200f409a807100b200ec77240598a2614340b68acb169d00f609a8529298601f4700807b1e6227146ec80c7002a382c5a78a5b0412143408482132085006e00686ed0d2a14c42fc800f256a025409a803b003614a4a61807d1c0201ec7988dd9018e005452d82090212084c821903f07b6410200dc6ed0d2a14c42fc8135256a1f94341803d16e6016426084ff09fa1f5c3a6805d00e201ac029804b0b0a22fca6e84ab003631844a385131f2501ae3f683c109820494083948109020ce44f3948280bb1ae4a4082ee80b300f409487d6807b00ec37686950a6217e409a92b50d06204401e81290472) (ReplayFast.packedGroup 6 0x2622072c0b10de103061648ef317064b1205ac69f0982526c3ee40ab9c2a2e1c03c40a3872a2dda04ec95d09da12ac883409b805a2004092406d92ba0c2486290e121623c1c8728fc7042a10f453c406b804e004c09c807b00420d0c37b84fa804f008434f813915ee4b82010c02102721a7c97083f902521a1409c869f099a0d8c0d78c3680434ea409c802900260084013869f00f626eca7792e10f06121c03586bf0d860ce4a418e4d292e157ca57406b82721a7c164868525c213342a488270b820bec18f85bb002601ec03486f7001a21fc04089290bd21dc452a4069a216318c83a405d8c2a09bc2af80a3082d016634d83bd002a07242bd89c2808b382c49a81d11009010e0218069008a38e401f8e5b001a06fc05d80ff00b201740358cb30f82030406380c509163d64353886d13ca026c0ec85e680d700fc05d8e390162122c36a8cc108c200543dd405d8176530c6ec8c6f06c101662b883992985010e022803f1c72010c02c82091982033405a805c80b338e4035803f002a080c92680c5067e02c2021ce391cb606fc05d8265001a00fc4ae806b00d2011402c80150046080c926807b018a122c02186a7013501660068e5b1c7200fc02281bf017609944ae806d00d2082466080c706b232cc3778a9500b2143c2ab8b55069e3bd4127409b90da116c81e9049203e091c49f40939a5234ac36c40778d361f92036d049293a2baa02ccaeb00b101ae106820f002a539a034c31906364d64022803f1cb601a400a8027249a03140b2813d03b625e48a0901f028241ea034ce39007e3304058405d89ca012412e4059927e4122022ce39007e02c4022831b00b101164ae804480b31fb4660404583d200fc71c80b1063e0d843778115001a01140b680591771011671c803f091602c418f9115022a00340228b0b27860b045c24045822a07a400686910eda011495582db10aa19243054045808a153c2a8850116ba1a9426491ff1c690166348876c807f0034182403d8c520a6a007c54d1c02006c0078790807706fc8ac8266803702fc094400f817624342638186801b0034007801b256a00fc4ad82bf00761bb434b8531007a428440293c2807f00ec95a86ed0d2e14c401e90a1100a175402c803f00ba2a045158a7f1b021e143bf86b300d20b0c4fe4069a1424ad451582bf14fe2a042c0889b112e10dc37686970a62175429f8a7b0b460b7c0fa85ff078a12f40eb8c0680bb00fc02c803b256a1bb434b8531007a4284402805d0a7e01a45188a8904a6502c2868a8f0d620202034c03b0a7e4ad41c680810d622e2451684b9145e1424382405da56a01745c48a3b146500fe02c92b50dda154c040803f071a01765c48a30807f1bb401d92b50d2e14c401e90a1007d016602c803b256a1bb434b8531007a428440285d520b234bc02e8553010214344098a7f0a8a22340ee89fc80bb4ad437686970a6200ec01e90a1100a1654850806c80b300ec95a86ed0d2e14c401e90a1100a175434183850f8208e402c805d00d201dc035806d950228ac53f8d810f5a1e12035c06b00d901de408842719ea1fbc3e9928b02fd01b65448a2d111a0afc4ff88f900b618542848b6f150d01ae25c8b8b14623c5451a40698d02256c4b2896b12da0afc3498581111a255c29f834512cd017637686970a621f0401d92b5007a1f5a02cc6ed0d2e14c43e0803b256a00f43eb92b500761bb434b8531007a42842a989d3027a035c06c805928c619c43f283a5002a082431792d880b300ec95a8dad0dda1a5c298803d2142154c3f283a5002a274c3e08683078216cc3eb84f303ce01da01ec6970d063c6409487ed02ae13043e488bf073a27146b5805924f216cc03584fc80771bb434b8531256a00f403685130102154c01d81151e3204a40ab806907fe0fdc5fa8f47013a125c02e8115272605dc0498b02807700f4036851301021bb42a986970a624ad4341809b01561a5c3768531007a01b428980810aa6142434085d50076144c040868116ee0fdca9f921a8137144c0408805023205142608ac716ee25ac4b1896d0d820e1420283f70802125ca148ec91e72169c7c2406d807a4ad404d806c8157125c04ed3e51451026e24b896315d228a2036c1ab007901a60ab83fb00b101769f2895a80b305ac0ab403d807a4ad402c896915d2177202cd2b500b2269401f40598dda4ad44f0803f900a4f94515403d807e134c094811d0dda1a5c29885d5256a016401e808080b30474376855300b211c451840599232217c430896b12da0e3c196403f8dda1a5c29885d5256a258c5148a7311fa1e143bf87870d661b7401f855314ea160484e8a6509aa168a01fc4d30102071c5f6403d8a1a134c24a838920be416471394f7250201b200fcf2d0ca2267a00dc00f001a006c01e92b50dda00fc18d86970a621a0c00f854711d62f5ca2e86e50cce156c713818312de234c13086170bde215c1b780f1281a1f1c970401f80b24ad400f4059a56a1bb401f86970a6229f451594570dc900fe34b853114d21cc201ec01b001e1bb434b85310baa003495a803d007e4ebc8508385022a0bf45478a931fe60e8201fc6ed0d2e14c42ea92b50d0629f45158a7f15062f5c15f94230ab630b44fe403d8a9a0c6c37686970a62175495a868309a6047400f8bd728ba1ac422186e50cce))))) (q (q (q (ReplayFast.packedGroup 6 0x13041b1813b0272448c00880cd019e227409288c30ac1006602d8ac716ee1b4c1cd89890059005e05380211596034400b85710139005e068801700422b2c05380a10d3e130434294c301d200644ae8a1f0b821bdc27684ff09560ba48e64019802e03a410280d10032530c02d8021014e130434285490c2a3cac49d8989005a04e407f80ab015201aa07fc6150a92028402d868501be2dec1d8834b292e249a074c01701a20064a6180a700b602840108acb0d3e1304342809d0a921854795898901d2037c49984a281d3016c30a89890d3e287c1a488cb094502ae1378a1f06a9027637b809c80330344053802126062b2c00c857112ba03a418490e121da163c858401981a2005c0508021014e130434280190d82152c65a895d229a012418490e910d243b41f68f068033130401084e6802f029c300802109821efc0108acb014e17842558019002e299c314920500972574276401980b6130435f86c103c211dc02480aa802f0084050869f00b613043428e0515e247cc23b80170da60dec060401781423814010869f00b6130434291f308ee006436980ab002e0302010c0a701421a7c260868500421afc30a8e05009603fc0e081570bf6163400b837506ae12ac30a8e0104ae524c00c82bb14ce13d4040415781fe012c05080210d7e381430a80a709821a1465a85b527021fd470086f70956006409a808112ba13b459e81d3229d03fe02580210c2a1afc05084c10d0a03fc65a93810fea12ac06885cd0af6533400c887f01010416314827081ff028401086bf0d3e029c30a804b0bf61b4c08289770956380456d80fe820b1a145ff85fb1c0201764ae805c81ff23d407f405d8c521cbc08b9177110616a2025c68509821a7c05080210d7e1854369837b27021232010c05b0042005402584208043055c050869f09821a140b58e0502f600840e0858d0b8213fa010c17b014205ac0ab805b0156008434f82fb02fe06240508e050b1a0f0426086850b76016c4c4802d024204141ab80a700ba0f8409a818d12ba2ab42628c5715c62bb20c6c4c1117d0176255846d0c1201720c4c157014205ac702817b0b160dfa0bfc1570d3e24aa0bdc0a102d6055c34f86850c2505ae02d80ab014e287a010c05b1312028434f84c109fe24e41b8848724c20e8c01086bd0d720ce4a4182670522421c0d284a0804313043428e050df21f8c010415780b62624050869f09821a1409c815700a602ac0b28375074600b40e280d5020d059635c810d06e62faa0abc4c102ae1b042464157a75e1a7c02d84c10d0a22fc05ac0b50479043606f81e7000d042e0e2887681a3029c30240af81be48cc03c40a781a22b1c2608387014e028434f8107015e1af433586b90a7214c408580a91281042e34f84c10d0a2b6c9cc83f716f102be0688ac7014e13041c380a1020e003434f868506ea54145b885ed038a03549c080af0d8e14c420094e901421304342869f014e03441c38ac7020e0dd4006950516e217b40e280d5270202bc363853107ee381495794e30f8217540e1857f02160994a48838510a23c14291410b81421304342869f014e03441c38ac7020e0dd4006950516e217b40e280d5270202bc363853107ee3814957854f0baa048437c857f022a0e1414e810b021a1ea4275410d962e2c641218a0c82174b340ae810b10b204342c887ff103a130a086d37116cd042e38384c2815f016c06886850216130434f8ac72a0a029c1c380a1020e0dd40068b710bda071406a93811c0a070c09086f9022a4b8c36c826710ee1ab46a087f917a2104430180af021a054e0b6814fa59a0e82086c31310fe24a429186250bae1c0452293b51439042e050869f0d0a029c1ba8e05158e13041c3805b020e04840068539013621d436381bd038a070c17c82670cca0a2c09d833a820f008409240d1814e028434f805b09821a1436986c90d8215242a584e31c0a0dd40608b090aa61fa45ee40c18b1a2d8405ac0151791029e050805b09821fec9d788bf16ee1b4c3608e050fda164c11e40a1814e028416482c70982041c71a8b76814f028416482c7016a152430a94c1014e15c4016812506f2208a05ac0a105920b1c33984c10a921854a6080a70ae200b40928383035a10a406040a185920b1c08680d1011600b41cb8395014202d495a895d0956181427686f7220d02d6050810d058e0b24068808b005a0dc41ca83970d3e130408580b5243613fc5e8813b05d60b8c30192cb138617fc3a8410b821a0b1c16480d1011600b4050839506e238541cb83090956181447a810b01fd03a60748134829b213c39740e9991a4f3c63440a1821a0b1c16480d1011600b41ca83711c2a0e5c34f84c10a8613e44af8adb0ab202848f184af0afa05f407f92730215034608682c90982034426d8acb12ee383c09240d18d3e130408682c7059203a4016837109fe0b8c175814d072a12ac0688ba700f62f4c0be808081a31a7c260810d058e0b24074802d06e213fc17182eb029a0e54255805b174e14a4210817d0d8e020429c80d081d30b1c164810d00b6200409280e9158d053602d84c10a9218544498d53084104361638107014f016c2608615014e3cac028842082170edc31587090cd1042630289a8820f016c26083870da6152c3f48b770a6608f207fc5e10bf628e2074c6d303c6) (ReplayFast.packedGroup 6 0x152c02d802b0309001e011800f000e00a6183895d0051001e2608e2f00b6005c2a5802b0e9200f400381210046003c3428945005a015ca4383710d36049c2fd813329ee37e4255813d1e7d00b6260805b00561d24090800f00b200b47178017035a1ec202cc4c1019622744758d190c5a1a6c8f3403d80f203b40c340078056005c00784c1120e1ae433190a901f6001c96b8269299a13f41288d6106720a640c793a50615008e2a58017001e13043428697158e003485480230d7a19bc19b873d0902001a011d3af0a962b1c00784c10d2e42a41b8812100b600ac3a480170d0a008c19a809b0a56071406a8c868057152c00784c10d0a023440885d1024604840bc802b0d2e4ebc27f894106e2008c016852b0d8e042a015c5d10242048c0468017001e1304342802b007a1a6c2c4805d2486037c19e82cb0376266409387eb00b2042202ec05b001e17440bc802b007a01744ae833700d62e4c720406b811a174409181210b121a6c0bc800f09821a1419e82cb0376051a02ec0b10daa311202cc357005617440bc81210a96005c007805b08da12ac02c92c71bca0ec443e80e480b303dc255861508bd00f601580170bf61784876402b801e0c12013caef109d008e02d83b1002e1b6a010c3052399005e00b87c9001e008c4899123123a13045b28ba124de213428188ed026e158401089110d92154c4088385060a076c4ae89eb17421f24182840903b617544f789cf17bd00969e4826e8047008c00b87c9004a009c4ae90c30299009e0119221004d00a619b846a804b009491080250046009e00b83851421009601187c9001e13040128b6b177e0afc9e181150232516c4f54025804a009c48a8bb319120afc2ef82b7022a0464a2d89e2804f245428a932c804b05b43c08b430a2a0cba011c017001e13040068697199e1b2456390a907ee0bfc231402191da48bc891401796ee005c9d7874c802f1fec364800f004a333c00786a10ff61b4c3e48b77275e008c0778877083600945fa8f19004248eca6e842d1e8e005c280402181de2574010806d01ee1d9a012c0230f92003c3508b7706ae003415785fd0ece12c4207402380b61fec36993af0f922ddc364800f04de20ac05680c503062554011800d1061008e667830680430c04397883514f22f0c5d1401781921cea007c4c10d3e02840538017001e1f240108395004619ac35c81690866001c01386b90d3e4b4401284fd05ee13fc24381a50e9a48c42b0945d0611009602a869f0049009e02a869f06c6009609c816505ce30ca011c0170d0a028400780210d3e130427040218ff62ddc9d786c100a2381470e84c1107a0d8a00cd303109e176c61e8c4b1162315a007c68509821a7c0508017001e029c00c85e10c023cc40f04019974e2d82007c4c101421a140078cb5002e00642a4859f002e00642a5874d16ed006600786850d3e005c260925926ee078a007c017014e1a7c260866b0d82003c00c80210046358c23b4019802e13043608f3101be00646b182e52a2211da00cc01709821b0400780a1014e00640148f3100561ae433586bf0d3e016c2e993c1052635ac1358acb08ee11343ad810d113d006626086c126ee19ac34280190046520c7268b79015d008e35c866b0d3e032411780df00420b941748434804318142e740198d821fea007c6c109820efc1e0848d2906130400b86c126ee1afc02d83a3001e2c4c048808f1006037a007c4c1002e1b049bb83a329061ae400c9087098219ac050869f00b605a427e81630272003c0b240198982005c36093770d7a136c56584a1020e0a2c1488de4802f028434f84c10d0a00f400b80230116009440a8676802f00f400b8027275e0e542608bf70042048400c80a70d3e1a1401680591a06070418486bf10f6037a02cc4c1002e009c5fb93af072a0084090802d007a00643e480a701421a7c02d868500ba13f46f9893d07ee0eec1fa83f9265201640e28309280a222c3d7936304ce4784a83831320fa2a4a02ec019014e028434f9153004e4ebc01e8019014e028409d84f70d3e0c24a02949f26c632cc5e985fd2a0e041202cc165000e527c39d403d802e009c9d7839509822fdc010812101420d8c891813b007a00b41028058807b00645b84027802e00842608027091a0e1c0834027802e00843e4869f00b6130434286d30d8202d2010c7c901421a7c02d84c10d0a2b1c0518b771182516c36986c10736009c4c483cb0181006600b87c901421a7c02d84c10d0a00640108e05007a2b1c051945b0da6030201ec019014200847028025002e1f2434f84c10d0a38742a58171038a00f40b083810a2220a42ae89b6807b1304342869f004200640508e05004a005c70e817103864ebc2a588ab0f922ffc01e82fb09fe24e46fe833325d60eeca2e80bc807b1a14010869f002e1f240508bff0982006470280251c3a05c40e281c30a96029c09d819b128a1cec2fe805d077617bc06e8331007901763e4805c8043005c3e480a10d3e016c26086bf0d7a19ac35c86c1131205a424683872732041c003812117fa0ccc1988c2523ce1cec0b24019802e1f24050869f09821a141b183bd224604e400c866b0d7205a49fe8b79000e0434919873a8033005c260836302721f24050869f00b61a1465a8b09003200840b886f9070e1b4c05a4021802e)) (q (ReplayFast.packedGroup 6 0x3a6a8b800280cb024c0018079021603a42ea83c50cba19640328109195d042e2ea80110cba196436286830d0a541c43685cf1a9e056c184406580ca042c09f8d2c8217175432e86590213358c082c5cf2a2d01963418305026204fc03280110d0634c4693882f0e1e4c4437a80ff8b32541a032c0650baa197432c86610d06358c2e782fb0e5e22cc23f87ae80f3000ca8c80e8800703a436786d10d8a1a14366800307f6339475680790e86056408181431ab901e6074800307f62322001c0e9078a024c00886cf0da21b1436680ff020a38dc73a8e87006e0d9403c8743027e357407c8df700061c446f040f980221b4436681b705d206fc04cc55f03bd000e0088e3701ce3a1c367865d0cb21b4434186850b9e37dc10c80031d6a026470987a30ef20b5407c8811281e21b204cc47f046101e60088e3701ce1a146b18079025237dc0ac823f02de378407c87110ef21c6c709809904b23452082c683012617f49d480e900221b443628309020a079c1ae41058cbe0d8a07fccdf0d0a350c52f8cae81d3523c04080fb19ca03b407440fb8d061bda049c093004a390a054c68507ea1dd2012c05500221b4434286cd03be2e9c0f183a708aa0092049c1cb00221a0c0ef8e1b199600dc0548e530c0a17f41fd83c50b3239147278093218a378407bc70f26221bd2049c6cf0da21b143668d63028a024a077c21904ea07f46f040a98022386c11f86830d0a08944178ca70e221c6c077806515362a141c7852514f21d1c4b880a91a0103be3418ca70d0617945de8a3681db0fb41f18e7481d339c41f28eac81c700dc01a8dbe81ab05f404040d180ca0c12065c5cf2a0d02e60ea952a8023034400880d501c603a432c80ed02760b5406585990cba1a0c32f80ef25b6065c30283c501ee35ec6bf81a9042a064c05c87c31b2903de6a985ef03bd03be06880cb0d064692068c0e90cb203b406586cf0cba1b1434186851bda173c27b8577187e0374756401181d2196407680cb0d9e197436286830d0a00446f680d10b9d004607680cb0d9e1b14341868500220ef4068c4f70a5215dc61f8cde8023038c074865901da04ec065865d0d06197c96c92db051a065c30280d101e649340088d8e81a303a432e80cb25b20a3407180ed027204ec36786d10d0a337c6a18caf025252146cf80d1081503b607480e301aa032c32c866105ee0d3495f40e98196197c07485bd2236038c17686d101aa1b14174835a81d336ac34180e301d20ba4065865f06c61bda074c0cb01c60354367865d0da21b1434186850d9a394c000806501ca0abc65386f716ae0ef49f1811d012604a497b8bf1090a1ce438f801b1111039634181df18e9038e34183051b19037632e86830baa37b437b40d58d060c246c640d18cba196439c842481971a0c2fe80ca819f1b3c362952681971a0ca8380cb0d0618a408b8eb4819717943148eb50c4217943148eb52442032630e8c8e816b203c691408f8c421a3c42492c929a235943b48735103a06642d6863f0502023a040c081026a02d433e80c9163e0b4c58740c992c204d2060c583032102f62ce9146816b003405a40b7a7a605b205ac85b167a04d404a83108163038c12382aa815f05b414289e2815b27c47588aa68157274404040839b9e020c36f8fe0814f077c63940a38e1a268c0b640a19832293c04a8b22813b4f0c32a89ec81371a1492c81b1252a126a011c02308e9024601180b6811f008c938408d804612fa045c02328350226920820a8077442401d40879ee20e2c5f740858a72003417f40839b9e07ec122912880f31dcc0ac406d8bb214b42eb872e80bb2d244c980971571008e01186890046488402e88ef114501764198b9100450166094868529f9015e33e86248047008c044808700b221e402b806c80b30214044808700b222043a587450d6e4df43088315121d016602c805c80db008c02c8085010e21ac18a886e807b19fc3124023807a0164011808500da01e445b892d116901b601188b911fe0214043806c80f3253c04180870e56092a036c8c7248e073c447406b94fa04740b64023804625348e38085010e243c481815c80bb021404388ff1206231a02cc00d0079015e6028798807b237c3408089010e247c4a9402b9a66349c31c8d3c804f1a1461f8e4e80330cc44324005801e0c040028017001e362c00c8027026a48845724027802e4e0c1ab84ab007a439a00cc02b1f8e001400b90e5004e439c21d8019007b00f487183cf21d100f6873802d21c20f6c874402d86e24e02013c017004e438c52984aa804f001400b800f21d2219c78383d7024d006609a92211879001600b84c116ee2e8401680050a02006401e4005802e2ddca778ba10982003c0158acb005a001409e4019870a0f044ae872f0032009a002c0d905b2388c01e8811060e076c80290e721d63f1c84d800521c900f628083e709f900b6007802d03460c1c80290e9028241a2016c01715962e8493784c109ce2ddc22486d30f6253bc0158007001e016c0b385611582121c016911b12ba049c2108b930c0208bc1ea402d801e005c5bb94ef0fa500ae003882b001e00ac05680c5005a060c4aa402d801e0c1a015c00f060e2b2c0038017001e20ac015802d026a4884434402d935e29ac0788262805720aca77884d018a04f41194007800e) (q (ReplayFast.packedGroup 6 0x6e40f1805100aa077c11f93bd004a008c001868300de089410c8def19ee378c6928df7101a1c746f381450c7216dc757406f800600d49de80410372078c02a81df047e0094011868319b632fc6558cd100ca01e2020c035277a000c0dc81e300aa00bc0ef823f004a008c00886830082210c0378cdb1956334431d80798c7220346728ce90e3a16dc669406f8d9a1b3c23085990d0a19e40378def1cda09d40e383c500e603bc38a877d267a0aaa037c5990c7618e40378e751bc639dc25985b71cd101be2cc8ec30e1e1c44988871b0f3a203468a8d170b6e341a020c0111c5a331c67e8e2111ca3b0a01ac02500460044018803501ba38da01ac011006236d40118ddb0352331c01a80032a8e38b43418037004a166430283c50b861c3c98b81f92a6e16dc41b8e2480631a0c0118037004a166400180110da21b34020806f19b632fc31d86392a6a339467487610c0a00c42db93c5078a09bc03accd329f21e74497406f804a1a0c01180370082166400180110da21b34aa3806f1bde18ec31c8df71bf6181401885b7078a09bc6f385c30e1e4c44a16879d1bd624846f1406f804a1a0c0118037008200d42cc80032a6a4c5c3878de1078a315403786051d4a038c76188911ce901062cc8023000632ec6d78dc9096618ec31c8dc11ba216dc6e94037806e010465d82191b5d010610f80c2806f00446638db5042a376a018c0250b321a0c30283c5006217540118003002200dc6638db51bb6551c0c985c3101e1a343878901262e11ba01bc5d50b3218e401b8cbb1b5e374c25985b71b8100de0758683101e47f48c7827708d206640468cbf006a0242018c0230006004466d8def1c5a3724aa382191b7654d2012c0030d06541c2fe8ea5002238dc31c86291d69008e00180110da21a0c36681e9004617f4a838d0319ca38dc752802500623744133821f101e281450186390d1500c600886d10d9a06dc04c4025847e077c0088e371ba20904709402381da00c40018041006201d4037803701da000c012802280df000c34183c50c0a5532012c1df0b3200942dc8ea51d0e374410f9156804b1a0c2f9834103be166401286391ba6087c01a88371d1500967538e7d1b9209e410f803501ce1c3c38a93110efa53e40588e8f1242343a011c68300ea00dc0ef80ed00621664001806f0b72181401283c5004639f2037d54d081a0202012c0250b32197432c86830b9218141e286391d1639dc6e9879d00de039a03ac0ed0062000c2de85c51d4a18e475a403781da00c40018037008333942dc8ce90c72336a01bc0ed0062000c01b8e7d1d0e16e431c8e8a806f03b401885990006004436886cd006e16e4752954d01021034760826f1ba2248401a80e700823a6201bc23f01da1664001865d0cb21a0c2e48605078a01d401180791cee00dc3ce87bd278a1c6c38b880d01ce345c98e8dd280f318e407640238022551c3418ea71cda09e40118e4b060a0b941748e5d032a355a03ac0110da21b34760826f124201d46e48e8f006a246c07340758c72374c74e803501ce0106037942c806300440188cc7000638b41f580810baa166431a8e3b0b8a389420683eb00223b046da835108ce4e42018c5d50b32000c01886370c763a9c2e28e7d07b202042068ec1044a0044aa386d10d061b346e4803510823a3c4908d0f04de091c2f3880e8063000c31d8cda800703ec00180410baa103c1de80f6800700c43cb8e9301f600c466f80111c66000c6e6803507ea3a0402088450b3203da018c0111b0e000c02080fb07ea1a14018810100ea32dc049803500f222ec342948481270fd43428dc100f200cca428d2280f31a0c07f8844806301d465b8003008203ec1fa80e901f20f140088437093e115403c80311c4a36d41118eb8806301e411280931b8233cc0188e84812700d407387110e3615bc68388450b32166c3198d1680eb32dc07d83c50006004403a8437088211546e28e290126342a03ac0751242366203ac685020232dc001804101f60f1400886d10d061b341378075124625740828db519fa349c4ec805d0172047a082c00312ba1b3400886d104de1a0c082880f19e50416020822512ba1a0c5b1407580f200440b781051b8a38a468582210b864e3403a41058d9e1b44342837311c2062a07cc5d50cba196414b80f881f703ec02040f98d061724a8340f7aa2e0102074c0410baa197432c810481cf087c80940e39ba2004436886830d9a09bc054c95d101d01060208599000602a407183c501ce32ec6e88dc11b9a10040128dbf01ee00446da86831bc236bc0a18db9060a0ba46a340e7996e02a46ca80e301ce10046d540e7806a010405480e3078a1664008840f01d2388410f80e700e61c3c98893172a6a378c2dc83b51ced03a607480ed8022361a074c365006a0f142cc821f01ce01cc38793110765038e05480030d06020407180e90c0a3ab2074c003196e020400886d10d061a1436683e307ae39a4712839f08aa09bc683824709e1038e65d8dc107ae3732054c04101521a0ca8e40a999ca3ab41de86cf0da21b14366808101da02a402980e19a861d0a049c21f08f215ba03cc01101ce038467e4041aa7636aa012c0e319a2010465d4003804a000a032c011043a086c663400380061754049865d0cb201e4085806501d2173c6b180f91a35) (ReplayFast.packedGroup 6 0x34436401397ae045418d86ef00320d74416945d0a8e0c6c0c2819f0dde199c1b680730f1e004c6f44019905a517407886ef0a8e199c4758019007e1f7a0c3c395072e12aa08bc67d0599042e076810b022d060e2ea950728e21a640c18a330bd62eea0c1c5e30bae28c20bfc13701a105f61e283ae81030fcc040417b892202020bcc3cf010105c61e6808082d70f4c040416987ae02020b3c3df010105961f1808080e301c404041638be202020b0c50d0101056e24c808082b30f24040415787d202020a6c5050101051e2fb80808287146c2b041418a3610ca09fc51b258900262a08008827b14f400441398a76002209bc4c9001104d635c8008820f014c0834133801a333a098c67d1659019e17080bf01c24c0c0338105194e0302033c2e1017e03849818607194e18541588415033a16844298066825712942ba406381c204040728063017d049e2f48080824b385434341239592073c52141218252382c808411f82da0e8438688ac822f03b49f28984821f16f45e940bf92ba02fa053c95d014d01764ae805c821b2574397410b92ba3022084c95d15c104164ae8b48820725744bd410192ba2c7207fc95d161503ee4ae88ae81f325745f140f792ba2b3207ac95d149103be4ae8a7881db257455c40e992ba2822073c95d132503964ae8a2081c7257454240e192ba05740708095017d03864ae8aa08193188406440dd864e0cac58640d189d20022067c4690edd032e5798b6703022a5a061c389010102fe6018b6b018602fc5b58c911805030e37389ea817f300c5b582c1278604740038c7c81731a04a3540b58c4e102c04040b18c7249a2057d2ed0ffe160c3948d708007000c0d84099800611ea049c003093902460018e5e811b000c5d2407980062de203ac0030ed501ce00188d280df000c326406d80060842032c00306950156001950480a3000ca4340498006043a023c00304f9010e00194288083000c8be40398006070201bc00306e900d6001867680674d6c635402b80061a7ca4d8676804718e47b64011907e0202004c009001a0044015802316b100ae0118a17005650c4a68881c80570b84011c023005500c62898080805744945444009801248845ac8a89001217d4004931b26ea20ca013c495010100961c680808023004459240238d023f3404a8a3e8023294404a8c22801332145468b5c8007009401380030d9e1b4436286830d0a1b3432f8009003600441b1802a8023000c00480250cb2197caa4400980061974004802500460ffc32c868300221b342fe85d31cb61b4405d826f0be6010c4ae82e901c9008e01280270012000c36786d10d8a1a0c34286cd0036008c1fe93650057541c0704023801200443418023001222a40124023aa0e008a012c683291e1bdc001802510ce009c36786d10d8a1b3407040258102009c341802b004a523c37b8e7507b63a92015c0090102009c341948f26ca178474383cf1d49009e341802700561bdc756402ba91e009e0048eaf002238cc0018027080e18e4750402780123abc0088e330c6e3ab2011ceb51c6e18e4752400980061b34368800903be011c0f181b916d100260118d430012000c00886d10d061b346e6880f017609ba011c0030d9e1b44342801b0d9a0044368802704de002434180b4801300242a780230c32463c34180d08013002434280030d9e1b4405f40278176000a004c0030cb2197c01592f9006600ac0138685001200c401a8ea11b463bfc53e40358d0a135c6ce8a7c806300cc69b868518b9002601880091a8634b2019c6850251002600186590cbe0022018c003002238cc7508e71080a18ec756402b804e1a1400186590cbe020428b802b006239c4024877509f100c634285171d42368c1ee8a7d071a02ba015c02b0005009e36786c50aed008e01180271c9e00c472980030d061a1432f88f729ca040c1b1806c8063000c32c86850cbe0ffc27f88f702065392013c0230d06009a015c0f50071009600186852a49008e01186cf0d8a15f2011c0030cba19643418023080e0ff472980cb0006008c2038e5300020a5c06782b480471a0c30286830df900561ed80808007008c00180110d0600942cc8035006e00546638dff1bb6551c13d93170e1e00ac1e28c550c0a38da015c0110d0a170c0398db5005e00cc9d4812b1a4d00563418037006a00942cc80230006004436886cd0062077c9d4823f0abe00540d380412a8e00ac6f782752a664e5498b877b0e1e0aac1a08051078a31543028ea480570044aa386cd0da2077c2af81a7002a08fc9d485990d9e1b14342863b00aa01941a0806f00e600cc0958d250e8600ac25985b71a6101be3878715262e1df4a9982ab04e6375a032c0550d061b3400886d103be157c0d3801527521664028870f262e54cc18490c480ab1a0c1e28605050501463428073006604ac4854041806a1b3400886d10062077c2af81a704d61a0c01b80250b32008c0018cdb197e18ec31c953319ca33a43b086050b6e4f141e28074806f00d401280230006004436886830d9a00dc0ef826b0082014466d8cbf1996330c0328ce50c0a0f142cc8683060a0b540ff8761278a18e467485b700e9014610c8d7e808300440118037198e38cc0088685028a297c6934035802200d40dc81e300a201046638d27028a38ca020c041006a)))) (q (q (ReplayFast.packedGroup 6 0x283a047c00d165102260068c2e810f17e40074085801a0aca040c00d154d01ee00689f680f300345e540778e7a003a01cc039011101960068ad480c7003417f401f803e4414284805d801a0284015ca1502222d3a00fc16d00ba00ac50a801f1436009487a815c80570174015807100c6051c15380710c86207c41287330e324b4c5888161004a0202031cb4f02c23e4c031806513190176007805d05aa1bac2a98183129a01dc2b38a1c80ef003c029805d05aa1bac2a9818300560a9c3218073a2f22072033cc49001d019600785470dd6271a031c16f023604a482f402b801a017416a80a1099e00ac09489810236018c0b0905e80c7003c00686eb0aa62cac0c185668057017416a854700c6003402e80a105aa2ca40068a0f028e01c40b0802500ca020418e87c5154e1ffc0154065801a151c507806302c201c44a58f9280c7003c00686eb0aa615cc59581831855017600682ff21cd00ee006815f0075016600087b880af29f40b6806b02c235ba02ac0711dc9014e006805300aa2df400680a127721e9c3d2921318f6182c3228c6480ab29fc029c00d0142014c02b8095175628f2029c00d0142044450a404b971a1dc201fd1e3001d00c609f84cd24a900b604387028057058c6e540299db605ac823401f824e051c50d400d801a003a00cc00f003e0a9c0068019140236840158029286a2b3a014c549005100ae007800d12ea14dc05040298f92027c010c0711e25007e00c89570002003c0068537124900660078da1001a0a9415193eb1b6233240ad863b05ea17e452b8ad5094e296200bcf67237205c48df400f8002005c00780e8802f003c03340138c0e21243599297003d003e00c80e3148e03d2002c0250009001e26e82cf0ca60fc2002c1271815000e2af81b7124d000600780030dee003c0008067000a072c80180be8003003c00180010c0a023a002c00f000a008405f4005870a0014001800f06ae06340254005800a003c0008028800b001c00280170026185422983570055004e00284c1002622fa015c00f0006000405f802b0d39004e00b800508aa003c00380030002004c56587ed060a2d4c07b4013802e001422a8385001e001c0018001005a05243438012805b000c00b80070806001422a8385001e1524000847d08fe004c02d826f060a181450f806521be474c37091d6802702fc015925e800f003c003800301e1001600b80030956003c0008013000a00b437f8073241a03b2016c00f06ae0e14565811501f202fa009c0170006003c00084ab0fea01dc009402b8cfa187c08586f303aa05b4018856c804306740704017802e003c0018604802f003c00080208007000c00084c116ca003c00b810d017e541c2c0800f017e19f4054932080072b1c09e86c109822ddc00b87c9001e000404b869b2246000c22483050152038489f841901c9003e0078697000200ac4e48053007e00b2029c0010ff61b24042403f80021a5c4e4802b001a13042a48387007e0bfc03d80df0ea201542ff85b30b7a0164003833705662f4c51291ad227600c4386403f80021bac042402b8d2e0034000813313921b243fd83f702a1003e006800105fe1f72000c00f00021b242a5813d0056003439e85d5007e19f431287190d3a218c1a38979054a02b43ca8aa4807f0004015800d001e1b04260869f01360acc56a90af1b0a0412015c001001e1b0434f84c1013600042a4800f0a964c0c05f802b0296187c01f86bb02ea05cc08c805c805700042a4800f0a9600ac47d80b316ed00fe2a5800f007d00ae000800f0a9602fc015803f81ce00fc081402b801e02a4015403f83aa00fa015c0010a92003c2a580bf027a00ac076803f86a6045c08a80ee805702fc0158101023200fc9479340805705547dd88ad00b900060078063001a03ec00088d7117a245c45288e919622422000c0fb158e018c3fd810700a6003408a800f098200ac00087e303ca0ddc2c682b315aa18a406481c3227245840918217143500ae07d800f02122acc031800d165201e43758a1b05421fec8f187230d3e51c4563810700a61304159830b01fe00aa03cc0fb00c600340848b29001e2acc3fd8a1b25aa1eac3838ac7020e057458b80790f361f8c065412395aa218c92981228213003c563806301f61a04006811515aa0d4c082d39b10c503fe3f18ac50bfd00ae34f802a81f7130403187fb158e014c07d857f0002160c07f815c80031a7c2ea80010ea214c435e802b806a00ac1b8852081ff03ec3298ac7022a003c16787850d66160c3fd83851142165a07dc00f00c600343fd83850cfa182c3c687a710c60d1c8e788d080f3018c3fd84c10d3e03ec3e48395140e00d435e81350a721cf40a083f700f103ee3fd816d158e041c029869f09823804018835f006a0b1c290872d030e02dc56d91ca81f319f43f040f781521bdc302914481e302a40ef86f70c0a42fa031c00f158e02fc26080f1285e018a078c11501da4b3407b40ef870a2dda074c06301d9039608480ef020a060407c40a7828e009c3214097aa0e17f4047c305014d01ce07f83250dfd004e05f950700e6023c0868013062e019a047c0fb047e19f40868341011d01ce00980bf021a1604a8380a900e6420c79780ec80e702fc0748d8901c900fe95d817701ee025c07c4019812a02fa009ccff0026) (q (ReplayFast.packedGroup 6 0x37c0a940179c624e6a00acb99014100160b08004802348a424b80ac801f018c001400d854a0a9c4f8400b8176048c762400381d21b1c365800b001e00440df800d000604343718ebc801b002c00881bf021600fc0008085002e006400d814d003a008c00a8083001a045c8cb40238b7a17fa00ace15002a03e409f401d9cb6211c256813c8037002c0428011037e006c7ef87cf2939006e085800b00223e848e880852332006c03d861d0235006e04291990022006433f82a7267a27ca00cc001007e021408580a1003204bc39091988033000401f8a7d002e021408585d502b603bc087401781d21af4008800b017e039c0218137007e003c3fb8001129a06fc0858fa110924a3405185510996083c06d85c7028602148d7919b1b22046c0844011801e002c07486cb0d921af401f8001017e005c00c801b003a039c314809119f6082c3388675026e004408f808d006215449fa80bd030a0114825401d8036008c0ef801c804717fc085401d8036005c00580e90d961b2435e86c7021600fc00085b90b6a081400e90e7022612ac0a480151a8a0bb41758f8900ea023405280bd008a411200ec0850c8e05e48e18639232d006e00c800b01d21b2c363810b003a021c00d80ff1cb6049200eccfb0075006e07486c70d96357c00b800f0016006c086801d01a9006e00b8015000203a436387b9073e024c01f86870f9604b422a80288033002c07486cb0d8e0a24147801b0006006200dc03f002e03f400582970512031c07486c90d8e042c08988170e7602ec87380510c8d006600b80fd01d21b2c00582eb04020a5414b80db019a003c36486bd017e000400c803500de0104046813709a200c42e38f450a3e04a40a290448033005c957867101d21b2c005828f007e03f41758289040e024c36486bd000202fc0ef811f003202d401b94850072013c041818b126a401200cc001129a153c24792a2802f002c07486cb0d7a1b1c01f810b017e16f42838d030c52005c17684f705d613cc03684d10132024401a90e701b60a2447881470006047c07690ea802f002c085850712a9004614a809e801f002c07486bd0216035c008800f002e16f428380190205005e0078011017e370c60a400f818a035c005810b007e0004007820e8023031406b800b01d21af4085803f017e000409d8049001f082404385bd084611b403e80108017003c06c80d70016039c3188017021603a436386c9007e044c083864b21cd002e00780c50216005c40b80e90d8e1b2401f8113001602ac70a8c6e802f003c083810b007e005c043846d21ce008c0a340178036005c862401b801e036406b863121de00fc00086211522054454040198342255200bc00f01b2035c3188107169a18740ae80950191002e007810701b2031407486c7007e11b40a590e7002e385403f800b045e1a1a00bc0590269003e0858017005e101c873840507fe003c07486cb0d9200fc000801b017625240289199237246fc7f68019047e2d6a028d0e1200a438c7e384d701a500be007802f17a6072ca3f801701ce042c028803f0002015c02f8fb114f9017e00085090142056463c405782da14245a74051801e00bc000801728fe2534073810b0baa014407682430c1641dc3f9943716a1014608585d5007e262a017c01701ce00fc00081550002253408585d5005e000401f8a8f14fe3eb450d402f8b02182c2b38aef1016123c1c28451075602d200bc001024d005609e80168017077c000803f01d21b1c08586c90226439c0138e1518de02dc2ea85ff0b32002c25a805f002a44f2011c10b091e0504017815701f204cc2448022805f46fc2448646801f00fc07b810521ce03a4079814700020e1405f8101001e0bcc15e815b00ad003e0a38001073e10dc3dc80e90d7a02fc007805102120e940ad817b235a00bc7ae400f81d2000456c800f281103ce08680f281ef03dc000894d053a042c2ea841e82b3056473280ed8a9e15442b2813721ce0fec076415990ba1c6475840f781ce00fc00080f702ab2a4450e8fad150103de07b80e7000231e401f8c8902a3142487440f78002039c01f809502da2d4428480f705c2474208bc17902b205a4873919508063d2a087ce1917a9039e04380e680b3039c0a380f900b2043a055c0ab0956439a079c0f3083a385408b414ba8fe08bc25a4149817e31b49228500805f00bc3d04147828e00540ab8f5e828f46e40b38f66828305e40b58f66827f1ddc873413d827a3d840b291b2827b05640b48f5e826b00540ab81791ebe1e7c7b04133a1ce055c7a5412780a605848744029a1ce00a40ad806a81f3055c0bc8f60801f003c0a680f880172b440e380ab1fde468c8b6800b2291030e53981d513f502a60508025018602a2091c6c90d96006a006c00d1401037600680dc823700344ed400f878e003a08cc00d114d045e006826c821b0034629410b8ea2003a084c00d1449041e00693d0820b00342b5410385e2003a080c00d26c503fe006908481f7003443140f9801a29c207bc00d247903d6a38800e81e31ac400740ef801a4ffa076d265001d03a6689800e81cf14d400740e5801a2312071c531001d0386356800e81bf1bac00740cb8d32003a05fc697001d028600680a08167003452640ad801a2c82054c00d1825027e006833a813700345954097801a) (ReplayFast.packedGroup 5 0x12006c08f012e0a8c04080030bc616642ff868f0c4224dc67680dd00b60574310868f0486160415380e505460204154829f053a0034234808b278a003c008880b0b5602c41d4836902f9004631080af12861854056400f8b02207440f87ff0e6a02c464f400d80020284030863d015a207430a8942801300040018007142a175450d8009010e00946058001000e28540018009010e0582004ca1d00120004310868f15a24b22005c2e11041001e00080030016001c008800f0026003453f401380024d6c01289ac801f00045688087002607549ad8aaf1f5a1a3c310800f0e19004e0008a7f1f5a03c438640118002001c568800b0006004c04380330016030c00185d5023a00443108b2f00ca2082009c001000e2b4400680010006175400a8a6d004e2f52003c007002e003608e81610139001e0008ad10016000c2ea80870772001c00680170026193c347830f153a08ac4b640178002014a009c003010e0ee47d6811d029e003e095854f0ed100360008a7f1f5a03c4547400780022b442ea800d001e08fc008868f000e02cc539889514ee07349668d6510424b243b489b501d60c9c067400780262fcc01e88492786359454c86b70e024a5c32a800680232a5c0098a74801b0004006400f80020474006ca6d14fe0304541400b8002000c2ea800b142a286c098925f143a021c012400b8006175400090031f6229fa001c0010032000c08e80a10d023274000804b0141000e000805d00ce05b400185090012442c2f580310646023a004d473012d000e000801900ce05b40018053100a142468f812080070024001800115a2236404b40038012000c042800b010204648d485eb005d002e042800d002d0026000831d0032019c0b681150006003c0058f350eba007c00481370a9e0344223818a80170004033816d091e056c03b800b27ce104c016838517d200a450e400f8006004401a400380020064033800f01960454011802b01c6285400585eb00050046322806702da153c2a8800902fe000418e801900ce003c0b681151952062c05d84470006007c31d8010806b019c0b6856906fa1fc2016ca1b16ce3984047402b8002015a00ec0010059006600c80bf01ea007401a800102da14240154035803200748858035000228542f58b4e806b19fc7e68031941a17ac58b401d8002006405f80f502da003c05080970a1200c401a80e320c6002c52f9151003a01a201ac0970bd6023a018c00102da0c84050402f811e2acc1528001011e25349cd4019817e00bc00c80e2805f00047d6805280532d9c088809a804714240354003962a000a00ec2e90005006e07080028033))) (q (ReplayFast.packedGroup 3 0x3407185d50171003600d80028017001404a8008800b00240058005001e00345b3400f801e376400080130002002c5a78003003600442be81b3027200749b7401382da056c00f400f80220082002c0050b32002c0074011800600040058005169e0584043800f805a0c8c58b400b800a0a9c00185d50cfa002a006c08700050016000808f000a025c0508003001a0094043809b00e6328a006c08f0006001404b800d010e026c3a78df5194500360478003003617540028097001a20740538643015a123c0ad804c801b000400185d501421ffc3ed85910ca2058400084d901410016000808f001a026c0508003010e) (q (ReplayFast.packedGroup 2 0x2c04480a1000a0474001808700120584038800d002202a41cf8e011ef9003600080a10016022404381610012001408e800d1c024042006c001001a01c40508161000a04741af80550252297c02380fb1e49002e000800f0142002c002811d0d0234fc03c4011800202a41cf9058801f001400480bf0c42) (ReplayFast.packedGroup 0 0x12000c64e80011299000e00280070006025400240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36023 : (runProg 6 (evenMask 217) (s36023,get4 s36023 0) p36023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36023 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R (R Z7070 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z954,(R Z5066 u84 84),(R Z7843 u108 108),Z954⟩,⟨Z1856,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1856,Z1856⟩,⟨(R (R Z2716 u84 84) u114 114),Z6452,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z194,(R Z4123 u84 84),Z7226,Z194⟩,⟨(R u7 Z1146 7),(R Z5152 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6638 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4380 u93 93),(R (R Z7474 u16 16) u80 80),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6062 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3328,(R (R Z6779 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z699 u80 80),(R Z4939 u90 90),Z7632,(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5426 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z6862,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7086,(R u65 Z28 65)⟩,⟨Z983,(R (R Z5086 u84 84) u90 90),Z983,Z983⟩,⟨Z1894,Z5625,Z1894,Z1894⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6502,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z287,(R (R Z4166 u84 84) u114 114),(R (R Z7300 u16 16) u80 80),Z287⟩,⟨Z1193,(R (R Z5188 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2058,Z5918,Z2058,Z2058⟩,⟨Z3071,(R Z6674 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4532 u114 114),(R Z7502 u28 28),Z473⟩,⟨Z1554,(R Z5341 u90 90),Z1554,Z1554⟩,⟨Z2313,(R (R Z6112 u16 16) u80 80),Z2313,Z2313⟩,⟨Z3378,Z6797,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),(R Z4966 u93 93),Z7702,(R u71 Z748 71)⟩,⟨Z1760,(R Z5460 u117 117),Z1760,Z1760⟩,⟨Z2626,(R (R (R Z6333 u16 16) u80 80) u108 108),Z2626,Z2626⟩,⟨Z3610,Z6887,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,Z7123,(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5108 u84 84) u93 93),Z1077,Z1077⟩,⟨Z1951,(R Z5666 u114 114),Z1951,Z1951⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6536 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4256 u90 90),(R (R Z7410 u16 16) u80 80),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5218 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5980,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3198 126),Z6719,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4660 u117 117),(R (R Z7527 u28 28) u108 108),(R u12 Z550 12)⟩,⟨Z1606,(R Z5366 u90 90),Z1606,Z1606⟩,⟨(R u126 Z2384 126),Z6172,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z4992,(R Z7752 u28 28),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R Z5499 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6374,Z2655,Z2655⟩,⟨Z3649,(R (R Z6933 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4051 u84 84),Z7165,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R Z5130 u84 84),Z1119,Z1119⟩,⟨Z1976,(R Z5732 u114 114),Z1976,Z1976⟩,⟨(R u121 Z2953 121),(R Z6588 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4313 u93 93),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u7 Z335 7)⟩,⟨Z1368,Z5266,Z1368,Z1368⟩,⟨Z2171,(R Z6016 u108 108),Z2171,Z2171⟩,⟨(R u63 Z3231 63),Z6741,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z629,(R Z4909 u84 84),Z7587,Z629⟩,⟨(R Z1658 u80 80),(R Z5398 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2451 u127 127),(R (R Z6236 u16 16) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3506,(R Z6841 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z5034,Z7800,(R (R Z913 u84 84) u114 114)⟩,⟨Z1832,(R (R Z5538 u93 93) u117 117),Z1832,Z1832⟩,⟨(R u56 Z2672 56),Z6416,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3715,(R Z6982 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R (R Z7074 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u108 108),Z5588,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2735,Z6468,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4130 u84 84),Z7266,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5166 u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z5838 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6648,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4400 u93 93) u114 114),(R (R (R Z7483 u16 16) u80 80) u108 108),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2255 12),Z6076,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3337,(R (R Z6784 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z703,(R Z4944 u90 90),(R Z7639 u108 108),Z703⟩,⟨Z1723,Z5435,Z1723,Z1723⟩,⟨(R u121 Z2547 121),(R (R Z6308 u16 16) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,Z6866,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R Z7091 u108 108),(R u65 Z32 65)⟩,⟨(R Z996 u28 28),(R Z5091 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1902,(R Z5632 u114 114),Z1902,Z1902⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6510,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z293,(R Z4172 u84 84),Z7309,Z293⟩,⟨(R u56 Z1201 56),(R Z5196 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2074,Z5950,Z2074,Z2074⟩,⟨(R (R Z3097 u28 28) u64 64),Z6688,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4562,(R Z7512 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u63 Z1566 63),(R (R Z5346 u90 90) u114 114),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2323,(R Z6130 u28 28),Z2323,Z2323⟩,⟨Z3385,Z6805,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4972 u93 93),(R Z7728 u108 108),(R u1 Z814 1)⟩,⟨(R Z1764 u114 114),(R Z5467 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2633,(R (R Z6340 u16 16) u80 80),Z2633,Z2633⟩,⟨Z3616,Z6895,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R Z7133 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5113 u84 84) u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1955,(R Z5683 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2937 57),(R Z6548 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4264 u90 90),(R (R Z7417 u16 16) u80 80),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5229 u93 93) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5988,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),Z6724,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z4680 u114 114) u117 117),Z7541,(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1633,(R Z5371 u90 90),Z1633,Z1633⟩,⟨(R u126 Z2391 126),Z6180,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,(R Z6825 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z859,Z5002,(R Z7757 u28 28),Z859⟩,⟨Z1820,(R Z5514 u93 93),Z1820,Z1820⟩,⟨Z2660,Z6382,Z2660,Z2660⟩,⟨Z3658,(R (R Z6937 u16 16) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u93 93),(R (R (R Z7192 u16 16) u28 28) u80 80),Z141⟩,⟨Z1125,(R (R Z5134 u84 84) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1986 7),(R Z5741 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6602,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4332,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),(R u7 Z341 7)⟩,⟨Z1375,Z5272,Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z6026,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6747,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4914 u84 84),(R Z7595 u28 28),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6252,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3519,(R Z6845 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z917,(R Z5042 u114 114),(R Z7808 u108 108),Z917⟩,⟨Z1836,(R Z5546 u93 93),Z1836,Z1836⟩,⟨(R u56 Z2678 56),Z6424,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3737,(R Z6995 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R (R (R Z7078 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5076 u84 84) u90 90),Z969,Z969⟩,⟨(R Z1869 u108 108),Z5596,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6484,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4140 u84 84),Z7275,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5173 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),(R Z5855 u114 114),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6656,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4408 u93 93) u117 117),(R (R Z7488 u16 16) u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5330 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,Z6084,Z2259,Z2259⟩,⟨Z3352,(R (R Z6788 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4948 u90 90) u117 117),Z7659,(R u7 Z719 7)⟩,⟨Z1734,(R Z5439 u117 117),Z1734,Z1734⟩,⟨(R Z2581 u54 54),(R (R Z6316 u16 16) u80 80),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3579,(R Z6870 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7099,(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5096 u84 84) u114 114),Z1046,Z1046⟩,⟨(R Z1921 u117 117),(R (R Z5639 u114 114) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6517 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z4182 u84 84),(R (R (R Z7401 u16 16) u28 28) u80 80),Z297⟩,⟨(R Z1229 u84 84),(R Z5201 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),Z5960,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,(R Z6700 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z493,(R Z4628 u114 114),Z7516,Z493⟩,⟨Z1584,(R Z5352 u90 90),Z1584,Z1584⟩,⟨Z2342,Z6142,Z2342,Z2342⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z827 1),Z4979,(R Z7739 u28 28),(R u1 Z827 1)⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨Z2640,Z6352,Z2640,Z2640⟩,⟨Z3620,Z6906,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R Z7141 u108 108),(R u65 Z69 65)⟩,⟨Z1103,(R Z5119 u84 84),Z1103,Z1103⟩,⟨Z1961,(R Z5696 u114 114),Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R Z6560 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4276 u90 90),(R (R Z7421 u16 16) u80 80),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),Z5237,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2128 121),Z5998,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R (R Z6733 u16 16) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z605,Z4704,(R Z7562 u108 108),Z605⟩,⟨Z1641,(R Z5377 u90 90),Z1641,Z1641⟩,⟨(R u63 Z2404 63),Z6200,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3488,Z6832,Z3488,Z3488⟩⟩,⟨⟨Z877,Z5013,(R (R Z7765 u28 28) u108 108),Z877⟩,⟨Z1824,(R Z5519 u93 93),Z1824,Z1824⟩,⟨Z2664,Z6394,Z2664,Z2664⟩,⟨Z3670,(R (R Z6941 u16 16) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4082,(R (R (R Z7198 u16 16) u80 80) u108 108),(R u12 Z161 12)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5766,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6614 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4346 u114 114),(R (R (R Z7457 u16 16) u80 80) u108 108),(R u71 Z364 71)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R (R Z6044 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6756,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z657,(R Z4919 u84 84),Z7612,Z657⟩,⟨(R u65 Z1689 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2488,Z6268,Z2488,Z2488⟩,⟨Z3528,Z6850,Z3528,Z3528⟩⟩,⟨⟨Z924,(R (R Z5057 u84 84) u90 90),Z7821,Z924⟩,⟨Z1841,(R (R Z5560 u93 93) u114 114),Z1841,Z1841⟩,⟨Z2682,Z6432,Z2682,Z2682⟩,⟨Z3758,(R Z7012 u108 108),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z7082,(R u65 Z24 65)⟩,⟨Z976,(R (R Z5081 u84 84) u90 90),Z976,Z976⟩,⟨Z1879,(R Z5611 u114 114),Z1879,Z1879⟩,⟨Z2825,(R Z6493 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4150 u84 84),(R (R Z7295 u16 16) u80 80),Z268⟩,⟨(R u71 Z1175 71),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2047 56),Z5886,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3048 121),Z6666,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4452,(R Z7497 u108 108),(R u12 Z452 12)⟩,⟨(R u126 Z1541 126),(R (R Z5335 u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2263 u43 43),Z6100,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3372,Z6793,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R (R Z7693 u28 28) u108 108),(R u7 Z725 7)⟩,⟨Z1749,Z5452,Z1749,Z1749⟩,⟨Z2613,(R (R Z6326 u16 16) u80 80),Z2613,Z2613⟩,⟨Z3594,(R Z6879 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7104,(R u1 Z41 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5102 u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1925,Z5653,Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z6528,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4203,(R (R Z7406 u16 16) u80 80),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R (R Z5972 u16 16) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6714,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4644,Z7521,(R u107 Z535 107)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5357 u90 90) u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2347,Z6162,Z2347,Z2347⟩,⟨Z3434,Z6813,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z843 65),(R Z4985 u114 114),(R (R Z7744 u28 28) u108 108),(R u65 Z843 65)⟩,⟨(R u107 Z1793 107),Z5492,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2646,(R Z6362 u28 28),Z2646,Z2646⟩,⟨Z3641,(R Z6913 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7148 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5123 u84 84) u117 117),Z1108,Z1108⟩,⟨Z1969,Z5710,Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6576,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R (R Z7437 u16 16) u80 80),(R u71 Z331 71)⟩,⟨Z1359,Z5245,Z1359,Z1359⟩,⟨(R Z2157 u46 46),Z6008,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3210 126),Z6737,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z620,(R (R Z4905 u84 84) u90 90),Z7581,Z620⟩,⟨Z1654,(R (R Z5391 u90 90) u114 114),Z1654,Z1654⟩,⟨(R u107 Z2432 107),Z6216,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,Z6837,Z3500,Z3500⟩⟩,⟨⟨Z885,Z5019,Z7780,Z885⟩,⟨Z1828,(R (R Z5526 u93 93) u114 114),Z1828,Z1828⟩,⟨Z2668,Z6404,Z2668,Z2668⟩,⟨Z3707,(R Z6955 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4107 u117 117),Z7204,(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5146 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5774 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨Z387,(R Z4354 u117 117),(R (R (R Z7464 u16 16) u80 80) u108 108),Z387⟩,⟨Z1392,(R (R Z5313 u90 90) u93 93),Z1392,Z1392⟩,⟨(R (R u107 Z2236 107) u108 108),Z6052,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3322,(R (R Z6764 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4931 u114 114),Z7622,Z683⟩,⟨(R u65 Z1698 65),(R Z5421 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u80 80),Z6292,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,Z6857,Z3546,Z3546⟩⟩,⟨⟨Z940,(R Z5061 u84 84),Z7825,Z940⟩,⟨Z1848,(R (R Z5566 u93 93) u114 114),Z1848,Z1848⟩,⟨Z2700,Z6444,Z2700,Z2700⟩,⟨Z3762,(R (R Z7053 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,(R (R Z7071 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z956,(R (R Z5067 u84 84) u114 114),(R Z7844 u108 108),Z956⟩,⟨Z1857,(R (R Z5575 u93 93) u114 114),Z1857,Z1857⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),Z7227,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R (R Z5824 u114 114) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6640 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u93 93),(R (R (R Z7475 u16 16) u80 80) u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5320 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2241 107),Z6068,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3331,(R (R Z6780 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z700 u80 80),(R Z4940 u90 90),(R Z7633 u28 28),(R Z700 u80 80)⟩,⟨Z1706,(R (R Z5427 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u57 Z2512 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,Z6863,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7087,(R u65 Z29 65)⟩,⟨Z986,(R (R Z5088 u84 84) u93 93),Z986,Z986⟩,⟨Z1895,(R Z5626 u114 114),Z1895,Z1895⟩,⟨(R u63 Z2836 63),Z6504,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z289,(R (R Z4167 u84 84) u114 114),(R (R Z7301 u16 16) u80 80),Z289⟩,⟨(R u56 Z1195 56),(R Z5193 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2061,Z5926,Z2061,Z2061⟩,⟨(R Z3092 u64 64),Z6680,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z484,Z4536,Z7504,Z484⟩,⟨(R u63 Z1557 63),(R Z5342 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z6799,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),(R Z4968 u93 93),Z7707,(R u71 Z749 71)⟩,⟨(R Z1761 u114 114),Z5462,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2629,(R (R (R Z6334 u16 16) u80 80) u108 108),Z2629,Z2629⟩,⟨Z3613,Z6889,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R Z7124 u108 108),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5109 u84 84) u93 93) u114 114),Z1079,Z1079⟩,⟨Z1952,Z5670,Z1952,Z1952⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6538 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4260 u90 90) u93 93),(R (R Z7412 u16 16) u80 80),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),Z5220,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),Z5982,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z6720,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4666,(R Z7528 u28 28),(R u12 Z555 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5367 u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),(R (R Z6174 u16 16) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,Z6818,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z853 65),Z4995,(R Z7753 u28 28),(R u65 Z853 65)⟩,⟨Z1814,(R Z5509 u93 93),Z1814,Z1814⟩,⟨Z2656,Z6376,Z2656,Z2656⟩,⟨Z3651,(R (R Z6934 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4052 u84 84),(R Z7168 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5131 u84 84),Z1121,Z1121⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6592,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4316 u93 93),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u7 Z337 7)⟩,⟨Z1370,Z5269,Z1370,Z1370⟩,⟨Z2180,Z6020,Z2180,Z2180⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6743,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R Z4910 u84 84),(R Z7588 u28 28),Z632⟩,⟨Z1659,(R (R Z5399 u90 90) u117 117),Z1659,Z1659⟩,⟨Z2454,Z6240,Z2454,Z2454⟩,⟨Z3509,(R Z6842 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5036 u114 114),Z7801,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1833,(R Z5540 u93 93),Z1833,Z1833⟩,⟨(R u56 Z2673 56),Z6418,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3725,Z6987,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R (R Z7075 u16 16) u80 80),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5073 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1866 u108 108),Z5590,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2738,Z6472,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u84 84) u93 93),Z7267,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R (R Z5839 u114 114) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6650,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4404 u93 93),(R (R (R Z7484 u16 16) u80 80) u108 108),(R u65 Z424 65)⟩,⟨Z1459,(R Z5325 u90 90),Z1459,Z1459⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨Z3339,(R (R Z6785 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z704 u80 80),(R Z4945 u90 90),(R (R Z7648 u28 28) u108 108),(R Z704 u80 80)⟩,⟨Z1724,Z5436,Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R (R Z6309 u16 16) u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,Z6867,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,Z7092,(R u65 Z33 65)⟩,⟨Z1023,(R Z5092 u84 84),Z1023,Z1023⟩,⟨(R Z1918 u117 117),Z5633,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6512,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4174 u84 84) u117 117),(R Z7328 u108 108),Z294⟩,⟨Z1203,(R Z5197 u90 90),Z1203,Z1203⟩,⟨(R Z2077 u120 120),Z5954,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3106,(R Z6692 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4570,Z7513,(R (R Z490 u76 76) u90 90)⟩,⟨(R u63 Z1569 63),(R Z5347 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2325,(R Z6132 u28 28),Z2325,Z2325⟩,⟨Z3386,Z6806,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4973 u93 93) u114 114),Z7732,(R u1 Z817 1)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨Z2634,(R (R Z6342 u16 16) u80 80),Z2634,Z2634⟩,⟨Z3617,Z6896,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R Z7134 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5115 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,Z5685,Z1956,Z1956⟩,⟨(R u57 Z2939 57),(R Z6550 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4266 u90 90),(R (R Z7418 u16 16) u80 80),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5231 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z6725,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4688 u114 114),(R Z7553 u108 108),Z599⟩,⟨Z1634,(R Z5374 u90 90),Z1634,Z1634⟩,⟨(R u126 Z2393 126),Z6188,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,(R Z6829 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z864,(R Z5006 u114 114),(R (R Z7759 u28 28) u108 108),Z864⟩,⟨Z1821,(R (R Z5515 u93 93) u114 114),Z1821,Z1821⟩,⟨Z2661,Z6384,Z2661,Z2661⟩,⟨Z3663,(R (R Z6938 u16 16) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4067 u93 93),(R (R Z7193 u16 16) u80 80),(R u12 Z155 12)⟩,⟨Z1126,(R Z5136 u84 84),Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6604,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R (R (R Z7450 u16 16) u28 28) u80 80),(R u7 Z344 7)⟩,⟨Z1381,Z5275,Z1381,Z1381⟩,⟨Z2187,Z6028,Z2187,Z2187⟩,⟨(R u126 Z3302 126),Z6748,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4915 u84 84) u114 114),(R Z7596 u28 28),(R Z650 u93 93)⟩,⟨(R u1 Z1674 1),(R (R Z5406 u90 90) u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6256 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3521,(R Z6846 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z919,(R Z5045 u114 114),Z7810,Z919⟩,⟨Z1837,(R (R Z5547 u93 93) u117 117),Z1837,Z1837⟩,⟨(R u56 Z2679 56),Z6426,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3738,(R Z6996 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R (R Z7079 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5077 u84 84) u90 90),Z971,Z971⟩,⟨(R Z1870 u108 108),(R Z5602 u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6486,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z247,(R Z4142 u84 84),Z7278,Z247⟩,⟨(R u71 Z1171 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R (R Z5858 u114 114) u117 117),Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z6658 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),Z7490,(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5332 u90 90) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z6092,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3353,(R (R (R Z6789 u16 16) u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4950 u90 90),(R Z7678 u108 108),(R u7 Z720 7)⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨(R Z2582 u54 54),(R (R Z6320 u16 16) u80 80),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3589,(R Z6874 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,Z7100,(R u1 Z37 1)⟩,⟨Z1047,(R Z5097 u84 84),Z1047,Z1047⟩,⟨(R Z1922 u117 117),(R Z5641 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6518 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z298,(R Z4184 u84 84),(R (R Z7402 u16 16) u80 80),Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5202 u90 90) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5964,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3120 u108 108),Z6708,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z499 12),Z4632,Z7517,(R u12 Z499 12)⟩,⟨Z1585,(R Z5353 u90 90),Z1585,Z1585⟩,⟨Z2344,Z6150,Z2344,Z2344⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z828 1),Z4981,(R Z7741 u28 28),(R u1 Z828 1)⟩,⟨(R Z1789 u43 43),(R Z5488 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2642,Z6356,Z2642,Z2642⟩,⟨Z3632,Z6909,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7145,(R u65 Z70 65)⟩,⟨Z1104,(R Z5120 u84 84),Z1104,Z1104⟩,⟨Z1962,(R Z5698 u117 117),Z1962,Z1962⟩,⟨(R u57 Z2946 57),(R Z6562 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4282 u90 90),(R (R Z7422 u16 16) u80 80),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5240,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,Z6002,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z6734,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z606,(R Z4715 u117 117),(R Z7563 u108 108),Z606⟩,⟨Z1643,(R (R Z5378 u90 90) u117 117),Z1643,Z1643⟩,⟨(R u63 Z2415 63),Z6208,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3489,Z6834,Z3489,Z3489⟩⟩,⟨⟨Z879,Z5014,(R Z7766 u28 28),Z879⟩,⟨Z1825,(R Z5522 u93 93),Z1825,Z1825⟩,⟨Z2665,Z6398,Z2665,Z2665⟩,⟨Z3689,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z164,Z4084,(R (R Z7199 u16 16) u80 80),Z164⟩,⟨(R u7 Z1132 7),(R (R Z5142 u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5768 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4348 u114 114),(R (R Z7459 u16 16) u80 80),(R u71 Z366 71)⟩,⟨Z1389,(R Z5298 u114 114),Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z6046,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4921 u90 90),(R Z7614 u108 108),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5418 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),Z6272,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3531,Z6854,Z3531,Z3531⟩⟩,⟨⟨Z926,(R Z5058 u84 84),Z7822,Z926⟩,⟨Z1844,(R Z5561 u93 93),Z1844,Z1844⟩,⟨(R u56 Z2683 56),(R Z6436 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3759,(R (R Z7038 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7083,(R u65 Z25 65)⟩,⟨Z977,(R (R (R Z5082 u84 84) u90 90) u114 114),Z977,Z977⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨(R u56 Z2826 56),(R Z6494 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z269,(R Z4151 u84 84),(R (R (R Z7297 u16 16) u28 28) u80 80),Z269⟩,⟨Z1177,(R (R Z5181 u84 84) u114 114),Z1177,Z1177⟩,⟨Z2048,(R (R Z5894 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6668,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4490 u114 114),Z7499,(R u12 Z453 12)⟩,⟨(R u126 Z1542 126),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z6102,Z2295,Z2295⟩,⟨Z3373,Z6794,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4960 u114 114),(R Z7694 u28 28),(R u71 Z742 71)⟩,⟨Z1753,Z5457,Z1753,Z1753⟩,⟨Z2619,(R (R Z6328 u16 16) u80 80),Z2619,Z2619⟩,⟨Z3595,(R Z6880 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7107,(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5103 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1928,Z5656,Z1928,Z1928⟩,⟨(R u56 Z2897 56),Z6530,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z311 7),Z4208,(R (R (R Z7407 u16 16) u80 80) u108 108),(R u7 Z311 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5208 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z5974,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6716 u16 16) u80 80),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4650 u114 114),(R Z7522 u28 28),(R u107 Z538 107)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5359 u90 90) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6164,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z6814 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z845 65),Z4986,(R Z7746 u28 28),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),(R Z5494 u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2647,(R Z6364 u28 28),Z2647,Z2647⟩,⟨Z3642,Z6918,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,Z7153,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5125 u84 84),Z1114,Z1114⟩,⟨Z1971,(R Z5711 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4296 u90 90),(R (R Z7439 u16 16) u80 80),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5248,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u46 46),Z6010,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3228 63),(R Z6738 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z621,(R Z4906 u84 84),(R Z7584 u108 108),Z621⟩,⟨(R Z1655 u80 80),(R (R Z5393 u90 90) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2434 107),Z6224,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3501,Z6838,Z3501,Z3501⟩⟩,⟨⟨Z887,Z5029,(R Z7783 u108 108),Z887⟩,⟨Z1829,(R Z5530 u93 93),Z1829,Z1829⟩,⟨Z2669,Z6406,Z2669,Z2669⟩,⟨Z3708,(R Z6967 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4114,(R Z7205 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5149 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R (R Z5775 u114 114) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6632,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4356 u117 117),(R (R Z7465 u16 16) u80 80),(R u1 Z392 1)⟩,⟨Z1393,(R Z5314 u90 90),Z1393,Z1393⟩,⟨(R (R u107 Z2237 107) u108 108),Z6056,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3323,Z6765,Z3323,Z3323⟩⟩,⟨⟨Z685,Z4935,(R Z7623 u108 108),Z685⟩,⟨(R u65 Z1700 65),(R Z5423 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6294 u16 16) u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3547,Z6858,Z3547,Z3547⟩⟩,⟨⟨Z941,(R Z5062 u84 84),(R Z7827 u108 108),Z941⟩,⟨Z1850,(R Z5567 u93 93),Z1850,Z1850⟩,⟨(R (R Z2713 u114 114) u120 120),Z6446,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3763,(R Z7064 u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3782,(R (R (R Z7072 u16 16) u28 28) u80 80),(R u1 Z7 1)⟩,⟨Z958,(R Z5068 u84 84),Z7848,Z958⟩,⟨Z1860,(R (R Z5577 u93 93) u117 117),Z1860,Z1860⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6460,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4126 u84 84) u90 90),Z7241,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5826 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4392 u93 93),(R (R (R Z7479 u16 16) u80 80) u108 108),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5321 u90 90) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2253,Z6072,Z2253,Z2253⟩,⟨Z3333,(R (R Z6782 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z701 u80 80),(R Z4941 u90 90),Z7635,(R Z701 u80 80)⟩,⟨Z1712,(R Z5429 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2515 57),(R (R Z6305 u16 16) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3568,Z6864,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z7088,(R u65 Z30 65)⟩,⟨Z989,(R Z5089 u84 84),Z989,Z989⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨(R u63 Z2839 63),Z6506,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z291,(R (R Z4168 u84 84) u114 114),(R (R Z7302 u16 16) u80 80),Z291⟩,⟨(R u56 Z1197 56),(R (R Z5194 u90 90) u93 93),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2067,Z5930,Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),Z6682,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4548,Z7507,(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1560 63),(R Z5344 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6118,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,(R Z6802 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4969 u93 93),(R Z7708 u108 108),(R u71 Z751 71)⟩,⟨(R Z1762 u114 114),Z5465,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2631,(R (R (R Z6336 u16 16) u80 80) u108 108),Z2631,Z2631⟩,⟨Z3614,Z6890,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R Z7128 u28 28),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5110 u84 84) u93 93),Z1082,Z1082⟩,⟨Z1953,Z5680,Z1953,Z1953⟩,⟨(R u57 Z2933 57),(R Z6542 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4261 u90 90),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5223 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5984,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z6722,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u12 Z561 12),Z4668,(R Z7529 u28 28),(R u12 Z561 12)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5368 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R (R Z6176 u16 16) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6820,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R Z4996 u114 114),(R Z7754 u28 28),(R u65 Z854 65)⟩,⟨Z1818,(R Z5511 u93 93),Z1818,Z1818⟩,⟨Z2658,Z6378,Z2658,Z2658⟩,⟨Z3653,(R (R Z6935 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u90 90),(R Z7169 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,(R (R Z5132 u84 84) u114 114),Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z5738 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6596,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4328,(R (R (R Z7447 u16 16) u28 28) u80 80),(R u7 Z338 7)⟩,⟨Z1372,Z5270,Z1372,Z1372⟩,⟨(R Z2183 u108 108),Z6022,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6744 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4911 u84 84),(R Z7590 u28 28),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6244,Z2459,Z2459⟩,⟨Z3512,(R Z6843 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5037,Z7802,(R (R Z915 u90 90) u114 114)⟩,⟨Z1834,(R Z5544 u93 93),Z1834,Z1834⟩,⟨Z2675,Z6420,Z2675,Z2675⟩,⟨Z3733,(R Z6988 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R (R Z7076 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1867,Z5591,Z1867,Z1867⟩,⟨(R (R Z2740 u54 54) u61 61),Z6476,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4138 u84 84),Z7273,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5170 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2024,(R Z5841 u114 114),Z2024,Z2024⟩,⟨(R u57 Z3022 57),Z6652,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4406 u93 93) u117 117),(R (R (R Z7485 u16 16) u80 80) u108 108),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5327 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u12 Z2257 12),Z6080,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3341,(R (R Z6786 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4946 u90 90) u114 114),(R Z7649 u28 28),Z705⟩,⟨Z1726,(R Z5437 u114 114),Z1726,Z1726⟩,⟨(R (R Z2556 u114 114) u117 117),(R (R (R Z6310 u16 16) u28 28) u80 80),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3574,Z6868,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z7096,(R u65 Z34 65)⟩,⟨Z1032,(R Z5094 u84 84),Z1032,Z1032⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨(R (R Z2874 u117 117) u120 120),Z6514,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z295,(R (R Z4176 u84 84) u117 117),(R (R Z7398 u16 16) u80 80),Z295⟩,⟨Z1210,(R Z5198 u90 90),Z1210,Z1210⟩,⟨Z2078,Z5956,Z2078,Z2078⟩,⟨Z3115,(R Z6694 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z491 u90 90),Z4582,Z7514,(R Z491 u90 90)⟩,⟨(R u63 Z1571 63),(R (R Z5348 u90 90) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2332,Z6138,Z2332,Z2332⟩,⟨Z3388,Z6807,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4975 u93 93) u117 117),(R (R Z7737 u28 28) u108 108),(R u1 Z823 1)⟩,⟨Z1771,Z5483,Z1771,Z1771⟩,⟨Z2635,(R (R Z6348 u16 16) u80 80),Z2635,Z2635⟩,⟨Z3618,Z6903,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R Z7135 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5116 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R Z5687 u114 114),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z6552 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4268 u90 90),(R (R (R Z7419 u16 16) u80 80) u108 108),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5233 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5992 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),Z6726,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z602,(R Z4696 u117 117),(R Z7557 u108 108),Z602⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨(R u126 Z2394 126),Z6192,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z6830,Z3456,Z3456⟩⟩,⟨⟨Z873,Z5007,(R Z7761 u28 28),Z873⟩,⟨Z1822,(R Z5516 u93 93),Z1822,Z1822⟩,⟨Z2662,(R Z6386 u108 108),Z2662,Z2662⟩,⟨Z3665,(R (R Z6939 u16 16) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4068 u93 93),(R (R Z7194 u16 16) u80 80),(R u12 Z158 12)⟩,⟨Z1127,(R Z5138 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z5761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6610,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4342,(R (R (R Z7451 u16 16) u28 28) u80 80),(R u71 Z361 71)⟩,⟨Z1384,(R Z5288 u117 117),Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z6036,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3303 126),(R (R Z6749 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4916 u84 84),Z7607,(R Z651 u93 93)⟩,⟨(R u1 Z1677 1),(R (R Z5408 u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6260,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3522,(R Z6847 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z921,(R Z5047 u117 117),(R Z7812 u108 108),Z921⟩,⟨Z1838,(R Z5549 u93 93),Z1838,Z1838⟩,⟨Z2680,Z6428,Z2680,Z2680⟩,⟨Z3739,(R (R Z6997 u28 28) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R (R Z7080 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5078 u84 84) u90 90),Z973,Z973⟩,⟨Z1871,Z5609,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6488,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z259,(R Z4145 u84 84),(R (R Z7293 u16 16) u80 80),Z259⟩,⟨(R u71 Z1172 71),(R Z5176 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2042 56),(R Z5864 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3046 121),(R Z6660 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),(R Z7491 u28 28),Z440⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5333 u90 90) u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2261 12),Z6094,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3357,(R (R Z6790 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),Z4953,(R Z7689 u28 28),(R u7 Z722 7)⟩,⟨Z1740,Z5447,Z1740,Z1740⟩,⟨(R Z2585 u54 54),(R (R Z6322 u16 16) u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3591,Z6876,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7102,(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5098 u84 84) u117 117),Z1049,Z1049⟩,⟨(R Z1923 u117 117),Z5645,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2884 56),Z6524,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4191 u90 90),(R (R Z7403 u16 16) u80 80),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5203 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z5968,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3121 u108 108),Z6710,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u117 117),(R Z7518 u108 108),(R Z519 u43 43)⟩,⟨(R Z1600 u93 93),(R Z5355 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z830 1),Z4983,(R Z7742 u28 28),(R u1 Z830 1)⟩,⟨(R Z1790 u43 43),Z5489,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2643,Z6358,Z2643,Z2643⟩,⟨Z3633,Z6911,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,Z7146,(R u65 Z71 65)⟩,⟨Z1105,(R (R Z5121 u84 84) u114 114),Z1105,Z1105⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R Z6564 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4286 u90 90),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u71 Z329 71)⟩,⟨Z1341,(R Z5241 u114 114),Z1341,Z1341⟩,⟨Z2138,Z6004,Z2138,Z2138⟩,⟨(R u126 Z3208 126),Z6735,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,(R Z4716 u117 117),Z7566,Z609⟩,⟨Z1650,(R Z5380 u90 90),Z1650,Z1650⟩,⟨(R u63 Z2417 63),Z6212,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3491,(R Z6835 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z5015 u114 114),(R Z7767 u28 28),Z882⟩,⟨Z1826,(R Z5524 u93 93),Z1826,Z1826⟩,⟨Z2666,Z6400,Z2666,Z2666⟩,⟨Z3691,Z6948,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4092,(R (R Z7200 u16 16) u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5143 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5769,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6622,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R (R Z7461 u16 16) u80 80),(R u71 Z367 71)⟩,⟨Z1390,(R (R Z5299 u114 114) u117 117),Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z6048,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4924,(R Z7619 u108 108),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5419 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6276,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3534,Z6855,Z3534,Z3534⟩⟩,⟨⟨Z932,(R (R Z5059 u84 84) u93 93),(R Z7823 u108 108),Z932⟩,⟨Z1845,(R (R Z5562 u93 93) u117 117),Z1845,Z1845⟩,⟨(R u56 Z2684 56),Z6440,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3760,Z7040,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,Z7084,(R u65 Z26 65)⟩,⟨Z980,(R (R Z5083 u84 84) u90 90),Z980,Z980⟩,⟨Z1888,(R Z5613 u117 117),Z1888,Z1888⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6496 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z270,(R Z4152 u84 84),(R (R Z7298 u16 16) u80 80),Z270⟩,⟨Z1182,(R (R Z5183 u84 84) u117 117),Z1182,Z1182⟩,⟨Z2052,Z5898,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z6670,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4508,Z7500,(R u12 Z456 12)⟩,⟨(R u126 Z1546 126),(R (R Z5338 u90 90) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2306,Z6104,Z2306,Z2306⟩,⟨Z3375,Z6795,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4961,(R Z7695 u28 28),(R u71 Z745 71)⟩,⟨Z1756,(R Z5458 u114 114),Z1756,Z1756⟩,⟨Z2620,(R (R Z6330 u16 16) u80 80),Z2620,Z2620⟩,⟨Z3596,Z6883,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7118 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5105 u84 84) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1931,Z5661,Z1931,Z1931⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6532,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4232 u114 114),(R (R Z7408 u16 16) u80 80),(R u7 Z314 7)⟩,⟨Z1235,Z5212,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5976,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z6717,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4652 u114 114),(R Z7523 u28 28),(R Z540 u76 76)⟩,⟨(R Z1604 u127 127),(R Z5361 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),Z6166,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R Z4987 u117 117),(R Z7749 u28 28),(R u65 Z847 65)⟩,⟨(R u107 Z1799 107),(R (R Z5495 u114 114) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2649,Z6368,Z2649,Z2649⟩,⟨Z3644,Z6926,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,Z7158,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5127 u84 84),Z1115,Z1115⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6582,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4306 u90 90),(R (R (R Z7440 u16 16) u80 80) u108 108),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5256,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2161 u46 46),Z6012,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3229 63),Z6739,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z623,(R (R Z4907 u84 84) u93 93),Z7585,Z623⟩,⟨(R Z1656 u80 80),(R Z5395 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2438 107),Z6226,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z6839 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5030 u114 114),Z7798,(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R Z5535 u93 93),Z1830,Z1830⟩,⟨Z2670,Z6408,Z2670,Z2670⟩,⟨Z3710,(R Z6972 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4121 u84 84),(R Z7211 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),(R Z5777 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6634,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z398 1)⟩,⟨Z1427,(R Z5315 u90 90),Z1427,Z1427⟩,⟨(R (R u107 Z2238 107) u108 108),Z6058,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3325,(R Z6769 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z4937 u90 90),(R Z7628 u108 108),Z695⟩,⟨(R u65 Z1701 65),(R Z5424 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R (R Z6296 u16 16) u80 80),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3550,(R Z6859 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z942,(R Z5063 u84 84),(R Z7828 u108 108),Z942⟩,⟨Z1851,(R (R Z5568 u93 93) u117 117),Z1851,Z1851⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6448,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3775,(R (R Z7068 u16 16) u80 80),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R Z7073 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z961,(R (R Z5069 u84 84) u117 117),(R Z7851 u108 108),Z961⟩,⟨Z1863,(R Z5579 u93 93),Z1863,Z1863⟩,⟨Z2731,Z6464,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4128 u84 84) u90 90),(R Z7244 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5165 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z5828 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6646,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R Z4396 u93 93),(R (R Z7481 u16 16) u80 80),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5322 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3335,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z702 u80 80),(R Z4942 u90 90),Z7638,(R Z702 u80 80)⟩,⟨Z1718,Z5433,Z1718,Z1718⟩,⟨(R u57 Z2518 57),(R (R Z6306 u16 16) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z6865 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7090,(R u65 Z31 65)⟩,⟨(R Z994 u28 28),(R Z5090 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1899,Z5630,Z1899,Z1899⟩,⟨(R u63 Z2842 63),Z6508,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z292,(R Z4170 u84 84),(R (R (R Z7303 u16 16) u80 80) u108 108),Z292⟩,⟨(R u56 Z1200 56),(R Z5195 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2071,Z5934,Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),Z6686,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4558,(R Z7508 u108 108),(R Z488 u76 76)⟩,⟨(R u63 Z1563 63),(R Z5345 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6126,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z6804,Z3384,Z3384⟩⟩,⟨⟨Z811,(R Z4971 u93 93),(R Z7723 u108 108),Z811⟩,⟨(R Z1763 u114 114),Z5466,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,(R (R Z6338 u16 16) u80 80),Z2632,Z2632⟩,⟨Z3615,Z6893,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7130 u28 28),(R u65 Z64 65)⟩,⟨Z1088,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1088,Z1088⟩,⟨Z1954,(R Z5681 u114 114),Z1954,Z1954⟩,⟨(R u57 Z2936 57),(R Z6544 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u90 90),(R (R Z7415 u16 16) u80 80),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5227 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5986,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z6723,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R Z4674 u114 114),(R Z7530 u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5369 u90 90) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),Z6178,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z6822,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),Z5000,(R Z7756 u28 28),(R u65 Z856 65)⟩,⟨Z1819,(R Z5513 u93 93),Z1819,Z1819⟩,⟨Z2659,Z6380,Z2659,Z2659⟩,⟨Z3654,(R (R (R Z6936 u16 16) u28 28) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4060 u90 90),(R (R Z7189 u16 16) u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,(R Z5133 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1984 7),(R (R Z5739 u114 114) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z6600,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4330,(R (R (R Z7448 u16 16) u28 28) u80 80),(R u7 Z340 7)⟩,⟨Z1373,(R Z5271 u114 114),Z1373,Z1373⟩,⟨(R Z2185 u108 108),Z6024,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6745,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z4913 u84 84),(R (R Z7593 u28 28) u108 108),Z647⟩,⟨(R u1 Z1666 1),(R (R Z5403 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6248,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3515,(R (R Z6844 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5040,(R Z7804 u108 108),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1835,(R (R Z5545 u93 93) u114 114),Z1835,Z1835⟩,⟨(R u56 Z2677 56),Z6422,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3735,(R Z6993 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R (R Z7077 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R (R Z5075 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u108 108),(R Z5592 u114 114),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6480 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4139 u84 84),(R Z7274 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5172 u84 84) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R Z5853 u114 114) u117 117),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6654,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4407 u93 93) u117 117),(R (R Z7486 u16 16) u80 80),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5328 u90 90) u93 93),Z1464,Z1464⟩,⟨(R u12 Z2258 12),Z6082,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3351,(R (R Z6787 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4947 u90 90),(R Z7650 u28 28),(R u7 Z716 7)⟩,⟨Z1729,Z5438,Z1729,Z1729⟩,⟨Z2576,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2576,Z2576⟩,⟨Z3575,Z6869,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7098,Z35⟩,⟨Z1044,(R Z5095 u84 84),Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R Z5638 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6516,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4181 u84 84),(R (R Z7400 u16 16) u80 80),Z296⟩,⟨Z1222,(R Z5200 u90 90),Z1222,Z1222⟩,⟨(R Z2079 u120 120),Z5958,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6698 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4584,Z7515,(R (R Z492 u76 76) u90 90)⟩,⟨Z1574,(R Z5350 u90 90),Z1574,Z1574⟩,⟨Z2334,Z6140,Z2334,Z2334⟩,⟨Z3390,(R Z6808 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z825 1),(R Z4977 u93 93),(R Z7738 u28 28),(R u1 Z825 1)⟩,⟨(R Z1787 u43 43),(R Z5484 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2637,Z6350,Z2637,Z2637⟩,⟨Z3619,Z6905,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R Z7136 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5117 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R u57 Z2941 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4274 u90 90),(R (R Z7420 u16 16) u80 80),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5236,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),Z5996,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R Z6727 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z603,Z4702,Z7559,Z603⟩,⟨Z1639,(R (R Z5376 u90 90) u114 114),Z1639,Z1639⟩,⟨Z2401,(R Z6196 u28 28),Z2401,Z2401⟩,⟨Z3458,Z6831,Z3458,Z3458⟩⟩,⟨⟨Z875,Z5010,(R (R Z7763 u28 28) u108 108),Z875⟩,⟨Z1823,(R (R Z5517 u93 93) u117 117),Z1823,Z1823⟩,⟨Z2663,Z6392,Z2663,Z2663⟩,⟨Z3666,(R (R Z6940 u16 16) u80 80),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z160,Z4071,(R (R Z7195 u16 16) u80 80),Z160⟩,⟨Z1128,(R Z5140 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1992 7),(R Z5762 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6612,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R (R (R Z7452 u16 16) u28 28) u80 80),(R u71 Z363 71)⟩,⟨Z1387,(R Z5292 u114 114),Z1387,Z1387⟩,⟨(R u107 Z2226 107),Z6040,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),Z6751,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R (R Z4917 u84 84) u117 117),(R Z7608 u108 108),Z652⟩,⟨(R u1 Z1678 1),(R Z5410 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2482,Z6264,Z2482,Z2482⟩,⟨Z3524,Z6849,Z3524,Z3524⟩⟩,⟨⟨Z922,(R Z5052 u117 117),(R Z7813 u108 108),Z922⟩,⟨Z1839,(R Z5559 u93 93),Z1839,Z1839⟩,⟨Z2681,Z6430,Z2681,Z2681⟩,⟨Z3756,Z7011,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R (R Z7081 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z974,(R (R Z5080 u84 84) u90 90),Z974,Z974⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6492,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨Z267,(R Z4149 u84 84),(R (R Z7294 u16 16) u80 80),Z267⟩,⟨(R u71 Z1174 71),(R (R Z5178 u84 84) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2044 56),Z5878,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6664,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z446,(R Z4448 u114 114),Z7494,Z446⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5334 u90 90) u93 93) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),Z6098,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3359,(R (R Z6791 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R Z7690 u28 28),(R u7 Z723 7)⟩,⟨Z1743,(R Z5448 u114 114),Z1743,Z1743⟩,⟨(R Z2586 u54 54),(R (R Z6324 u16 16) u80 80),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3593,Z6877,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7103 u108 108),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5100 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5648 u117 117),Z1924,Z1924⟩,⟨(R u56 Z2885 56),Z6526,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4199 u93 93),(R (R Z7405 u16 16) u80 80),(R u7 Z305 7)⟩,⟨(R Z1232 u120 120),(R (R Z5204 u90 90) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,(R (R Z5970 u16 16) u80 80),Z2083,Z2083⟩,⟨(R Z3123 u108 108),Z6712,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u107 Z532 107),Z4642,Z7520,(R u107 Z532 107)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5356 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2346,(R Z6154 u108 108),Z2346,Z2346⟩,⟨Z3433,Z6812,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z840 65),Z4984,(R Z7743 u28 28),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5490 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2645,Z6360,Z2645,Z2645⟩,⟨Z3635,Z6912,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z7147,Z88⟩,⟨Z1107,(R Z5122 u84 84),Z1107,Z1107⟩,⟨Z1966,(R Z5703 u117 117),Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),Z6572,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4292 u90 90) u114 114),(R (R Z7436 u16 16) u80 80),(R u71 Z330 71)⟩,⟨Z1358,(R Z5243 u117 117),Z1358,Z1358⟩,⟨Z2151,Z6006,Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z6736,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,(R Z4904 u84 84),(R Z7578 u28 28),Z615⟩,⟨(R Z1653 u80 80),(R Z5390 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2428 107),Z6214,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z6836,Z3498,Z3498⟩⟩,⟨⟨Z884,Z5016,(R Z7768 u28 28),Z884⟩,⟨Z1827,(R Z5525 u93 93),Z1827,Z1827⟩,⟨(R u56 Z2667 56),Z6402,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,(R Z6949 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4098 u114 114),Z7203,(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6626,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4352,(R (R Z7463 u16 16) u80 80),(R u71 Z370 71)⟩,⟨Z1391,(R Z5301 u114 114),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6050,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3319,Z6761,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4927,Z7621,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5420 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6284,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3545,Z6856,Z3545,Z3545⟩⟩,⟨⟨Z938,(R Z5060 u84 84),Z7824,Z938⟩,⟨Z1847,(R Z5564 u93 93),Z1847,Z1847⟩,⟨(R u56 Z2685 56),Z6442,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3761,(R Z7049 u108 108),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R Z7085 u28 28),(R u65 Z27 65)⟩,⟨Z982,(R (R (R Z5084 u84 84) u90 90) u117 117),Z982,Z982⟩,⟨Z1893,Z5615,Z1893,Z1893⟩,⟨(R u56 Z2828 56),Z6500,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z284,(R Z4162 u84 84),(R (R Z7299 u16 16) u80 80),Z284⟩,⟨(R u56 Z1189 56),(R Z5185 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2057,Z5906,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6672,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z459,Z4524,Z7501,Z459⟩,⟨Z1553,(R Z5340 u90 90),Z1553,Z1553⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3376,(R Z6796 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4964,(R Z7696 u28 28),(R u71 Z746 71)⟩,⟨(R Z1759 u114 114),Z5459,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2623,(R (R Z6332 u16 16) u80 80),Z2623,Z2623⟩,⟨Z3609,(R (R Z6886 u16 16) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7120,(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5107 u84 84) u93 93),Z1076,Z1076⟩,⟨Z1937,Z5665,Z1937,Z1937⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6533 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4254 u90 90),(R (R Z7409 u16 16) u80 80),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5216 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6718,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4656,(R Z7525 u28 28),(R u12 Z548 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5363 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),Z6168,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z6816,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),Z4989,(R (R Z7750 u28 28) u108 108),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),(R Z5497 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2651,Z6370,Z2651,Z2651⟩,⟨Z3645,(R (R Z6932 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4049 u84 84),(R Z7163 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5128 u84 84),Z1118,Z1118⟩,⟨Z1975,(R Z5726 u114 114),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6584,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z334,(R Z4307 u90 90),(R (R (R Z7444 u16 16) u28 28) u80 80),Z334⟩,⟨(R Z1365 u28 28),(R Z5262 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u46 46),(R Z6014 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u63 Z3230 63),Z6740,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z625,(R Z4908 u84 84),Z7586,Z625⟩,⟨(R Z1657 u80 80),(R (R Z5397 u90 90) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2440 107),Z6232,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,(R Z6840 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5032 u117 117),(R Z7799 u108 108),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1831,(R Z5537 u93 93),Z1831,Z1831⟩,⟨(R u56 Z2671 56),(R Z6412 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3713,(R Z6978 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4122 u84 84),(R Z7223 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),(R Z5817 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4371 u93 93),(R (R Z7472 u16 16) u80 80),(R u1 Z404 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6060,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3326,Z6772,Z3326,Z3326⟩⟩,⟨⟨Z696,(R (R Z4938 u90 90) u93 93),(R Z7629 u108 108),Z696⟩,⟨(R u65 Z1703 65),(R (R Z5425 u93 93) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R (R Z6298 u16 16) u80 80),Z2507,Z2507⟩,⟨Z3563,Z6861,Z3563,Z3563⟩⟩,⟨⟨Z943,(R Z5065 u84 84),Z7842,Z943⟩,⟨Z1854,(R Z5570 u93 93),Z1854,Z1854⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6450,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3776,(R (R Z7069 u16 16) u80 80),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36023 ok36023)
