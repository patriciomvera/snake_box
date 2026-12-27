import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s9495 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 134155788370084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416360585) (lf 3482023) (lf 12416360585) (lf 12416360585)) (node (lf 6936768500368374268044) (lf 126458870718560) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 136354072445018) (lf 114912724082829) (lf 114912724082829))) (node (node (lf 1122439) (lf 15906676941) (lf 1122439) (lf 1122439)) (node (lf 8117414155484147122316) (lf 3424565) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12550824083) (lf 13423181868) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 7010456377123196321800) (lf 12544308436063486623764) (lf 12544308436063486623764))) (node (node (lf 1155085) (lf 958517) (lf 1155085) (lf 1155085)) (node (lf 15235063971) (lf 3318163) (lf 15235063971) (lf 15235063971)) (node (lf 9224218816401005428890) (lf 2031668) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777877) (lf 7010510422517748121612) (lf 1777877) (lf 1777877))) (node (node (lf 1695879) (lf 2056411) (lf 1695879) (lf 1695879)) (node (lf 303113) (lf 16644136967) (lf 303113) (lf 303113)) (node (lf 5033746499) (lf 15034024032) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956382669815962) (lf 7305703376888051138596) (lf 9224371956382669815962) (lf 9224371956382669815962)))) (node (node (node (lf 1138823) (lf 1108016365720846502) (lf 1138823) (lf 1138823)) (node (lf 50031738724379) (lf 3260685) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477613) (lf 16644882571) (lf 4362477613) (lf 4362477613)) (node (lf 6375989323) (lf 16644833376) (lf 6375989323) (lf 6375989323))) (node (node (lf 13490004101) (lf 1958094) (lf 13490004101) (lf 13490004101)) (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091751) (lf 125355869159468) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109332) (lf 6493992579054663139336) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 81000834017446539126980612) (lf 16712130791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235113123) (lf 3482023) (lf 15235113123) (lf 15235113123)) (node (lf 12685107357) (lf 15436529718) (lf 12685107357) (lf 12685107357)) (node (lf 2040025) (lf 999903577189629974) (lf 2040025) (lf 2040025))) (node (node (lf 3288473613) (lf 2056429) (lf 3288473613) (lf 3288473613)) (node (lf 58827831894059) (lf 136351656796214) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893181639) (lf 1638506) (lf 13893181639) (lf 13893181639)) (node (lf 14832738461) (lf 8191120071929467584550) (lf 14832738461) (lf 14832738461)))) (node (node (node (lf 872488965) (lf 61030076604459) (lf 872488965) (lf 872488965)) (node (lf 102814874558611) (lf 3326223) (lf 102814874558611) (lf 102814874558611)) (node (lf 105564995944592) (lf 1138794) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966972615) (lf 1884266) (lf 14966972615) (lf 14966972615))) (node (node (lf 106507) (lf 2023635) (lf 106507) (lf 106507)) (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 16711622839) (lf 11543593004) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621060294) (lf 7305676339897124077576) (lf 1108007568621060294) (lf 1108007568621060294))) (node (node (lf 7527046280383705464964) (lf 16577781943) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 125905692565637) (lf 3375485) (lf 125905692565637) (lf 125905692565637)) (node (lf 11732412989545260630046) (lf 15302344762) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885001) (lf 7305658335394219212826) (lf 16711885001) (lf 16711885001))) (node (node (lf 1812127763) (lf 1941725) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 12483387450) (lf 1417261) (lf 1417261)) (node (lf 118761216090248) (lf 15436709964) (lf 118761216090248) (lf 118761216090248)) (lf 14967070879))) (node (node (node (lf 10000375941) (lf 7315742765) (lf 10000375941) (lf 10000375941)) (node (lf 18143888236557) (lf 3195179) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550856883) (lf 13423050780) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 6272523563778688778248) (lf 1745107) (lf 1745107))) (node (node (lf 1155211) (lf 1859763) (lf 1155211) (lf 1155211)) (node (lf 53330676293649) (lf 3490125) (lf 53330676293649) (lf 53330676293649)) (node (lf 34638576050203) (lf 14227767348) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830153926) (lf 7305766411889671651336) (lf 135254830153926) (lf 135254830153926))) (node (node (lf 1695889) (lf 9445854497302812229816) (lf 1695889) (lf 1695889)) (node (lf 126455045701766) (lf 3473789) (lf 126455045701766) (lf 126455045701766)) (node (lf 105565935550622) (lf 15436611648) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765696389844703002650) (lf 6494001601647080685604) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 46732801187861) (lf 17249018081) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055082509) (lf 12886040640) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 15436775508) (lf 927853687049044106) (lf 927853687049044106)) (lf 15504023779)))) (node (node (node (node (lf 1138821) (lf 1099008066820260004) (lf 1138821) (lf 1138821)) (node (lf 14496727176) (lf 3227913) (lf 14496727176) (lf 14496727176)) (node (lf 8707655931444491223180) (lf 1867783) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464460) (lf 14630600794) (lf 1062970472097464460) (lf 1062970472097464460))) (node (node (lf 1368199) (lf 15906676909) (lf 1368199) (lf 1368199)) (node (lf 990895282651824268) (lf 3473717) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1387172460461703204) (lf 1026932876769853484) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510599237781) (lf 7305604282303086018568) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 42333143932933) (lf 2040053) (lf 42333143932933) (lf 42333143932933)) (node (lf 11476983971) (lf 3514795) (lf 11476983971) (lf 11476983971)) (node (lf 9224227823600260169882) (lf 126457260458038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711950553) (lf 855768595756695574) (lf 16711950553) (lf 16711950553))) (node (node (lf 927828394321723526) (lf 2056379) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 401417) (lf 126455381057580) (lf 401417) (lf 401417)) (node (lf 15235375299) (lf 16644866248) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 7453277329477995986980) (lf 14832853197) (lf 14832853197)))) (node (node (node (lf 1335435) (lf 1071983720075411622) (lf 1335435) (lf 1335435)) (node (lf 85231410240267290920763402) (lf 3211535) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 401453) (lf 1884295) (lf 401453) (lf 401453)) (node (lf 14027448523) (lf 1884388) (lf 14027448523) (lf 14027448523))) (node (node (lf 13490069641) (lf 1657385143260282928) (lf 13490069641) (lf 13490069641)) (node (lf 6375596059) (lf 3408193) (lf 6375596059) (lf 6375596059)) (node (lf 1107989974287311026) (lf 15302230060) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14564352199) (lf 7010510420318724866056) (lf 14564352199) (lf 14564352199))) (node (node (lf 81000834017453136398098442) (lf 2040055) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 12214681654) (lf 12684992669) (lf 12684992669)) (node (lf 136903762026697) (lf 6493992588950267789338) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 14026940557) (lf 2105581) (lf 14026940557) (lf 14026940557)) (node (lf 58827831861283) (lf 12214951990) (lf 58827831861283) (lf 58827831861283)) (node (lf 15503794375) (lf 2031816) (lf 15503794375) (lf 15503794375)) (node (lf 1826911) (lf 7010555472807673069606) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1409392645) (lf 1941613) (lf 1409392645) (lf 1409392645)) (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886352016) (lf 2031751) (lf 12886352016) (lf 12886352016)) (node (lf 6510223437) (lf 2031846) (lf 6510223437) (lf 6510223437))) (node (node (lf 221195) (lf 2023603) (lf 221195) (lf 221195)) (node (lf 14966579355) (lf 3342663) (lf 14966579355) (lf 14966579355)) (node (lf 16711688377) (lf 15436677172) (lf 16711688377) (lf 16711688377)) (node (lf 122060287918278) (lf 7010555456314998652936) (lf 122060287918278) (lf 122060287918278))) (node (node (lf 81605370723245044590002182) (lf 2023607) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 94569074278532) (lf 3391869) (lf 94569074278532) (lf 94569074278532)) (node (lf 106115691405495) (lf 15436562490) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 7453232287984164061210) (lf 1794139) (lf 1794139))) (node (node (lf 10403094675) (lf 1941693) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131685) (lf 981890281211904064) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 136353132920908) (lf 1663051) (lf 1663051)) (lf 1008928926708908190))) (node (node (node (lf 11074183301) (lf 893005) (lf 11074183301) (lf 11074183301)) (node (lf 18143888187405) (lf 3391789) (lf 18143888187405) (lf 18143888187405)) (node (lf 12282388643) (lf 15302098972) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 6493884492663606050824) (lf 1794259) (lf 1794259))) (node (node (lf 1269899) (lf 1728691) (lf 1269899) (lf 1269899)) (node (lf 11208532131) (lf 3490133) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150620029098) (lf 14630469684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135254830104774) (lf 7453340364479616499720) (lf 135254830104774) (lf 135254830104774))) (node (node (lf 1302667) (lf 1121531563521802424) (lf 1302667) (lf 1302667)) (node (lf 1035927981061849222) (lf 3506557) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015844192414) (lf 126457529040972) (lf 105015844192414) (lf 105015844192414)) (node (lf 12765696388194831515674) (lf 6494019616045590200356) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 10537312403) (lf 17249018049) (lf 10537312403) (lf 10537312403)) (node (lf 11068532859376786292772) (lf 16644636811) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981897982089117834) (lf 16644735060) (lf 981897982089117834) (lf 981897982089117834)) (lf 15369789635)))) (node (node (node (node (lf 1335429) (lf 134156258156708) (lf 1335429) (lf 1335429)) (node (lf 14497022088) (lf 3195149) (lf 14497022088) (lf 14497022088)) (node (lf 8707709976289488486540) (lf 1867787) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298815628) (lf 16644784218) (lf 1062970472298815628) (lf 1062970472298815628))) (node (node (lf 1630343) (lf 15906480301) (lf 1630343) (lf 1630343)) (node (lf 2214846491) (lf 3522869) (lf 2214846491) (lf 2214846491)) (node (lf 1387172460461703188) (lf 918828889097732140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098999269854716114) (lf 855758700152094728) (lf 1098999269854716114) (lf 1098999269854716114))) (node (node (lf 42334217805837) (lf 2007269) (lf 42334217805837) (lf 42334217805837)) (node (lf 12013854883) (lf 3285391) (lf 12013854883) (lf 12013854883)) (node (lf 12953559227) (lf 13423263798) (lf 12953559227) (lf 12953559227)) (node (lf 16711885001) (lf 999883785980035094) (lf 16711885001) (lf 16711885001))) (node (node (lf 1140957193) (lf 208915397509228) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 11543863340) (lf 1400875) (lf 1400875)) (node (lf 1468216364241534982) (lf 1867976) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 14832853149) (lf 7010528451209908797478) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 1597603) (lf 1108012517094375590) (lf 1597603) (lf 1597603)) (node (lf 85232590831888008332066826) (lf 3244303) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477613) (lf 1884299) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 1867882) (lf 16040730831) (lf 16040730831))) (node (node (lf 900799099506311300) (lf 679987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (node (lf 1107986675685277862) (lf 15436447788) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14967005383) (lf 6494019600652427411464) (lf 14967005383) (lf 14967005383))) (node (node (lf 112710479093893) (lf 16712130743) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557138469) (lf 3449251) (lf 3557138469) (lf 3557138469)) (node (lf 1564735) (lf 126457260490810) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 6272640667264605274138) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1204243) (lf 2105565) (lf 1204243) (lf 1204243)) (node (lf 90067113590792198824411146) (lf 981886982677020730) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486430125394151096454) (lf 125358016643148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690034767) (lf 8191210143922015158310) (lf 53332690034767) (lf 53332690034767)))) (node (node (node (lf 4630618117) (lf 893035) (lf 4630618117) (lf 4630618117)) (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421747) (lf 2031755) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 2031722) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 352267) (lf 2056419) (lf 352267) (lf 352267)) (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 136352328261814) (lf 1638452) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830153938) (lf 7674638242969750470664) (lf 135254830153938) (lf 135254830153938))) (node (node (lf 1187979) (lf 1153058410315284696) (lf 1187979) (lf 1187979)) (node (lf 125355399856260) (lf 3416479) (lf 125355399856260) (lf 125355399856260)) (node (lf 105565935583414) (lf 13423345728) (lf 105565935583414) (lf 105565935583414)) (node (lf 52232909840411) (lf 8191102050933888303130) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 945853788618653843) (lf 1810621) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 26941055131661) (lf 126456723234880) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 16644669516) (lf 58829979623499) (lf 58829979623499)) (lf 53332690018337))) (node (node (node (lf 73735) (lf 892973) (lf 73735) (lf 73735)) (node (lf 990895282651873428) (lf 3457325) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12282388627) (lf 126457260376108) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 7010393326728413020168) (lf 14698569923) (lf 14698569923))) (node (node (lf 1400971) (lf 9224480056518695862450) (lf 1400971) (lf 1400971)) (node (lf 11476967587) (lf 3359067) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029082) (lf 1867828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 6125012663782550487052) (lf 14564368585) (lf 14564368585))) (node (node (lf 1695883) (lf 1007723) (lf 1695883) (lf 1695883)) (node (lf 401447) (lf 3539325) (lf 401447) (lf 401447)) (node (lf 175926223028272) (lf 13691846732) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956933029675162) (lf 828759099465662500) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 14295474325) (lf 3195139) (lf 14295474325) (lf 14295474325)) (node (lf 11068532859376786292748) (lf 1638535) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1679437) (lf 15302606938) (lf 1679437) (lf 1679437)) (lf 15369789603)))) (node (node (node (node (lf 1597573) (lf 1108016365720846534) (lf 1597573) (lf 1597573)) (node (lf 1269787) (lf 3244301) (lf 1269787) (lf 1269787)) (node (lf 4228243499) (lf 1867915) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 15302656096) (lf 5302214727) (lf 5302214727))) (node (node (lf 1188959098322862084) (lf 7449960495) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 2080595991) (lf 3309887) (lf 2080595991) (lf 2080595991)) (node (lf 1387172460461588500) (lf 1117004869317263404) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9003002018649834406036) (lf 6272631650169745866760) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 81000833945388945089052676) (lf 2007253) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15235080355) (lf 3457393) (lf 15235080355) (lf 15235080355)) (node (lf 12685107373) (lf 15302311990) (lf 12685107373) (lf 12685107373)) (node (lf 1777865) (lf 792723697592205334) (lf 1777865) (lf 1777865))) (node (node (lf 2214731789) (lf 2105595) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 981884783653765174) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512067) (lf 1884360) (lf 13490512067) (lf 13490512067)) (node (lf 14832803997) (lf 7453250308979743342630) (lf 14832803997) (lf 14832803997)))) (node (node (node (lf 7158066364012550996100) (lf 1108016365720617126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815008792731) (lf 3260687) (lf 102815008792731) (lf 102815008792731)) (node (lf 532529) (lf 16644137066) (lf 532529) (lf 532529)) (node (lf 14966972619) (lf 2031844) (lf 14966972619) (lf 14966972619))) (node (node (lf 1138699) (lf 2023651) (lf 1138699) (lf 1138699)) (node (lf 6375596055) (lf 3547567) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 136350985437228) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577716423) (lf 7010528434717234380808) (lf 16577716423) (lf 16577716423))) (node (node (lf 112711552966797) (lf 2023655) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565667) (lf 3219847) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244535) (lf 13423296570) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 7010510430214329516058) (lf 16711950553) (lf 16711950553))) (node (node (lf 1812111379) (lf 2105533) (lf 1812111379) (lf 1812111379)) (node (lf 94569476931722) (lf 136351925231674) (lf 94569476931722) (lf 94569476931722)) (node (lf 972891882211819656) (lf 15302492236) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 53332690034719) (lf 7010555475006696325162) (lf 53332690034719) (lf 53332690034719)))) (node (node (node (lf 11074084997) (lf 7315742797) (lf 11074084997) (lf 11074084997)) (node (lf 18143888236565) (lf 3293467) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959857203) (lf 126457260245020) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 6051162634893771505672) (lf 6107603027) (lf 6107603027))) (node (node (lf 614411) (lf 1859795) (lf 614411) (lf 614411)) (node (lf 53330676293661) (lf 3457357) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 13690830900) (lf 1531963) (lf 1531963)) (node (lf 135254427451590) (lf 855758700554993672) (lf 135254427451590) (lf 135254427451590))) (node (node (lf 1302673) (lf 1153058410315284664) (lf 1302673) (lf 1302673)) (node (lf 100066766635142) (lf 3441021) (lf 100066766635142) (lf 100066766635142)) (node (lf 105565935583390) (lf 15302393920) (lf 105565935583390) (lf 105565935583390)) (node (lf 12765696389844703002698) (lf 8191210137324945391642) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 1220629) (lf 9445858999802391134396) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 136352327884864) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 15302557780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 53332689952801))) (node (node (node (lf 581639) (lf 7315497005) (lf 581639) (lf 581639)) (node (lf 990895282651873420) (lf 3391797) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12550824099) (lf 109962706370604) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 855758700152012808) (lf 14698569875) (lf 14698569875))) (node (node (lf 1663115) (lf 958549) (lf 1663115) (lf 1663115)) (node (lf 12013838499) (lf 3490139) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 868404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 6493992581253686394892) (lf 16711885013) (lf 16711885013))) (node (node (lf 1302663) (lf 1007707) (lf 1302663) (lf 1302663)) (node (lf 319497) (lf 3383707) (lf 319497) (lf 319497)) (node (lf 175926222913568) (lf 14631370842) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224362949183415074970) (lf 7010555471708161441828) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 954848892909928580) (lf 3350935) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11068532859376786243596) (lf 126457528541260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 15436824666) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 134156258156770)))))
set_option maxRecDepth 524288 in
private def p9495 : Prog := (q (q (ReplayFast.packedGroup 6 0x8020b9c22102920b62081c2cb04d608c204fc13104ad01660e2813104b500660268340800b052405a8263013e006401c80590806040c0028296809b01340d88389064e09041928149012a079415482b306ea064c04f819b0082077c0b9817e854304541e182a086e70564201432784ba0e520f5c18f02f106c60d8834081b307e406c41b1809a0dac0d8838483af045415041b186f609041b983270552065c15b8149072a0e0c043837503ae07ac0e381b107250dee03e837a85af07e410040d982d603620d8c3d702d6093c10681b101860b5a1f9c115022e0b341e4433f840609c404e433781620cdc0ba833e870702c41ba8175072905ee0cb83f282430f5c2008202814309741c1409183fe08140fe80d2809b052404883d703d2088410180bd009a006c0504091844202540478025804a07fa047c1e90442001c026817a804b02440478095007607f40fd83fd004a04821ebc23903fa03ba0aec10902b902d602d80b4804b07cc0124381827a04fc01e811e8243052408f800f012203ba08fc11f0242003a150c24105410dce12f825d070105ee0bd8182865f031c15e83f2865308541944327865e085c10c8326865f0cbc10f8372864b085419243c9819a048a16cc1ff05b2081205ac0b508050f1611082ca86470394191438384be0e0a1e1c07701390db606682c08653087419843258436087419240ef81de0502191c14d027d0896120822485bf090c1318119049a08f216ec23304190b6e10c82a885b308e420042c1822a048a093c12704c908961128264840f0ca410f836c830b086410b832282f705ec0c5818482a3021c04f407f83f20924103407980f202dc16182ad02bd01ce039807e817f07040ab40ad820e02b2023c239017d004e009804680a307940a8400d82660b02002c00d00a2001407742d784760502006c05901de00340bc40fd87ea03f205fc13d0286051c05f42d584720832128c0b503e506ee10a821b06d9056e12881f9040d05160ad8159028a0502061c0c301dd036612782068137031406c40478136019c0234025804a08dc11781ba824f0a9409342d3812a046409e42d183f2080a107c237045e06da105c20f045e082a167c149059d09de126812f057d06ce1118276820304540804061821e057a02fc1c90366018402f802503e6092c0cd81b68147052c05142cf83ca025404e401984e609c404f809d00320142165c1f903fd0b260fc816b04190b1e0658241022e0b3409140ed81da0c52162c00b004503b616081330629022e01c803d020a022c11180ec85870454092428f849e0a3a115c1330585079e02a811281db000c00580d4806309540f3822a804f00fc01d819b03bd0046008802701da00c2161c24b04b10b0612582bf839209ec12c40c9847a03240a042bb817603620ecc19703b10ae608683f8836700940d94289852a0a2402342ad859a0ab2051c1e9009e028a0d2c1e3034901ae0358194855f091c1178202844b04541528122835306640d441e3846e07fa0edc1fd03f6003a0a8c09503360772058c19703b502be0f181de815b04e40a840ab815a029c05540ad815a0f0c05783d6815b02b405480b1078902ae05580a90791069e112818282af06640d2410382ae05640a48102806704e40548032820704640a041018246069c155815c817b02f4069408b820609cc080404984860ffa018c031009100ce019808a811b00cc0464165803e05920bbc03702ed011e0188046809700c4025412584820492093c241024d068611f81a08247090409141db84be076a0ecc25f03b108c61218230854f0b54153429b85aa0a6a152c2af05490ade16182be856b0b0c15d42b385860ae2158c2c9056d099616e826485530b6c13242a785a6099212ac2d904c9045e16b8264812f029404b40d78482045a05fc03d017d014601c80508047008c06b4179807e05e206dc02301b5036601180d881df00f4077413d84c604f2123c24304a9077613081dc83bf09840ef416d804a05b20ffc24503fd08161228204840309141004203848a080a0d4c2470351069612381a4805b008401642578486095a12dc24304b5096612182588287098c0a1413f84c604fa09dc2630275078613081e0812f00cc037809701150a7e151829d85920a72118c1c504610a5e0f9819b03bd0a4615482b4851f05ac0db4053851e014a146c13905e105ee01f817a8517014c14682cb05620b12024c011009109f61488052804f007401340018002014c14f827c850f0a9c160829685070a2c02940ed85060a1a01ac03501d9015e02b8112822f045c091418d831a08a2141c2cb05050a16167828485330b3c14c427f8566014c13f8290858b05840b24295858a0a52149c2cf05250a7e167828a8503008c05d80d683cf0a0416340c785a20992062c0c5018e08f20d3c2d5053d01f612381990382079c03e81a68543049413283fb05410af616f82bc8807098c09e813f023e03ba166c2cd054102fe06480ee817b02fc05e81408803050401e80bd01dd0506131814087ff092c12d43fd80ba018400743fb859a0b5a060c0bf018208f2118c24b04a906e61178237036906ce0dc823103650fe6132815d05a60b5415541d784be05d410b81d704ca0af416f82d087ef097c10f80fb07eb099414e82c905b10fce12f817503b50fc6086821d01f5) (ReplayFast.packedGroup 6 0x18e0108062801f0084007407d822e0b3416180770145017e12e8368804300840068312804b05241694021804200940988312804b0bf403e805f004a0c2a03ec13500430bf40e38021010901c60e5824704d609b40d2402380460aea037c261047a067c0ce800e804702ec0114069833e01d202ec05d0371019e010802b00c501960aa811f0279018605b806080bb01f41074059843201ba01ac18b006900ce054803280ab09140d94053808a0fd407f4047813604b2021c27b0455005600a806701320a24046403d84820fe201dc14b013900e6126812a805f0a7c091402d80f6028a011c01701aa07e4035401f82ba0ab41e4401d819a0cf2008c35906a6053c1a4400b868e0d5c0a78350801301940084007842e001a000c001061a0174124800900b600fc005803b0392091c12d80d704ce09b40988297004606e4104400980960006184800102d60bea001c21d057100060008055062a03b401680030226022a001c00901da015408880e101c6007401f8039005e000c01e800b0076034c00f83dd07c60f2c1f083bf07b604a40c3816100ca0f1c1ef8165014e041c13f402d80120934137809e803f0154001800b003d0026004805b00ba015404480ed0006002c0ac802d01fa007e08880d3003d00b60168103049600fc01d804303be09b40e482468087066c081402d807e00ec06780ed0012016c02e80550112037c0168159007e00f401d8043079a0f9c1f281d505da0bcc0a782e6808703b4004805b00ba015404480df005a00ec0ac80ab003a00fc01c802f00860f4c1e883bd079e062403281070515010e076805b02b2038c06f800900ba0154044828d02260faa016c05b02b200f401d83e907da0a341ea401f81be038c07083d8800300b40218001060e0c24058805904ee002c01c8003007a011c02980c501a6007c1714053844202b2023c05d00aa065417a830105fe043c0c983b4808700b40008055022609dc184402d80020c1c06b815a800303b40f3802d0002016c01e803b02b20514119808f061100b6000800b0046016c01e803b0236051200fc039007a03e400f839701e60e6a00fc0f501ee0ea2000c307007e00e4017803d007603b4016807f05c20ba418782f70612011c17780ef029e0e841d7839d07760ecc1cf80e901ce03ac034818702c2029c038801f00a600040ba829500860232023c03d007604fc0238273020901fe183830d00ba08a403f40ef807a00ec1d880ef0745041614082d0805b04840998125020a015400182310059041601c803d04d609bc08282eb05ca0c440a7810d02390496178803d007604fc07e827304de0492099c0ed05f1049602a8003001600b40e880d3055d048618480550012016c02e80890452082a08ec0e707dd046e11982d4808f00f401d8143008e0b7202cc24d00aa000c02c802c8207017402d804b03e503f601e803b028e04fa07cc399074e03e41d640ef82720ee206bc05d0451033e0cd81e0819705a40db40c984be045a062c27104ea0412061c22104090226162806280d7005c06a80d3009f088c0ff404b84f2013a01bc23703ba077c0b181ea806b0604035401f82c2061c00f8037014e09f4141829105320a140bb80350112012a05ac0c501b5013e12580b4804f013c01340978446025a058c24d04f204c405840b982d6071c0b740b58386091a058c1cf04b102b601c803f0305028601d803f03bd025e0fe80cf040501be07380fa806701bc0198287015901f60c8816c80a3087c07f4041819a035a018c11b023a003a013c1e9034d00961248279039a091a003c25d065d00160038005071d006614d82aa80270a7407280fa800f001c0028386800f00340028149004e0284009837d000e0dbc1c6833d0482095415880c7057a05d4125819302fe072403e804106ee091c0bd826d02a1004e00281e9009a05f401380a106ae0df403e8149026e0e34195833d06ee090401282b700260764043805105420d1a009c241054e0aac01282b7056a065c0868305060607bc0f68031044e057c05c81f5050606841498285012e004c0588211003100c615382ab021a00c40fb815e80a3092c08c8131064d013610a838c804f090c0a4809503ca092c0138051033607c4026811906e5013613180c901dd006608680fc800f06141034005800a02540b98005029202541eb81e500a202d400c8121000d00660068018804b097416d4005804a001419d4025804a06c4002807d0672013419280a1000a052411f80c7057a0cdc118808704d60b62018c10d0061013619a8005809a003400240918492023e09982be800b052404781e5012a01440b9800505b1023e00c808f01860f140fc80a1064a040c1208265054a080406582c10689023e0bc80a10482006403e808f01220de41bf8241064a0aa415b8265054a05241b8834902f6021c1eb8124812301f40a482b3010e0244126805881230d7c050832505520adc1bc817b06e1023e0478221012105e605082410722030c1e2832504ca0a94198836d0695030e00c81f905be0464124814903c609ac12b8247035608340618129027502f611081fe804b0884047802502e5001e09e823b03be063c0bc8007017a0014101413d82b204f2090c149012a01440f28119000a0482193c141018604b2092c115058204940658077067d0ace1eb81190802)) (q (ReplayFast.packedGroup 5 0x22001c00300960daa001c36b000604c4023836a80070dac0068355066a0d840028319000e0d941a2811506ce000c02f82c705a1001e10d807b06ca009c1ae4005800a08541b440058482017c15382ab00c1000e19a800506aa09c4139826906ca09ac02a8321019a000c138827304d20d94135805506420434110835d06d2090402f804100a60b041a78319059a007403780950011000e138827304d20d94135805506420434110835d06d20904109805f068a0334010805102320c640098019045a00241fb8007011e00cc0014013821209cc109801f02460534151801302750016002813704e609c4135826906ca0154010400580520d3400d80250009006e1108364800b0c74011834306660db4151829d06d6010c1ad801b000a0c5a014c09106d500160e180048047008c012c22306c9008e1b5803900430da419a834f00b20c8200ec115021a0404191801c8037033400d401d805e0fc2004c38506be00241be401b8216011200bc21d001d0056120807c80230074195400f84820fca000c0110002023405c40018002005410081fd03f608bc11b8017038e00a40158081036a022400740178012005c00a802904020b5c0fe803101b5005e0458392802b008c045801180120e4a007c00f00c5002600481c5046209ac10781fe80130024118826b038a06e40ff400982d6059c0b481c5009208c41378267049609ec0258245035a00940428131016a00240f982510166015c00a8081003601fc0088096802b020c00b800f00d500260d6823102d209b40f880a100ce08c413681ad03e20914125816b04ce07140248131016a0094042816704de09ac038827b009605c405081d3048a07fc11c803f01a60084078806d00d2020c0398065027a00dc057817d006a005400883ab00120f0200ac0df00220edc1ce83a5002a0e8201fc01b0105003e02d80b300ea003a012c23104d6081200cc149023202540128141029a039400c402d8492091a013c02d007e009a03ac237047201d202cc10b019a010602c829f0081025e04b80e301be0faa04bc3b301ba0eaa047c241024d02160d781ad0181011e0e480488033042400c402d811e00b40234031848a08dc11a81fb0061011e04b800f01a2030a018c2530062011a01cc11902a600e200ac0a500290146085805280430214010401981f600640ae4045808a0142049c1c1035101760fc805c811f07ec05e4039825e00e2046c18d01b1022e12782c880f7085410e831e80d301ec0344089838e032a02ec1fb00b9014e10f805280df086c0644069812601a2010c02100dd01960108064810b00840ed4031804200c203fc0210701) (q (ReplayFast.packedGroup 3 0x8c195810f044a01e40dd800f0635000e00f800107160074120801300220e1c011810f00f20c6c00781bb06de031c01e81d700060af4005807700420034002826d071a001c0bd400f8002007402680148003000400d805d009e007400d800f001a09ac165400f865a0ca4007401d802600241a34013804a0072006c02d0025002e006800a804b04c40094023801a0d5a010c1d10025007e0258012803b011c009401b8392004a006c00d0025006600c801d00360d8a00ec093017e006c0d1805d04e207fa00dc199003606f4147401b8726006612581bf048e09b40ab4013871e00260008002800f021c01d4005859e) (ReplayFast.packedGroup 1 0x100120cf2000c009000209741c64001803200041bb8003003e000400e8017070e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9495 : (runProg 5 (evenMask 217) (s9495,get4 s9495 0) p9495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s9495 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z2610 u98 98) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z586 76),Z3335,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1123,(R Z4656 u51 51),Z1123,Z1123⟩,⟨Z1954,(R (R Z5833 u60 60) u117 117),Z1954,Z1954⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 Z2815 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z703,Z3566,Z703,Z703⟩,⟨(R u121 Z1280 121),(R (R (R Z5257 u36 36) u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6770,(R Z2159 u46 46),(R Z2159 u46 46)⟩⟩,⟨⟨Z247,(R u62 (R u57 Z2972 57) 62),Z247,Z247⟩,⟨(R u65 Z847 65),Z3756,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1498,(R (R (R (R Z5417 u60 60) u63 63) u90 90) u127 127),Z1498,Z1498⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6962,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩⟩,⟨⟨(R u71 Z329 71),(R u126 (R u121 Z3156 121) 126),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z3966 u60 60),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u1 Z1672 1),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2347,Z7515,Z2347,Z2347⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z2661 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z609,Z3376,Z609,Z609⟩,⟨(R u20 Z1193 20),(R (R Z4704 u51 51) u60 60),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1992 7),(R (R (R Z5852 u60 60) u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z719 7),Z3613,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1372,(R (R Z5299 u50 50) u117 117),Z1372,Z1372⟩,⟨(R Z2186 u98 98),Z6795,(R Z2186 u98 98),(R Z2186 u98 98)⟩⟩,⟨⟨Z270,(R u121 Z3046 121),Z270,Z270⟩,⟨(R u65 Z856 65),Z3830,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5502 u51 51) u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7262 u75 75),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩⟩,⟨⟨(R u7 Z337 7),(R u126 Z3197 126),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1038,(R Z4364 u60 60),Z1038,Z1038⟩,⟨(R u107 Z1796 107),(R (R (R (R Z5704 u36 36) u63 63) u117 117) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2394 126),Z7575,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z631,Z3390,Z631,Z631⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5865 u51 51) u63 63) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u121 Z2956 121),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z725 7),Z3645,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u76 Z1430 76),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2236 107),Z6822,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z296,(R u121 Z3059 121),Z296,Z296⟩,⟨Z909,Z3873,Z909,Z909⟩,⟨(R Z1579 u63 63),(R (R (R Z5576 u50 50) u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u76 Z2288 76),Z7325,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z3207 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1076,(R (R Z4420 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R Z5746 u51 51) u63 63) u127 127),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R u107 Z2440 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 Z2781 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z654,Z3519,Z654,Z654⟩,⟨(R u121 Z1274 121),(R (R (R Z5001 u36 36) u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6719,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u121 Z2962 121),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z778,Z3677,Z778,Z778⟩,⟨Z1461,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6849,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩⟩,⟨⟨(R u71 Z322 71),Z3120,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z966 u84 84) u87 87),Z3877,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R (R Z5646 u51 51) u63 63) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2318 u46 46),Z7490,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z459,(R u126 Z3302 126),Z459,Z459⟩,⟨Z1088,(R (R Z4468 u63 63) u127 127),Z1088,Z1088⟩,⟨(R Z1920 u117 117),(R (R (R Z5782 u51 51) u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2535 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2611 u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u76 (R Z594 u75 75) 76) u80 80),Z3353,(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1125,(R (R (R Z4689 u50 50) u63 63) u127 127),Z1125,Z1125⟩,⟨(R Z1975 u98 98),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u126 Z2816 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z704 u80 80),Z3568,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5262 u50 50),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2175,Z6772,Z2175,Z2175⟩⟩,⟨⟨Z265,(R u126 (R u121 Z2992 121) 126),Z265,Z265⟩,⟨(R u65 Z849 65),Z3763,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1499,(R (R Z5449 u36 36) u51 51),Z1499,Z1499⟩,⟨(R u107 Z2274 107),(R Z7179 u75 75),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R u126 (R u121 Z3157 121) 126),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4236 u51 51),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u65 Z1704 65),(R (R (R Z5696 u36 36) u50 50) u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),Z7516,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2662 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z620,Z3384,Z620,Z620⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z4706 u51 51) u63 63) u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5856 u50 50) u51 51) u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u76 Z185 76),(R (R u56 Z2902 56) u64 64),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z720 7),Z3615,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1390 u75 75),(R (R (R Z5302 u50 50) u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2217 107),Z6809,(R u107 Z2217 107),(R u107 Z2217 107)⟩⟩,⟨⟨Z271,(R u121 (R u107 Z3047 107) 121),Z271,Z271⟩,⟨Z864,Z3854,Z864,Z864⟩,⟨(R u126 Z1546 126),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2282,Z7309,Z2282,Z2282⟩⟩,⟨⟨(R u71 Z364 71),(R u126 Z3201 126),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1041,(R (R Z4368 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u107 Z1799 107),(R (R (R (R Z5707 u36 36) u60 60) u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2401,Z7579,Z2401,Z2401⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2772,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z632,Z3443,Z632,Z632⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z4730 u60 60) u63 63) u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2044 56),(R (R (R (R Z5868 u51 51) u60 60) u63 63) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u121 Z2957 121),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z746 71),Z3651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5358 u36 36) u51 51) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6830,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 (R u107 Z3060 107) 121),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z3874,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1580,(R (R (R Z5580 u51 51) u63 63) u127 127),Z1580,Z1580⟩,⟨Z2295,Z7326,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z418 65),(R u126 Z3208 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1077,Z4440,Z1077,Z1077⟩,⟨Z1871,(R (R Z5748 u60 60) u117 117),Z1871,Z1871⟩,(R Z2451 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u62 (R u56 Z2786 56) 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z663,Z3528,Z663,Z663⟩,⟨(R u121 Z1276 121),(R (R (R Z5046 u50 50) u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6720,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u121 Z2963 121),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z840 65),Z3713,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1495,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1495,Z1495⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6850,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3121 u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z967 u84 84),Z3878,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5658 u36 36) u51 51),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2320 u46 46),Z7501,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u76 Z467 76),(R u126 Z3303 126),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1098 u30 30),(R (R Z4508 u36 36) u60 60),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1923 u117 117),(R (R (R Z5788 u60 60) u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2541 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2612 u98 98) u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u76 (R Z597 u75 75) 76) u80 80),Z3373,(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨Z1126,(R (R (R Z4691 u50 50) u63 63) u127 127),Z1126,Z1126⟩,⟨(R Z1976 u98 98),(R (R (R Z5837 u60 60) u63 63) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z2818 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z707 7),Z3570,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5264 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2183 u98 98),(R Z6784 u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩⟩,⟨⟨Z267,(R u126 (R u121 Z2996 121) 126),Z267,Z267⟩,⟨(R u65 Z851 65),Z3823,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2276 107),(R Z7185 u75 75),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u7 Z335 7),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,(R (R Z4252 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R Z1791 u43 43) u51 51),(R (R (R (R Z5697 u36 36) u50 50) u63 63) u127 127),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R u126 Z2384 126),Z7569,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2663 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z621,Z3385,Z621,Z621⟩,⟨(R u56 Z1197 56),(R (R (R Z4708 u51 51) u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5859 u50 50) u63 63) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩,⟨⟨(R Z190 u84 84),(R u57 Z2947 57),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z722 7),Z3616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1391 u75 75),(R (R (R Z5306 u51 51) u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2226 107),Z6818,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z291,(R u121 Z3048 121),Z291,Z291⟩,⟨(R u20 Z875 20),Z3861,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1553,(R (R Z5527 u36 36) u51 51),Z1553,Z1553⟩,⟨Z2285,Z7320,Z2285,Z2285⟩⟩,⟨⟨Z387,(R u126 Z3202 126),Z387,Z387⟩,⟨Z1044,Z4392,Z1044,Z1044⟩,⟨Z1814,(R (R Z5739 u50 50) u117 117),Z1814,Z1814⟩,⟨Z2403,Z7602,Z2403,Z2403⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u62 (R u56 Z2774 56) 62),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z635,Z3446,Z635,Z635⟩,⟨(R u57 Z1239 57),(R (R (R Z4732 u60 60) u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5871 u60 60) u63 63) u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u121 Z2958 121),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z751 71),Z3670,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5362 u36 36) u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6834,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3118 u116 116),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z3875,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R (R Z5597 u36 36) u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2310,Z7329,Z2310,Z2310⟩⟩,⟨⟨(R Z436 u75 75),(R u126 Z3209 126),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1079,(R Z4452 u51 51),Z1079,Z1079⟩,⟨Z1879,(R (R (R Z5752 u60 60) u63 63) u127 127),Z1879,Z1879⟩,Z2461⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u62 (R u56 Z2787 56) 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z701 u80 80),Z3531,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u121 Z1277 121),(R (R Z5253 u36 36) u51 51),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6722,(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u121 Z2964 121),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z843 65),Z3733,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1496,(R (R (R (R Z5407 u50 50) u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨(R u107 Z2270 107),Z6919,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u71 Z326 71),(R u62 (R u57 Z3129 57) 62),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u52 (R u20 Z977 20) 52),Z3879,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5662 u36 36) u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2344,(R Z7512 u28 28),Z2344,Z2344⟩⟩,⟨⟨(R u76 Z479 76),Z3319,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1100 u30 30),(R (R (R Z4510 u36 36) u63 63) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1924,(R (R (R Z5827 u50 50) u63 63) u127 127),Z1924,Z1924⟩,(R u121 Z2542 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2660 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z599,Z3375,Z599,Z599⟩,⟨(R u7 Z1143 7),(R (R (R Z4692 u50 50) u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5842 u50 50) u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u56 Z2829 56),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z716 7),Z3611,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5266 u60 60),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2185,Z6794,Z2185,Z2185⟩⟩,⟨⟨Z269,(R u126 (R u121 Z2997 121) 126),Z269,Z269⟩,⟨(R u65 Z853 65),Z3829,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5498 u50 50) u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7204 u75 75),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩⟩,⟨⟨(R u7 Z336 7),(R u126 Z3195 126),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,Z4340,Z1032,Z1032⟩,⟨(R u107 Z1793 107),(R (R (R (R Z5701 u36 36) u51 51) u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2393 126),Z7572,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2664 u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z628,Z3386,Z628,Z628⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4716 u60 60) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5862 u50 50) u60 60) u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨Z194,(R u121 Z2955 121),Z194,Z194⟩,⟨(R u7 Z723 7),Z3620,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1427,(R (R Z5308 u60 60) u117 117),Z1427,Z1427⟩,⟨(R u107 Z2232 107),Z6820,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z293,(R u121 (R u107 Z3058 107) 121),Z293,Z293⟩,⟨Z897,Z3868,Z897,Z897⟩,⟨Z1554,(R (R (R Z5531 u36 36) u63 63) u127 127),Z1554,Z1554⟩,⟨(R u76 Z2287 76),Z7323,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨(R u1 Z392 1),(R u126 Z3203 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4416 u60 60),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1869 u116 116),(R (R (R Z5742 u50 50) u63 63) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2405,Z7634,Z2405,Z2405⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u62 Z2780 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z653,Z3447,Z653,Z653⟩,⟨(R u57 Z1242 57),(R (R Z4997 u36 36) u51 51),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z6717,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u121 Z2961 121),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z774,Z3675,Z774,Z774⟩,⟨Z1447,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z6848 u98 98),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3119 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z964 u84 84) u87 87),Z3876,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5642 u50 50) u63 63) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2316 u46 46),Z7367,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z440,(R u126 Z3210 126),Z440,Z440⟩,⟨Z1082,(R Z4464 u60 60),Z1082,Z1082⟩,⟨Z1893,(R (R (R Z5778 u50 50) u63 63) u127 127),Z1893,Z1893⟩,Z2463⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u62 Z2792 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z702 u80 80),Z3564,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u121 Z1279 121),(R (R Z5254 u36 36) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6755 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u62 (R u57 Z2971 57) 62),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z845 65),Z3739,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1497,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1497,Z1497⟩,⟨(R u107 Z2271 107),Z6948,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨(R u71 Z327 71),(R u62 (R u57 Z3130 57) 62),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u52 (R u20 Z980 20) 52),Z3881,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5686 u36 36) u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2346,Z7513,Z2346,Z2346⟩⟩,⟨⟨(R Z491 u90 90),Z3328,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1102 u30 30),(R Z4536 u51 51),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),(R (R (R Z5831 u51 51) u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2607 u98 98) u116 116)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9495 ok9495)
