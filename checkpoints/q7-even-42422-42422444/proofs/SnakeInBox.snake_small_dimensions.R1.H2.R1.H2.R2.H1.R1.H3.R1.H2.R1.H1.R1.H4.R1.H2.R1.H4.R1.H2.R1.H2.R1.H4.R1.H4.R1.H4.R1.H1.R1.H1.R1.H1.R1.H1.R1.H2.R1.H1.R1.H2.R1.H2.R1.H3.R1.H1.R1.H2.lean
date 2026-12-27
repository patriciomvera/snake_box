import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s11134 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 14027423888) (lf 85767679016988) (lf 77978150488493595035746308)) (node (lf 1812111379) (lf 127558718603428) (lf 4832362550) (lf 1812111379)) (node (lf 126455515504774) (lf 3113076) (lf 8053850184) (lf 126455515504774)) (node (lf 12819325103) (lf 3457387) (lf 15972810840) (lf 12819325103))) (node (node (lf 10000375941) (lf 48934106603593) (lf 94563637657644) (lf 10000375941)) (node (lf 50031738724379) (lf 1908966) (lf 5772050486) (lf 50031738724379)) (node (lf 1351106279510409228) (lf 3244303) (lf 8053768276) (lf 1351106279510409228)) (node (lf 42336097181763) (lf 3219847) (lf 42336097181763) (lf 42336097181763))) (node (node (lf 1400971) (lf 122060489244826) (lf 94566053838892) (lf 1400971)) (node (lf 87971467526284) (lf 24696913968) (lf 1026922977675739194) (lf 87971467526284)) (node (lf 4362477613) (lf 3522869) (lf 8053932118) (lf 4362477613)) (node (lf 12101532535098123534404) (lf 8053506059) (lf 12101532535098123534404) (lf 12101532535098123534404))) (node (node (lf 1433739) (lf 193520556769312) (lf 6443040820) (lf 1433739)) (node (lf 15235113123) (lf 135255098540210) (lf 112156629106760) (lf 15235113123)) (node (lf 34638307581975) (lf 3539285) (lf 13960003622) (lf 34638307581975)) (node (lf 112713566560397) (lf 119854821228555) (lf 112713566560397) (lf 112713566560397)))) (node (node (node (lf 1597573) (lf 5704933443) (lf 85769960734748) (lf 1597573)) (node (lf 12013756563) (lf 61029808136231) (lf 7114063926) (lf 12013756563)) (node (lf 1333122667527847972) (lf 1958111) (lf 112156629172300) (lf 1333122667527847972)) (node (lf 175926223028256) (lf 3457393) (lf 127557308317784) (lf 175926223028256))) (node (node (lf 188423) (lf 66526426882121) (lf 94566053576748) (lf 188423)) (node (lf 102814874558611) (lf 1630363545429098538) (lf 8053751862) (lf 102814874558611)) (node (lf 95119165653132) (lf 3277083) (lf 126450683084884) (lf 95119165653132)) (node (lf 55531042054213) (lf 3441021) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 95118293082253) (lf 1826911) (lf 112155286749236) (lf 95118293082253)) (node (lf 12819112095) (lf 974931) (lf 112158239719488) (lf 12819112095)) (node (lf 11879694480) (lf 3408193) (lf 125352379449440) (lf 11879694480)) (node (lf 58829979639883) (lf 6443040775) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 1433759) (lf 7181459491) (lf 6443139124) (lf 1433759)) (node (lf 6778363941) (lf 958517) (lf 6443139144) (lf 6778363941)) (node (lf 1414162721943142426) (lf 3490139) (lf 13960085552) (lf 1414162721943142426)) (node (lf 112713499443340) (lf 125352379449355) (lf 112713499443340) (lf 112713499443340)))) (node (node (node (lf 1335443) (lf 14698569875) (lf 85769960898588) (lf 1335443)) (node (lf 46732801122309) (lf 860263) (lf 5771952182) (lf 46732801122309)) (node (lf 102815948431523) (lf 135255903944894) (lf 112158239883340) (lf 102815948431523)) (node (lf 13356277955) (lf 3391859) (lf 13356277955) (lf 13356277955))) (node (node (lf 1630343) (lf 66526963769417) (lf 94563772039212) (lf 1630343)) (node (lf 1286173) (lf 7449960551) (lf 119853210615862) (lf 1286173)) (node (lf 11745452199) (lf 3457321) (lf 126451891093588) (lf 11745452199)) (node (lf 125907840311429) (lf 3383707) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 112711552966797) (lf 53332690001951) (lf 125351036895284) (lf 112711552966797)) (node (lf 53330676293649) (lf 679987) (lf 8053751872) (lf 53330676293649)) (node (lf 3959857203) (lf 3260743) (lf 13959757832) (lf 3959857203)) (node (lf 120410416439491) (lf 8053653515) (lf 120410416439491) (lf 120410416439491))) (node (node (lf 2214731789) (lf 15504007363) (lf 7114244148) (lf 2214731789)) (node (lf 125905692565667) (lf 7986798679) (lf 8053751880) (lf 125905692565667)) (node (lf 104466155389082) (lf 3490145) (lf 127556100358206) (lf 104466155389082)) (node (lf 14966989007) (lf 774704905868115996) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1409392645) (lf 12544308436063486623764) (lf 918828887084285996) (lf 1409392645)) (node (lf 84023517546408279781031942) (lf 8121032805) (lf 8053653558) (lf 84023517546408279781031942)) (node (lf 1417261) (lf 3482023) (lf 119852807929940) (lf 1417261)) (node (lf 13624729795) (lf 3408249) (lf 13624729795) (lf 13624729795))) (node (node (lf 352267) (lf 1558297154224275482) (lf 94564443144236) (lf 352267)) (node (lf 1279039888305635340) (lf 24696963176) (lf 126451891093558) (lf 1279039888305635340)) (node (lf 1450033) (lf 3391797) (lf 7114326102) (lf 1450033)) (node (lf 126457193447558) (lf 8053489675) (lf 126457193447558) (lf 126457193447558))) (node (node (lf 1187975) (lf 122610177917086) (lf 5637668916) (lf 1187975)) (node (lf 2885984291) (lf 2023603) (lf 125352379449408) (lf 2885984291)) (node (lf 1387172460461703204) (lf 3391829) (lf 10067050518) (lf 1387172460461703204)) (node (lf 42336231399437) (lf 8053751815) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 14026940553) (lf 13134604255219359170596) (lf 125352379449396) (lf 14026940553)) (node (lf 125355399856260) (lf 13872496543863466164312) (lf 7114244168) (lf 125355399856260)) (node (lf 35738356244527) (lf 3457381) (lf 13556711498) (lf 35738356244527)) (node (lf 14027440332) (lf 981870486714056732) (lf 14027440332) (lf 14027440332))))) (node (node (node (node (lf 1106053) (lf 1728595) (lf 85768350105628) (lf 1106053)) (node (lf 10403094675) (lf 1044961022799544484) (lf 112155286831158) (lf 10403094675)) (node (lf 2617548809) (lf 2023663) (lf 125352379449416) (lf 2617548809)) (node (lf 12819325087) (lf 3285391) (lf 130857453863016) (lf 12819325087))) (node (node (lf 13221601413) (lf 66526426882133) (lf 94563771875372) (lf 13221601413)) (node (lf 85231410240267290920763402) (lf 1908964) (lf 119852807913526) (lf 85231410240267290920763402)) (node (lf 97318390292621) (lf 3277077) (lf 119853210615892) (lf 97318390292621)) (node (lf 46734412128323) (lf 3375485) (lf 46734412128323) (lf 46734412128323))) (node (node (lf 1663115) (lf 122060489179290) (lf 1026915281094344748) (lf 1663115)) (node (lf 6375612447) (lf 958563) (lf 1035930176930496570) (lf 6375612447)) (node (lf 532529) (lf 3359035) (lf 119854821277786) (lf 532529)) (node (lf 1663051) (lf 9329115190) (lf 1663051) (lf 1663051))) (node (node (lf 1695883) (lf 7181475939) (lf 8053653556) (lf 1695883)) (node (lf 1351717) (lf 991349) (lf 112158239719496) (lf 1351717)) (node (lf 1531963) (lf 3359067) (lf 11140792358) (lf 1531963)) (node (lf 114912724033677) (lf 9060679776) (lf 114912724033677) (lf 114912724033677)))) (node (node (node (lf 1335431) (lf 5704933395) (lf 85769960816668) (lf 1335431)) (node (lf 1220629) (lf 108203214782563847118798886) (lf 8053588022) (lf 1220629)) (node (lf 1400875) (lf 1958079) (lf 112158239785036) (lf 1400875)) (node (lf 1441187619047604256) (lf 3482023) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 1122439) (lf 53332287332425) (lf 94564443029548) (lf 1122439)) (node (lf 120407060603027) (lf 1630363545428901930) (lf 119852807929910) (lf 120407060603027)) (node (lf 96768634421388) (lf 3440925) (lf 7114326100) (lf 96768634421388)) (node (lf 55531042086981) (lf 3473789) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 112710479126669) (lf 53332690034775) (lf 5637586996) (lf 112710479126669)) (node (lf 10671579287) (lf 974899) (lf 5772050496) (lf 10671579287)) (node (lf 11879678096) (lf 3440961) (lf 8053932128) (lf 11879678096)) (node (lf 58829979607107) (lf 6443040779) (lf 58829979607107) (lf 58829979607107))) (node (node (lf 1695903) (lf 15504023779) (lf 125351037141044) (lf 1695903)) (node (lf 6778429477) (lf 2023543) (lf 125351037141064) (lf 6778429477)) (node (lf 102816351084699) (lf 3211615) (lf 122057602613296) (lf 102816351084699)) (node (lf 114362968211596) (lf 125353654681700) (lf 114362968211596) (lf 114362968211596)))) (node (node (node (lf 1597587) (lf 119860928987282) (lf 94566053478444) (lf 1597587)) (node (lf 10182981046450943836164) (lf 8121032805) (lf 119852807815222) (lf 10182981046450943836164)) (node (lf 102816082649251) (lf 3195139) (lf 1026932873280389196) (lf 102816082649251)) (node (lf 13624713411) (lf 3424627) (lf 13624713411) (lf 13624713411))) (node (node (lf 79174032212100) (lf 1794139) (lf 94564443127852) (lf 79174032212100)) (node (lf 18143888236565) (lf 16040911055) (lf 119854821228598) (lf 18143888236565)) (node (lf 12819226795) (lf 3457325) (lf 8053932116) (lf 12819226795)) (node (lf 112163408068740) (lf 85769960259595) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 7527046280383705464964) (lf 12913148743045081579550) (lf 7113982004) (lf 7527046280383705464964)) (node (lf 10625612834976808796176) (lf 13651122103079349665842) (lf 8053768256) (lf 10625612834976808796176)) (node (lf 3959873587) (lf 3408201) (lf 114358336815112) (lf 3959873587)) (node (lf 927853687049044106) (lf 9329115208) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 9731940489) (lf 15504007331) (lf 8053768244) (lf 9731940489)) (node (lf 125905692565637) (lf 7986798647) (lf 119852807929928) (lf 125905692565637)) (node (lf 102816283967642) (lf 3514795) (lf 13960249412) (lf 102816283967642)) (node (lf 13893198023) (lf 981870486713958428) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 9463472261) (lf 12544308436063486509076) (lf 94563637575724) (lf 9463472261)) (node (lf 86871553228934) (lf 8121032777) (lf 112155823800374) (lf 86871553228934)) (node (lf 24741897609229) (lf 3383707) (lf 6443155540) (lf 24741897609229)) (node (lf 14161633475) (lf 3449251) (lf 14161633475) (lf 14161633475))) (node (node (lf 614411) (lf 1558295504352788506) (lf 1026915279752052780) (lf 614411)) (node (lf 87971467575444) (lf 202317522337840) (lf 8053932086) (lf 87971467575444)) (node (lf 4362477613) (lf 3424565) (lf 8053850198) (lf 4362477613)) (node (lf 40136939708425) (lf 4832280583) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1302673) (lf 193520556818520) (lf 8053588020) (lf 1302673)) (node (lf 11476967587) (lf 1859795) (lf 126451891093568) (lf 11476967587)) (node (lf 1387172460461703188) (lf 3424597) (lf 13959905306) (lf 1387172460461703188)) (node (lf 182524098199620) (lf 8053751819) (lf 182524098199620) (lf 182524098199620))) (node (node (lf 11879587985) (lf 13134604253569890156580) (lf 126451891093556) (lf 11879587985)) (node (lf 125355869642884) (lf 1693419988264583272) (lf 8053768264) (lf 125355869642884)) (node (lf 35738356244511) (lf 3408231) (lf 1704024) (lf 35738356244511)) (node (lf 114912791199888) (lf 85769960554524) (lf 114912791199888) (lf 114912791199888))))) (node (node (node (node (lf 1204357) (lf 5839167571) (lf 85769960718364) (lf 1204357)) (node (lf 14161191059) (lf 125909249589412) (lf 5637668918) (lf 14161191059)) (node (lf 3288653833) (lf 2023647) (lf 126451891093576) (lf 3288653833)) (node (lf 35738356162593) (lf 3408241) (lf 114362363347012) (lf 35738356162593))) (node (node (lf 11074183301) (lf 53332287348809) (lf 1026915279751872556) (lf 11074183301)) (node (lf 102815008792731) (lf 61030076604459) (lf 6443139126) (lf 102815008792731)) (node (lf 96768634470564) (lf 3277079) (lf 119854821228628) (lf 96768634470564)) (node (lf 46734412161093) (lf 3391869) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1155085) (lf 120410617757850) (lf 94566053920812) (lf 1155085)) (node (lf 6375596059) (lf 958547) (lf 102262635315258) (lf 6375596059)) (node (lf 11879694508) (lf 3522875) (lf 1026940569861783642) (lf 11879694508)) (node (lf 58829174317131) (lf 8053587979) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 1433735) (lf 7181492323) (lf 112158239719476) (lf 1433735)) (node (lf 29140078338083) (lf 958565) (lf 5772050504) (lf 29140078338083)) (node (lf 1414164371814629418) (lf 3391835) (lf 114360350081062) (lf 1414164371814629418)) (node (lf 114362968260804) (lf 8053850123) (lf 114362968260804) (lf 114362968260804)))) (node (node (node (lf 1597575) (lf 6107619411) (lf 1026906485001322524) (lf 1597575)) (node (lf 46732801122323) (lf 9076870067985174806694) (lf 112155286896694) (lf 46732801122323)) (node (lf 58827831877675) (lf 1827007) (lf 112158239801420) (lf 58827831877675)) (node (lf 175926222913568) (lf 3506545) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1237127) (lf 66526963769429) (lf 94566053642284) (lf 1237127)) (node (lf 120409073885339) (lf 1630361895557480490) (lf 6443155510) (lf 120409073885339)) (node (lf 11879702699) (lf 3490077) (lf 8053850196) (lf 11879702699)) (node (lf 46734412128261) (lf 3506557) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 95118293049477) (lf 53332690034719) (lf 5771804724) (lf 95118293049477)) (node (lf 1318945) (lf 811091) (lf 6443139136) (lf 1318945)) (node (lf 1466419) (lf 3522881) (lf 125352379498596) (lf 1466419)) (node (lf 120410416455883) (lf 8053653511) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 1695919) (lf 15369789635) (lf 8053751860) (lf 1695919)) (node (lf 29140078338053) (lf 8121147479) (lf 126450682986568) (lf 29140078338053)) (node (lf 104466155454634) (lf 3244383) (lf 127555160834096) (lf 104466155454634)) (node (lf 6375989323) (lf 8053932043) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 1597603) (lf 48933972254741) (lf 94562295398444) (lf 1597603)) (node (lf 10537312403) (lf 7047258185) (lf 6443040822) (lf 10537312403)) (node (lf 783720904639398026) (lf 3227907) (lf 1035940072535146572) (lf 783720904639398026)) (node (lf 14161584323) (lf 3252619) (lf 14161584323) (lf 14161584323))) (node (node (lf 106507) (lf 52232909840411) (lf 1026915279752036396) (lf 106507)) (node (lf 15944730714125) (lf 16040911023) (lf 8053850166) (lf 15944730714125)) (node (lf 12819226791) (lf 3522861) (lf 119854821228630) (lf 12819226791)) (node (lf 56630687899719) (lf 94566053412875) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 81605370723245044590002182) (lf 14967070927) (lf 8053506100) (lf 81605370723245044590002182)) (node (lf 10805829789) (lf 2023651) (lf 119854821228608) (lf 10805829789)) (node (lf 12550824099) (lf 3457357) (lf 13959790604) (lf 12550824099)) (node (lf 981897982156300426) (lf 112158239719435) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 10805715085) (lf 55531981545509) (lf 119854821228596) (lf 10805715085)) (node (lf 94569074278532) (lf 7986667575) (lf 6443155528) (lf 94569074278532)) (node (lf 1564735) (lf 3391845) (lf 13288276038) (lf 1564735)) (node (lf 14966972619) (lf 85769960456220) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 11074084997) (lf 52232641372183) (lf 94566053494828) (lf 11074084997)) (node (lf 10067542152) (lf 991337) (lf 112156629106742) (lf 10067542152)) (node (lf 1351106279510458404) (lf 3195149) (lf 125351037157460) (lf 1351106279510458404)) (node (lf 15235375299) (lf 3473785) (lf 15235375299) (lf 15235375299))) (node (node (lf 1155211) (lf 120410684874907) (lf 94566053756972) (lf 1155211)) (node (lf 87971467575436) (lf 24696963120) (lf 102262634971194) (lf 87971467575436)) (node (lf 401453) (lf 3473717) (lf 125352379449430) (lf 401453)) (node (lf 57729259986953) (lf 4832280587) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 1433745) (lf 1585320401457315872) (lf 5637734452) (lf 1433745)) (node (lf 11476983971) (lf 1859763) (lf 8053932096) (lf 11476983971)) (node (lf 11363716796102272647188) (lf 3473749) (lf 96768029491236) (lf 11363716796102272647188)) (node (lf 182524098199564) (lf 9060679766) (lf 182524098199564) (lf 182524098199564))) (node (node (lf 14027202705) (lf 128108474179749) (lf 8053932084) (lf 14027202705)) (node (lf 6912663591) (lf 1693419988264583256) (lf 119853210615880) (lf 6912663591)) (node (lf 35738356211759) (lf 3424615) (lf 14899871838) (lf 35738356211759)) (node (lf 114912791199888) (lf 85769960620060) (lf 114912791199888) (lf 114912791199888))))) (node (node (node (node (lf 1335429) (lf 6107603027) (lf 85768350122012) (lf 1335429)) (node (lf 10403111059) (lf 127558718357668) (lf 5771886646) (lf 10403111059)) (node (lf 7046832165) (lf 2023615) (lf 8053932104) (lf 7046832165)) (node (lf 175926223028272) (lf 3441009) (lf 114362497564742) (lf 175926223028272))) (node (node (lf 13221666949) (lf 66526963769431) (lf 94565114052652) (lf 13221666949)) (node (lf 120407194837147) (lf 1630363545429098570) (lf 125351037141046) (lf 120407194837147)) (node (lf 96768634470540) (lf 3244315) (lf 125351037239380) (lf 96768634470540)) (node (lf 42336097181701) (lf 3416479) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 80999653353768227677749252) (lf 999919527894007962) (lf 4832280628) (lf 80999653353768227677749252)) (node (lf 6375596055) (lf 974947) (lf 8053653568) (lf 6375596055)) (node (lf 97318457409680) (lf 3375425) (lf 119854821359706) (lf 97318457409680)) (node (lf 58829979623499) (lf 9060401224) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1695879) (lf 7181459523) (lf 5772050484) (lf 1695879)) (node (lf 3557138469) (lf 958549) (lf 119852807913544) (lf 3557138469)) (node (lf 1414164371814629402) (lf 3473755) (lf 111062486171696) (lf 1414164371814629402)) (node (lf 114362968260748) (lf 125352379449351) (lf 114362968260748) (lf 114362968260748)))) (node (node (node (lf 1335435) (lf 14698569923) (lf 1035913684256079900) (lf 1335435)) (node (lf 46732801187861) (lf 1908841) (lf 5637734454) (lf 46732801187861)) (node (lf 102816082665643) (lf 16577716415) (lf 981896877006602316) (lf 102816082665643)) (node (lf 5033746499) (lf 3359091) (lf 5033746499) (lf 5033746499))) (node (node (lf 1368199) (lf 66526426865737) (lf 918828890037256236) (lf 1368199)) (node (lf 8043618172539877081226) (lf 1957999) (lf 8053768246) (lf 8043618172539877081226)) (node (lf 16040468655) (lf 3211553) (lf 125352379449428) (lf 16040468655)) (node (lf 125907840311491) (lf 3539325) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 112710479093893) (lf 53332690001999) (lf 119852807667764) (lf 112710479093893)) (node (lf 53330676293661) (lf 811059) (lf 7114227776) (lf 53330676293661)) (node (lf 3691421747) (lf 3547567) (lf 11812118576) (lf 3691421747)) (node (lf 120410282221763) (lf 9060679752) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 7600842271574581133446) (lf 15369789603) (lf 6443155508) (lf 7600842271574581133446)) (node (lf 55528894341157) (lf 8121147447) (lf 7114227784) (lf 55528894341157)) (node (lf 104466155454618) (lf 3408225) (lf 12751405118) (lf 104466155454618)) (node (lf 14027448523) (lf 9329115242) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 7158066364012550996100) (lf 12544308436063486623812) (lf 94562832269356) (lf 7158066364012550996100)) (node (lf 10537312389) (lf 860261) (lf 7114129462) (lf 10537312389)) (node (lf 837765199679471754) (lf 3260675) (lf 112158239965260) (lf 837765199679471754)) (node (lf 15235326147) (lf 3375481) (lf 15235326147) (lf 15235326147))) (node (node (lf 221195) (lf 1558297154224275530) (lf 94566053740588) (lf 221195)) (node (lf 1279039888305635348) (lf 131407076245678) (lf 125352379449398) (lf 1279039888305635348)) (node (lf 16040452263) (lf 3375413) (lf 125351037239382) (lf 16040452263)) (node (lf 98531217821735768159698950) (lf 9060286516) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 1187979) (lf 14967070879) (lf 102262634922036) (lf 1187979)) (node (lf 10805813393) (lf 2023635) (lf 8053850176) (lf 10805813393)) (node (lf 12550824083) (lf 3490125) (lf 9932832788) (lf 12550824083)) (node (lf 981897982089117834) (lf 9060483156) (lf 981897982089117834) (lf 981897982089117834))) (node (node (lf 11879456909) (lf 13134604255219359170628) (lf 8053850164) (lf 11879456909)) (node (lf 125355869642914) (lf 2023655) (lf 125351037157448) (lf 125355869642914)) (node (lf 35738356244535) (lf 3424613) (lf 13960298570) (lf 35738356244535)) (node (lf 8781650092566125297862) (lf 85769960472604) (lf 8781650092566125297862) (lf 8781650092566125297862)))) (node (node (node (lf 13221568645) (lf 53332287348821) (lf 837764096744439852) (lf 13221568645)) (node (lf 1269787) (lf 860233) (lf 112158239719478) (lf 1269787)) (node (lf 1351106279510458380) (lf 3211535) (lf 7114244180) (lf 1351106279510458380)) (node (lf 1613893) (lf 3506553) (lf 1613893) (lf 1613893))) (node (node (lf 1269899) (lf 122060489244874) (lf 981879284820557868) (lf 1269899)) (node (lf 86321998758028) (lf 202317522337840) (lf 102262635036730) (lf 86321998758028)) (node (lf 35737416605713) (lf 3506485) (lf 126451891093590) (lf 35737416605713)) (node (lf 57730333745221) (lf 9060679734) (lf 57730333745221) (lf 57730333745221))) (node (node (lf 1695889) (lf 193520556818464) (lf 5771952180) (lf 1695889)) (node (lf 12013887651) (lf 1728691) (lf 112155823800392) (lf 12013887651)) (node (lf 1387172460461588500) (lf 3490133) (lf 114360215863332) (lf 1387172460461588500)) (node (lf 182524098150412) (lf 119854821228551) (lf 182524098150412) (lf 182524098150412))) (node (node (lf 1543675923) (lf 127558718603460) (lf 102262634922038) (lf 1543675923)) (node (lf 95668720124038) (lf 1693419988130267224) (lf 119854821228616) (lf 95668720124038)) (node (lf 35738356211743) (lf 3359083) (lf 14898937944) (lf 35738356211743)) (node (lf 14027440272) (lf 918820093944234012) (lf 14027440272) (lf 14027440272))))))
set_option maxRecDepth 524288 in
private def p11134 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14e611185388c330a4c17f4605869e0c5c1cc85ad0c0a0bea272c227046213921a5c34b0319062e1ca818a8c2f036c142461580ca005a309c1b101e60a12308c5ad02b5183e17182e708d918360d881ea876f000c1db460b82861722304c12d0291174e17285d28c0f08ac116821f09f5174e13185be85ff0e8c17f4589845608b42314587844e063a063c0cf016900a606380288033020400c43dd87ba014c2c2c0070012045403681b88acb0b3411d4553815a090a266c0ad07c7090416f817287bb017402f8115002a06e21cec2c1073a0bfa1ebc1ab04f509ce14f829d0a050656170819503a709cc00b41bd845a0c920ddc0dd03a5040e08184cd0446135a081c21f044e134207ac207042d02d62e98260813303d4142409380e2026200cc019016a024a018c34102bd000e1ee83e300ce016401583d7045e154c1ee83e307ae08bc018806700b206f40dd858900ce0164017800303fe040c2b241bb8376019c02c81ff0b0900c61ee83e300ce016401883d7045e161a302c2cb02b50e5e17c82d3072d154e0ff85528abf09ac14041038206157a2c3c1ff0b0d16260ff858887bb019c02c83dd03fe15ea001c27d00050f76118822507b9180e02881ea86730ce40ac4601840a085a0c3c14f030d17fe1a485f3828606321c8c5f302b10e361c8838c81f302b405d40038006002c07c419d833a0b82012c02505090d9e1c0836682970dfc19b40c98192052a2fec2b104ca0a9a2fdc051024d17be17485ee8bcb0ba42f245f985e6099419045f7838e15da2f0c043007e090a031c06300ae010c01e85e08beb174c12e45f386f20cf22f8c14f02b517be19d82008bdb098c13c45eb85de17a617183a3053a0bea2f3c20704310d861a083608bcb0cec0ac438986660c6415c42bb85760cca154c3890551178e199831905790e7e1cf85928bc307fc0f345b78b6e0c5a2efc5c5042d0c96171832481bf037c07082e08bbb055417080e102e5176e03e81fc828f04b40a34239840e08e213dc26304f517660a5806f007e05ca2ebc3a30b2517560a085a0873b0c641ce45d386e20e3a0a5c041026601ba044c089015d032e0658087013505160a5805d02890d2e2d6834a8ba3014406045cf840a087c10c45cd85ce0cca2e5c2e9066517261998319058106ce01181e1032606ca2e3c14f068205622e2c35f071d170e02885c1815a02fa2dfc33307020ab22dec36f04b516ee05682408b7309bc00b45b786b608621d8c14305810ebe1638276875b09bc1368016823f050408f43ab8446063a1c4c38106650cbe174834702a20ca40b4432587460be210ec38904390bf60a88168843b00ec01a81dc831f0e8c17e40b9861e05ba01bc037006a033c05c40d3840e08ea04cc0d3065e011a014c029043a063c192809884b308cc12c43a9832a06ca1d3c207046d0e9603e8148865f0c74197416582a205920c3c15906720d240c3439b82a6059c194834686470c8c0004395869a0c020cbc301069a06220cac197032a0b821c9c38f07230dc412d438b83b60e261ab838e83db081c0d28216831f07b40c7427b85ca09ea051c0370145011e01a8046813300a404c415d85d205720adc2e902b5057e174815e84370b9c10d421985ce08620acc2e902b10bee17182fa85ff0b8c17f421785ce085a13bc2e504ed09e6172827886fb0e6c1c9437787360df21b9c39b06ed0d3e1d38388862b0e5418a434d869e0d321a2c34f06890d061a78340866b0d3c19a437186e60dc21b4c37306d10d7e1b9835e86af0dcc1ab432d86e60cb21c0c38b07010d561c5835486f30e2c1bc42d387620b4a1bfc3b106fd0c061d78300871f0eb41804389874a0c02199c3ab06010c5e1d4830085a70e3c1694001862e000218ac31500010806174838883a701041004053807a014a0dcc04303a5045e0208116822b010408a409b805a026a039c031037100ce1c583328037006c0398032870704a403b814886470e0c19141d5808607520ebc04303ad040601781008627017c0a44191874e0e4416940fb832206ca02ac00100aa03ec18945b5841a092c11c45b180d216c209dc13b031916c602d81488b4701ec0a4459b85f60e8e1808399074e0e92198c33d07160cc21b2c3a706c90e860a1818686b30e9c1ac434385d205440ad431b86360d0a1c4c15102b10ca61d88342863b0e8418e432185a60c042cd838e836f0c8402a418f831e08740db401d803a00ca07fc02f01fd0c7e1c1832881f70e8418f40f781ee001c07d42bb85760c6618c8388803f007c2d1434787460c02057c03f015d0ce61d3833884bf0c0412f85b107490c6e18d83468b670d642d8c3a706dd16960ad833b8602169419d42fd85c60bf21c9c39305a50d6e1cd835a86c70ec41b145af82de05c40aa811486570cac2d6c39b06750806098811483f307e402f82008b570b9c1108205042d0d460b781730082036c0998114864b0d441c183248b53018c03380168b4f0c041bb85a587360ea2042c085042500ce01580328b4700ac03c80328b430c040c383a5074e0d222cfc1c7046e167618083630b370ec41d142ab838e0aaa2ccc2e305f609e41bac399074e0dd22cbc11d06020ccc1c583aa8b2b071c11d459385c60bbc17e459185c60bf416581588b1f0504160458d82a605dc0b2458b8282047217cc2e305f1) (ReplayFast.packedGroup 6 0x96c0668249017a0f8c1ee824280eb0ba421b84d100ea12a204dc05305d20004056844109ae05041a78317069216b40ad84b4810b07d40dc4081811602ea03ac14f02820d3c2d283490c85014e000800d00b201d41748053062e18e41ad8483090e120403fc1a50b5501d602986390909014e17480ad0aa20c04045834d00a602ec00380cd022a062416f8175048a16140b84073805a11ba033c14f0b4900b617683aa804b053c18b85ad0c8900060068001005200b4232846308da11d423e8207038e0092016c001001a00a4307802d00ce175c22740678c1e019c03985d7088d01ce10381a5004a03d40e3835f073e114a033c5d7089100b600080290c1e0e8c2c9844a800300340004025834a085c0ed801986aa0d72000c1630162006400082e9004a0d3c1c7830106de0d5c1af8341005a13fc259854707be0f8421f850f045606942ef821b0b5602d412d81db0412082c04880c3038a094c033836c805b0ba41808341071e0da41af80b1005a016410382e902c608642dc808d012206940d1849907a20f3421685070b3e165412680a3064e019e18a80e50c4900b610382e906020d041a78385085e145c271849f0456053c2dc85f9033e145413584c90c4a163c0718634804b0ba41168025005a0d3c1cc8593045a0ba4249838f034a0d7c10b82c90b8900b60128207045a0ba40b1834f0b720e3c1808639073206b40d281a306be0da41a083bd0776125c20b82190b2a167c046824d01460c9c2c880e50629009611682e9066618e418c8419091a0a6c2c784828003019c174830106820e3c1b48075045e186c01284e109fa10ac1e483cb038e053c177820701a616940ac859f0642020404880e5018a099c000401980e60ba41c78357005a12a429284f10a660f6421b83db0a16053c0e381db03ba069c0d082e906020d042d2815901ca046c070808106460062016c07f005a128c31d84e6805b0ba41a78399068e0dfc1808341071e0d5c0428231091e13bc0a782ef038e056417d80e3051e026c0cf828304d617f4016409b838e076a042c639091e106c1ce848480ff126c31d84de80e70ba4284852d094a13a4291852b05de071c0c7838f069e0d5c1cc807305f50006051831f000101d6174838f06be18e424e849503da12c2039c1bf03b501a62ce823880a702ec05f807500a5019e28885010a960694324404b86020d040ac82cb031d00be0d78284805b13b411885288057013c30640098012013c0d881d6805300a4231865508ed00a6014858904621172014c461045e11a2012c4a5045e1252006c00d015a00a4186816f02e20b7c16e8157008209142ee804f0362009405f40298192154a006c00d035e06c4014808500c6000c0aa86510056004406d81950541000e02c83b700060f1c30883ce80570554328816d060e026a014c00d005200ac016809c805306bc0d8864f00b20554328801101360bdc1828307060601cc017865302da01a405281130096030406b806f0af607bc2ab85590af215bc2bf85750b02158c03f8161051200a2025c04b0366078c0fb806e80b3016430384e500cd026e00882130c9500be01781bb013305540b64059813213d402c40998a3614b411484e880cb00fc0078114801b003403240598a02088429d400d80b20032032c09900c901a6065809b00d216ba032c1d703ca00f402782d9060e01940b641e583ae0d4401e804f0c961942033c521044a13c2006c067001a07fc0f240658c2e0194089865086a30b6c16f8213050a02a41a84099802a002413680988cab0894239444d85de0bb422642ff85c60bfa329c16f02e201040aa416182ea05840b681bb0ac519460aa801701520452324c6490a8505560aa8157002d193e01f803d017d169617485a48c2b050422241d783ae07a22eec0ad039e0c1418685dd0c2a16ba326c34706c61652325c15504de0b82324c2e90a22191e19981c706aa076a322c0e702b1161e17785868477027c11d462b8c5601ba0adc14f02b6190e0c68641811618fe06680ba8c7b039c312439d82820a6c1ce463b846218e617785c48c6f033405a4635851e0a0a0cac2f703290e561ca818c8c67189425d461185da171219cc59907320b3c19c439185960e4227cc227046213e22b0c43f0c4e12ca08ac17302de04cc08a455185c61842082c561020a1542308c5c5062e0b2c30845c785d2171a30bc617022918a609c86288c630834290462f840a14d2316c2e7069d185e13786168b73081c2ef45a7813e05c228ec0ef0b4d0a1e1438281036216e20f0c51d0a4d03260e680ad099a090416d82df06a205bc142813303c2045405e862b0016032227ac223045e13d22efc2e70bbd18ae02580d7017918a6066818c8c4f03bc312c14f02b106760cd819c806300c41804623844608b429b45c78b8e0c02200c227080114360678196855b087c286414b82960ab22e2c2e9031d0b162e2821a83e70b142a44199833207cc0dc44078446101a2d3c2630b4e09e20f5c1ef03fd075e0eb81ef03d5188600981d68c3f0b8c17284788c3b0bb42c345bf8022004c08b806d03ad1596034806b0c390bf604f82fc858708141be400d801a0b0a28ec2270a390b1610f853c8587019c0eb40e181c20b0c16282ad06ce08ea070c3470b7e0d8c2b240db81c2036c140461d822e00540eb461b845a)) (q (ReplayFast.packedGroup 6 0x56a076c00301d90556001815483a7000c14340c580061762037c00300dd005e0018016803f16cc062400b803e002a0abc0cf0be5032e147860a812f0c5c2d686250be2038c04581e50ba204e404b401f83a6032c00f81570212118a0abc2ed0446055a00fc4fb0526007c22f416180b205820d5c2af0355072e0288195017e070c11d400b89d613c4005845c837f0144094401f86660de400f83af0395007e00f82150c31032e0eb8503037e0bfa012c02501960c920dfc1bf0a05026604c82b88383000c26685bb0222070203dc07b0c1107be10281cc83db0ac40f141e580a204aa013c2b10571008e013802283af0a5c13941c18422083c00b407d874a01b403e81fe836f01440eb417d844216ac0db81c082e70a7c1604109852e05ca00fc2e30c09006e00f801a816f09ac14240a1819a065a008c0a1011e05f405b400580220014084411b85d2046a09ac2e305d211d2080c1350201078e23e847105da17a20edc08f043502de04780b6839f073c0d781e883a70b9417384ea81c30a4407041cd85ce16da059c0b30be9072e171859a835705d4188417381d605ca04cc38706ee02620b9c2e906660c041bc834102e609e2091c21f0245008605e80210175051e17485a0824708140d5821680d30b9c034407780ee048c0a34117825e0ada06fc0df022d072626883fb011e116a0dfc22309ed06f604785a48377092c1c940c9838e032411b4193808200fc0b8401584d60052005c299001503a623c80e9082505ce16781588207102c047852c81b70544086816881330bcc06d404b8662040a00ac0dd0519003e0888172801703ac0254007802a003c0058007013104c607380e908f101e617782ed0921006e03c81ff003607e40f781e881bb037409880fe810b064c0424137826e0402025c1bb058e012a0ddc33905f5006610f81db003218020dcc10f000106de1ac835283670d0c1b085ce81730b6416b80ad017216ea0d8c0ad02dd069e04785f082cf05440b341a182a20b4a0cac05103d1063e174861e831b0d2c1a1418985ce0b120c3c0270751039617480e482ff043c0b8417d86560d0a0b2c26f01e20a020afc0ab012a02fa0adc0170152194a08ec10d023904fe085816481db010c09f409b815603b202dc05b013504fe0c9801682670ba4307411388b6039c2144109842202ac08480850489042611f8241037202ac2d44081810218bc29240a7814e0902081c0e7021103be02881e681db084412040e582860aea069c14308b5032e065822f044613ca065c5190452139a04bc0cd07290206103863080e70b8c30e404f8116019a025c39104f100b613881d2804b0bb417784aa8003013c000802500e6149c171802d0a6d0096039804f0002009402582e3005a10ea025c0730002013c01282e3045a175c22880e70095009623584a705c6009421a4073809e0004297800108f21524221854d05ce01cc2a2834f06920c5c2d6838f06d213641f483e7096e053c31285a501da0394045808d028217540c6817d02fe033406880bb013e044c069407385ce0d3c1a4838f06e20d7c18b84d907d20f9c056853d096e087c10285cf0236022c048808d04ce09a405d8315019a062412e818d02fa05fc127813f036d013e0278081012e01cc1728317005a16b421c8627095901ce0278081012e0b94039409785ca152c2208477052e1472040c52b0a5a10cc23481950a35013e06582e5009e08b430c404f81960b940278081062e16b41b98097043e150421e80ef04f608540af409785ca020418b85ad0ac2025c2dc826304ea18ca04bc2e5062e16b41c7835f0ac2081c10c808b012e189408d80ef0879025e25781330496027c31f85f481030b9423984750b120e3c125835f06d217d411c85cf019a019604f8080809f040c06580ad031e013c25d84450c2a053c077818702b60562027c0cb031e0b9413183170b5a0dcc02780ef087a025c20e404f815a032c1eb8625093e0f0c1df806505be013c122418f85ca1154239858908fa0bd410282630bbe0c840d5814d00ca1192081c0cb020608b4172818f0342108c213841505da0814131814f05260e5a0d0c2e5052606f428e82ef0911063e22681568207032c17284d309ba116c1028263062e046c24540cb8206063c065419581de098c14982ed0b31063e1728161044e119c28f8431052614720b0c2e50c310196056806481970b94290843708da03bc065814102c1032e04f80ad019614920b0c4a9030e18940adc175067a05c4019810b0239040e26884cb08b21084267810305da03bc14982f906ea17b20abc2e5031d04ce25780cb0965013e05681cf009e055208dc14f05ea0df204bc14f05ea0b0a027c097009e02fa08ac29f0c15044e0e481cb00a9038613282f30562036e07e828a819716742da40658196019408a817302de002c09981830c55032e12a81cd048503261b382a6818b092c12e40a3827a0afa04dc06b03f501d60a085e28047008c05f4053834a177a006c2e900490006006800100a6183c03a846d08ee1624051407580020034029860f00ea026c11680a28137112c2c3846680eb014c234860f00e5014e174800d000202b4029809b00ea0314269821f014503160068001015a014c04d82e900ea0d3c1a480a3043e10f42578141029e063432085a481470d3c1b780ad016a) (ReplayFast.packedGroup 6 0x39c26382e9060217bc2ea8597068212fc0ba810b00720562003c03b07fa131c17483d3007a12fc180834d066a002c001842d015e175409d8175019a001c04580e70061001e06080bb01f20114054811f0242042c0718007005d00f601d83fd0016000c126842c807700ec04784f08077118c0338498804f04240f1401380f2004a00cc24b00d202cc0f740138026115417b813103c607b406b4013802600f425a401382260bdc09880590266004c07b82050422012c00c80ef068e041c13280ec80330bdc09880f705b2058c05c80f5049608dc0a280f3061e15aa009c11305ee04c402c80130b9a0c641488055004e07a2009c01302260bdc09880590266020400c82b104ca00ec04c847e803302c408c82f702620b5c04a8305047e070c14885170a8202d41c9838f0b9200641288357028606b404981dc812b145c17b8131052215040dd817d0049020600982f70262016409982eb0172020404a85410a8e0a4412581b50286137204ac2b104ca02540a7819106f6038204ac4af0966032424f401382260bdc09880590266044407b82050422012c00080df069e0254009838501450446089811100b2000c01e84af07ee0814108411385ee04c425485330562035a088c109007a12da082c1050ad1041e17881a0820308c407ec22b0a490026174800881bb01e426840558b4a0b440e64035806a015201dc2e90075009627f829d004900ae015831b03ed028e14880a2807b0bdc098829105b200f408080dd026e05b415085710026160a025c3f700960fc207bc4af009610f207ac4b3009610fa079c2e9071e0da42da809f02de03be20f804b08fd03b625d81e300961112074c0790261022617b82d5047100ee2f781d307120e1408382bc807305340b64037811600aa01ac079078a00d41d98039071e0cb401b83e480730ba41dc403587820ee401a83b505d200ec01c83ed0ba60fa4001821d07a900d61e28035007218f419e8033023d005e044809c801f005c0aa800e81bf08dc06f85a10225037e11b83330b4200cc08e842881af099404c40c5818a05b206ac2e9028e17bc180813901c60d1409f812481a304a4060409985220262057c4c7028210b2055c35906ca014204ec07908ed025e1748096812b107410d84288113019c25a408781a2098201ec0fd0079014610380f48057014401581be8107083c10f407d8a5a17ac252406380c60584133807d028a0a8c2b6407d853a018e0a2823701ee03a42ae403f80f208da01ec0590ac500ae05f810b05f9006e1a18337065205440df81e5021604e40b4818d013e033410440138562056a004c2650449000e00d85d10412020c00181bf0bf603cc078807d01d9000e001801b0ba20824041803f00a2002411381af039e06540ce816b0aca0222004c01b0ba20824041803f03ca004c00481d7050a06bc00b81110079004e0f2812d0036082400180ad01de037a001c01b0ba20824041803f05ae0b6416a86130056000c009403d8b6202ba015c01b0ba20824041803f044e085416a861305b20b5c001c0030541006e02880d5003600ac30181e7007a06bc03180bf042e03c411380a9015604f42df806d0b4617ea031c01b0c0606bc01e809502a5006e00d80d7024e018c0288165012a02fc043809c824f018c06b821700a209f4113815f036d035e06b8051035e049a0adc07909ba12ec0bb84c482a7089c10b413d82ce073c0e54131827a04c423d413d82a604f40ad831682a7054c2618001027a136c23d834f06020d241a081fb0971054e26d847b02a612e40bb819785d201961a3819706020ca4066806482a7103c0a9847a80cb0d040324131881e12e40a7813082b70d6c11641538972054c098413d85d211ea098c1bd0a6103ae11e83f681930834064402f801200ba074c0e90262110a074c0eb01d100be0eb802f02b5012e148813d01fa012c31e4267828604f4212422781e603c400b42138426089a01ec03d0086079a029c2050442014a12ec2a50579093607385ee847b023c254403185d200c211dc06d062504a6094807b025505960b2801701e6004a064c24b019108b6282853f0a6201fc28a411d897a047426e418b8272062a0f4c411011e14ca093c1e903f10106020803d024d083e27c822c82cf18840574065868601940b341d1841e07420d0c205034108e6150828081df0e9411e80ee846f050c09e8428845f0ab428841f383e614ba116c5390a55087e2a0854b043e14ca114c549081a033c26c42278816101410f840883530a540d4422585620aa2111c53d0a5e173c2a4421b82ee107a053c257014d07ae28384e3038e13fa0f4c1eb03d1074612a81d1048d06d61c682c083530b9c1998379035209dc16685de82fb06940da817c839702ac00b40798bd60a742f482ed094201e411782fe81eb179c07a808b039508660bb83a0842f079403d81be81db180c07680ee83a70ba41a741a185d206820e0c5e10381004e10a81d2800b004c002421584da08520d5c2490355084e109822d080103160c181810189072e0cf81ca83c3188c0f04215835e09fa109c4070805084604781cc84170ad4159806e8413014405e400385ee000c17041ff897e131c0bb849883b315542bb81d90ae507ee31285f101c6022c0fbc5d10c520792016c3830249000e001802c83af000c1d6415b8006))) (q (q (ReplayFast.packedGroup 6 0x3b200ac34706520c5c1ad833306aa003c303801f016a0e4c0c481db0716077c30085df018601c4124809103860714129820306d602b418e809f01b6011a009c13300260252004c09d014600242e54007800e00fc0a2854f06660c640124007800e020c17480a700270ccc004c31902860092003c009000e0ba4002801306020d041c7835f0036005c00a81c3003a002400382e901660e2c00f8020802b002400b800705d20c041a0838f06e20d7c01180b3019200542e380e30056001c0a7800900420ba41c7835f040617e4013821301d2048c300803b033e02da011c007003b00742e785f1015d00762f880688027001c00480050026071c00d40138012001c17483330702006c00982af06160a9c15582cd0216169c32640138012005c00382e9003a0924009831102ea003c069401d871e0da41d3801701ba01fc010401b80ce02840478092803301d401480f2802b0234124821304b5003e00f800e80030004004c00700120424005400f8c0e16e2004c01d0036001c002800f00be01ac11d81250256042c0268015001203a200ac00305ee02dc10580fb0029003e00e800f005a04aa007c00f00320074011800301be006c02481fd00de02940758576805b00740078019004600b400180df000e001409c85db00ee00d40208175011200e2020c2e90bee035a01cc0030622034408b8187016d00d603b807b02d602f2011c05d0372060409280c5025e0b64188401d801e000c0028007003a01b4011401d801e001c0028003003a017c011c0df01c6171c04d8073038e050c2bb85db0acd00760788003029203fc0fc801d0209006e02b80610292010200cc019033e001c17480050006191c05080b90b710066002801b038e006402281dd06aa036200cc01b000603bc00c401b8006001c17480050046025415880e904d6032c13f401983b2016c070400f800e00140018019001e02a4055830d06120c140c9817102de042c08782df029a0b7403780b10092070c0cc8085017e0054142808b01d2038c0ae82650295003e00c80cf006a006c02182db0336003a011c0390006001c0728094801f003c11380230509033e00c80ce802300440f740f3803e177a077c1f501bd03b603a80e700c903ae2be82350ab503860f8825880f302741248078807b00f41a78349013a055c04340df8466075200dc2410035033e121801a8163091400d40ad848e006a055c257003502a612a801a803302b400d4007813a021c03a8007007a033c31685fe800f001c00c80750b86022c054802903dd006600d80750266001c04e80a90052092c00c803d015616f203fc0cf04bd001e04c807f06b2001a03fc0b1070a0092003c0a900ea01fc00340798052096a00bc01700f20272059c2e9069e0d240ab80b280cf019c04d40d982660cca06bc5a10129034e03e80dd0a1a008203cc0790205002e03c800a802f01e400b40c980f203aa05cc079045d02ce03c81c8816301e406940af80f212ba054c07908e5029e03c84bc814701e426b40a180f2142a04dc079093d026603c8464812b01e4264409380f20ffa046c0790815021e03c845a810701e422b408180f2115203ac07908d901ce03c848a80d301e4254406580f210da031c0790851015603c841e80a701e423f405180f21072027c07907f5012e03c8412807b01e41fa402780f21022010c0790809001603c81e3000a104417484bb0a660cec0d3400580f213740f1800502b6012a002c079000a006c2a5800103c60ba40138003007a12ec28b8363029e1694045804e800b01e41f780ad000201441048021017a001400781c10092074412b830d02fe01ba028c07903c6152c17480cd010602d2013c079004e002a027c04f071e0d5c04f80bf0176011406681dd046a097a027c5b50a81012e03c84c505d2175406a8444806b026c00d402f838600ae11f801a803f069400340118442001a005c53d0016144c2978053000d002e005802b005e103423c852f011e0152005c47909b2002c0088001012e12da008c01b0a9211e420682290a5e023c29e802b003e088a005c01b08f21304005840d04520044297400b8982006c23c84d9006a002c0718201066e0cfc1b1835f0a5e00ac028402f8096130426c804f02f6152429e8479031e14bc01581b3071e022c1b880870c6e00ba027c4d9031e11e402580650981012e26c818f015a000402781750096070405080208097013c0c1818107d6000425b804b08f1013e1f58001096e02b423c81b102e20b7c0dc85bb014e012e12a806f0092013c2e0403d85d20d1a01ac4790886003425b402f88f206cc048808d040a13640a8818f07ce00bc22185d10176144c04f8393032e17942ef832f049e05e406c81a3006900ee0c78073045202d201cc29f000d00de100834301c600da018c07909a500960b98006803701e401280310a1e149402985348017002c00d4031804a150c08080130a4a04d401881a90a8a000c21f84d50baa01d40d58392806304d4018807909aa150c01280fd018d00c61fc83f305d20454012402f8232018a015c1e103e5002e045802a800f01e4231800b098e00bc00384bf03fe0352003c2e9098e0ccc18c8381000e138c283803103d617f4098826b07160ec40cf828f04fd00c601d83fd05d20e3c1b880ad0a02126402c80670c820982017c0af085a) (ReplayFast.packedGroup 3 0x40048007001a0ba41a3830106520d04001800f006e018a007c00d049a0022001c00905d200341998033069e0d2400280030432014408680e70b15000e003800300160424004400d8012029c029800f001a0152007c097000d0026004800101050026043808102ee04cc1a3839b0652027c2c6810b0012001c10485fb019a062a004c087010204cc0bb85d50095001e0048133071e0dc4003809900ea0064007801f040601e4017838a800f001c0998009000a004c00a805902a2169404580dd02660ccc18c8355016a031c0668021002e019405d80c101aa027c0228185065e09740ee401782660c5c2d682010232)) (q (ReplayFast.packedGroup 2 0x2c13280e9059e04cc00183010682056407180cb0abd001e0038001004204cc001834f0692055c03e4007800e0b4410285a50002023c01340078002001c0478133062e009c08d80c8800f04cc18083410be2004405740038002021c02780dd00060b3c0de400382660c5c06e8031010e081408d80728003) (ReplayFast.packedGroup 0 0x400181330079000e002800704c6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11134 : (runProg 5 (evenMask 217) (s11134,get4 s11134 0) p11134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h61 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96) u124 124)
  have u108 := (R (R (R (R (R Z2289 u100 100) u106 106) u107 107) u112 112) u124 124)
  have good : Claims4 f s11134 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z5012 u106 106) u107 107),(R u1 Z18 1)⟩,⟨(R u1 Z392 1),(R (R Z2608 u118 118) u122 122),(R (R (R Z5431 u91 91) u96 96) u100 100),(R u1 Z392 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z968 u84 84) u91 91)⟩,⟨(R u127 Z1594 127),Z3806,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u127 Z1594 127)⟩⟩,⟨⟨(R u65 Z66 65),Z2244,(R (R Z5237 u96 96) u106 106),(R u65 Z66 65)⟩,⟨Z609,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R Z5464 u91 91) u106 106) u107 107),Z609⟩,⟨(R (R Z1102 u30 30) u54 54),Z3385,(R (R (R Z5759 u106 106) u107 107) u124 124),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1713,Z3868,Z1713,Z1713⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z2344 u110 110) u125 125),(R (R Z5296 u112 112) u124 124),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z5575 u124 124),(R (R Z704 u94 94) u110 110)⟩,⟨(R u56 Z1197 56),Z3570,(R (R (R Z5812 u107 107) u117 117) u124 124),(R u56 Z1197 56)⟩,⟨(R Z1839 u40 40),(R (R Z4363 u91 91) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u71 Z325 71)⟩,⟨(R u65 Z856 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5656 u100 100) u112 112),(R u65 Z856 65)⟩,⟨Z1358,Z3715,(R (R (R Z7592 u28 28) u40 40) u92 92),Z1358⟩,⟨Z1957,(R Z4643 u124 124),Z1957,Z1957⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z2091 57),(R (R Z5027 u107 107) u124 124),(R u65 Z23 65)⟩,⟨(R u65 Z430 65),Z2632,(R (R (R Z5439 u91 91) u96 96) u117 117),(R u65 Z430 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R u128 (R u127 Z3245 127) 128),(R (R Z5710 u106 106) u112 112),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3829,(R (R Z7844 u40 40) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2250,(R (R Z5245 u96 96) u124 124),(R u7 (R u1 Z99 1) 7)⟩,⟨Z631,(R (R Z2741 u54 54) u61 61),(R (R (R Z5471 u91 91) u106 106) u124 124),Z631⟩,⟨(R (R Z1127 u94 94) u118 118),Z3446,(R (R Z5769 u106 106) u112 112),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1726,Z3876,Z1726,Z1726⟩⟩,⟨⟨Z287,Z2401,(R (R Z5316 u90 90) u91 91),Z287⟩,⟨(R u71 Z739 71),(R u57 Z2940 57),(R (R Z5606 u96 96) u124 124),(R u71 Z739 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z3615,(R (R Z5841 u112 112) u124 124),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z1885,(R (R Z4485 u100 100) u112 112),Z1885,Z1885⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2525 57),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u71 Z330 71)⟩,⟨(R u20 Z877 20),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u20 Z877 20)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3739,(R (R (R Z7692 u28 28) u40 40) u92 92),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z4687 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2128 121),(R (R Z5052 u117 117) u124 124),(R u65 Z31 65)⟩,⟨Z460,(R u56 (R u20 Z2673 20) 56),(R (R (R Z5445 u91 91) u100 100) u107 107),Z460⟩,⟨Z1054,(R u127 (R Z3263 u125 125) 127),(R (R Z5736 u112 112) u124 124),Z1054⟩,⟨(R u65 Z1689 65),Z3835,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2259,(R (R Z5268 u106 106) u107 107),(R u71 (R u65 Z127 65) 71)⟩,⟨Z652,(R u56 Z2826 56),(R (R Z5481 u91 91) u112 112),Z652⟩,⟨(R u71 Z1167 71),Z3512,(R (R Z5781 u106 106) u124 124),(R u71 Z1167 71)⟩,⟨Z1757,Z3881,Z1757,Z1757⟩⟩,⟨⟨Z293,Z2408,(R (R Z5321 u90 90) u91 91),Z293⟩,⟨Z778,(R u57 Z2947 57),(R (R (R Z5615 u96 96) u106 106) u124 124),Z778⟩,⟨(R u57 Z1242 57),Z3647,(R (R (R Z6843 u28 28) u40 40) u92 92),(R u57 Z1242 57)⟩,⟨Z1908,(R (R Z4507 u100 100) u124 124),Z1908,Z1908⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z2547 121),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z336 7)⟩,⟨Z897,(R u57 Z3032 57),(R (R (R Z5670 u100 100) u106 106) u124 124),Z897⟩,⟨(R (R Z1497 u94 94) u125 125),Z3762,(R (R Z7739 u28 28) u92 92),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u71 Z2012 71),(R Z4935 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2159 u46 46),(R Z5211 u91 91),(R u1 Z40 1)⟩,⟨Z519,(R u20 Z2681 20),(R (R (R Z5452 u91 91) u100 100) u124 124),Z519⟩,⟨Z1076,Z3335,(R (R Z5753 u106 106) u107 107),Z1076⟩,⟨(R u65 Z1698 65),Z3859,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2318 u46 46) u61 61),(R (R Z5278 u107 107) u112 112),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R Z5501 u91 91) u124 124),(R (R Z676 u30 30) u46 46)⟩,⟨Z1182,Z3564,(R (R (R Z5798 u107 107) u112 112) u117 117),Z1182⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z4307 u90 90) u124 124),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z2449 u107 107) u112 112),(R (R (R Z5342 u90 90) u96 96) u106 106),(R u71 Z319 71)⟩,⟨(R u1 Z817 1),(R u121 Z2957 121),(R (R Z5641 u96 96) u124 124),(R u1 Z817 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3708,(R (R (R Z7253 u28 28) u92 92) u108 108),(R (R Z1310 u28 28) u30 30)⟩,⟨Z1931,(R (R Z4581 u106 106) u124 124),Z1931,Z1931⟩⟩,⟨⟨(R u71 Z367 71),(R Z2582 u54 54),(R (R Z5406 u90 90) u124 124),(R u71 Z367 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z3092 u64 64),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z914 u84 84) u90 90)⟩,⟨Z1555,Z3780,(R (R (R Z7755 u28 28) u92 92) u108 108),Z1555⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z4983 u96 96),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2083,(R (R Z5014 u106 106) u112 112),(R u65 Z19 65)⟩,⟨(R u65 Z418 65),(R Z2610 u122 122),(R (R Z5432 u91 91) u96 96),(R u65 Z418 65)⟩,⟨(R u20 Z973 20),(R u128 (R u127 Z3242 127) 128),(R (R Z5696 u100 100) u124 124),(R u20 Z973 20)⟩,⟨(R u127 Z1595 127),Z3823,(R (R Z7768 u28 28) u92 92),(R u127 Z1595 127)⟩⟩,⟨⟨(R u65 Z68 65),Z2245,(R (R Z5238 u96 96) u107 107),(R u65 Z68 65)⟩,⟨Z620,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z5465 u91 91) u106 106),Z620⟩,⟨Z1105,Z3417,(R (R Z5761 u106 106) u112 112),Z1105⟩,⟨Z1717,Z3873,Z1717,Z1717⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z2345 u110 110) u125 125),(R Z5301 u124 124),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z714 7),(R u57 Z2935 57),(R Z5579 u124 124),(R u7 Z714 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z3589,(R (R Z5821 u112 112) u124 124),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z1871,(R (R Z4364 u91 91) u124 124),Z1871,Z1871⟩⟩,⟨⟨(R u71 Z326 71),(R u57 Z2512 57),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u71 Z326 71)⟩,⟨Z864,(R u62 (R u57 Z2966 57) 62),(R (R Z5661 u100 100) u124 124),Z864⟩,⟨Z1447,Z3733,(R (R (R Z7593 u28 28) u92 92) u108 108),Z1447⟩,⟨Z1963,(R (R Z4666 u112 112) u124 124),Z1963,Z1963⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2093 57),(R (R Z5040 u112 112) u124 124),(R u65 Z26 65)⟩,⟨Z440,Z2635,(R (R (R Z5441 u91 91) u96 96) u124 124),Z440⟩,⟨Z1023,(R u128 (R u127 Z3246 127) 128),(R (R Z5715 u106 106) u124 124),Z1023⟩,⟨(R (R Z1630 u30 30) u64 64),Z3830,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2253,(R (R Z5251 u100 100) u112 112),(R u71 (R u65 Z115 65) 71)⟩,⟨Z632,(R (R Z2743 u54 54) u61 61),(R (R Z5473 u91 91) u107 107),Z632⟩,⟨(R (R Z1128 u94 94) u118 118),Z3454,(R (R (R Z5770 u106 106) u112 112) u117 117),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1729,Z3877,Z1729,Z1729⟩⟩,⟨⟨Z288,Z2402,(R (R (R Z5317 u90 90) u91 91) u106 106),Z288⟩,⟨(R u71 Z742 71),(R u57 Z2941 57),(R (R (R Z5608 u96 96) u106 106) u107 107),(R u71 Z742 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z3616,(R (R (R Z5848 u112 112) u117 117) u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z1888,(R (R Z4487 u100 100) u112 112),Z1888,Z1888⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2535 121),(R (R Z5376 u90 90) u106 106),(R u71 Z331 71)⟩,⟨(R u20 Z879 20),Z3018,(R (R Z5666 u100 100) u106 106),(R u20 Z879 20)⟩,⟨Z1490,Z3752,(R (R Z7694 u28 28) u92 92),Z1490⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z4688 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2131 u106 106) u107 107),(R (R Z5206 u90 90) u124 124),(R u65 Z32 65)⟩,⟨(R Z462 u12 12),(R u56 Z2677 56),(R (R Z5446 u91 91) u100 100),(R Z462 u12 12)⟩,⟨Z1060,Z3319,(R Z5741 u124 124),Z1060⟩,⟨(R u65 Z1692 65),Z3837,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z2295,(R (R Z5270 u106 106) u112 112),(R (R Z190 u84 84) u100 100)⟩,⟨Z653,(R u127 Z2868 127),(R (R Z5486 u91 91) u124 124),Z653⟩,⟨(R u71 Z1169 71),Z3531,(R (R (R Z5784 u106 106) u117 117) u124 124),(R u71 Z1169 71)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z4115 u124 124),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨Z296,(R Z2427 u63 63),(R (R (R Z5323 u90 90) u91 91) u117 117),Z296⟩,⟨(R Z779 u12 12),(R (R u57 Z2948 57) u61 61),(R (R (R Z5623 u96 96) u107 107) u124 124),(R Z779 u12 12)⟩,⟨(R u57 Z1248 57),Z3653,(R (R Z6874 u40 40) u108 108),(R u57 Z1248 57)⟩,⟨(R Z1920 u117 117),(R (R Z4508 u100 100) u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z2548 121),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u71 Z361 71)⟩,⟨Z909,(R u57 Z3033 57),(R (R Z5672 u100 100) u107 107),Z909⟩,⟨(R (R Z1498 u94 94) u125 125),Z3763,(R (R (R Z7743 u28 28) u40 40) u92 92),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u71 Z2016 71),(R Z4944 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2162 u46 46),(R (R Z5212 u91 91) u106 106),(R u65 Z62 65)⟩,⟨(R (R Z545 u91 91) u107 107),(R u56 Z2683 56),(R (R Z5454 u91 91) u106 106),(R (R Z545 u91 91) u107 107)⟩,⟨Z1082,Z3341,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1082⟩,⟨(R u65 Z1703 65),Z3861,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2320 u46 46) u61 61),(R Z5279 u107 107),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R (R Z5504 u91 91) u117 117) u124 124),(R (R Z701 u94 94) u110 110)⟩,⟨(R u20 Z1193 20),Z3566,(R (R (R Z5800 u107 107) u112 112) u124 124),(R u20 Z1193 20)⟩,⟨Z1822,(R (R Z4321 u91 91) u100 100),Z1822,Z1822⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u71 Z320 71)⟩,⟨(R u65 Z843 65),(R u121 Z2961 121),(R (R Z5645 u96 96) u124 124),(R u65 Z843 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3710,(R (R (R Z7357 u28 28) u40 40) u92 92),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z4583 u106 106) u124 124),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u71 Z368 71),(R Z2585 u54 54),(R (R Z5410 u90 90) u124 124),(R u71 Z368 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z3093 u28 28) u64 64),(R (R (R Z5678 u100 100) u107 107) u124 124),(R (R Z916 u84 84) u90 90)⟩,⟨Z1556,Z3786,(R (R (R (R Z7759 u28 28) u40 40) u92 92) u108 108),Z1556⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z4989 u96 96) u124 124),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2086 57),(R (R Z5019 u106 106) u124 124),(R u65 Z21 65)⟩,⟨(R u65 Z422 65),(R (R Z2611 u118 118) u122 122),(R (R (R Z5433 u91 91) u96 96) u106 106),(R u65 Z422 65)⟩,⟨(R u20 Z976 20),(R u128 (R u127 Z3243 127) 128),(R (R Z5700 u100 100) u124 124),(R u20 Z976 20)⟩,⟨Z1614,Z3827,(R (R Z7808 u40 40) u108 108),Z1614⟩⟩,⟨⟨(R u65 Z69 65),Z2247,(R Z5241 u96 96),(R u65 Z69 65)⟩,⟨Z628,Z2735,(R (R (R Z5466 u91 91) u106 106) u112 112),Z628⟩,⟨(R (R Z1124 u94 94) u118 118),Z3427,(R (R Z5766 u106 106) u124 124),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1723,Z3874,Z1723,Z1723⟩⟩,⟨⟨Z247,(R (R Z2346 u110 110) u125 125),(R (R Z5308 u117 117) u124 124),Z247⟩,⟨(R u7 Z720 7),(R u57 Z2936 57),(R (R Z5582 u117 117) u124 124),(R u7 Z720 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z3596,(R Z5826 u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z1874,(R (R Z4463 u96 96) u124 124),Z1874,Z1874⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z2518 57),(R (R Z5371 u90 90) u124 124),(R u71 Z328 71)⟩,⟨Z869,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5663 u100 100) u106 106) u107 107),Z869⟩,⟨(R (R Z1469 u30 30) u61 61),Z3735,(R (R Z7623 u40 40) u108 108),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z4667 u112 112) u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z2095 57),(R Z5045 u124 124),(R u65 Z27 65)⟩,⟨Z450,Z2665,(R (R Z5443 u91 91) u100 100),Z450⟩,⟨Z1032,(R u128 (R u127 Z3247 127) 128),(R (R Z5723 u107 107) u124 124),Z1032⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3831,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2254,(R (R Z5256 u100 100) u124 124),(R u71 (R u65 Z125 65) 71)⟩,⟨Z635,(R (R Z2744 u54 54) u61 61),(R (R (R Z5474 u91 91) u107 107) u112 112),Z635⟩,⟨(R u71 Z1158 71),Z3456,(R (R (R Z5772 u106 106) u112 112) u124 124),(R u71 Z1158 71)⟩,⟨Z1730,Z3878,Z1730,Z1730⟩⟩,⟨⟨Z290,Z2405,(R (R (R Z5318 u90 90) u91 91) u107 107),Z290⟩,⟨Z758,(R u57 Z2945 57),(R (R (R Z5610 u96 96) u106 106) u112 112),Z758⟩,⟨Z1235,Z3619,(R (R Z5858 u117 117) u124 124),Z1235⟩,⟨Z1899,(R (R Z4505 u100 100) u124 124),Z1899,Z1899⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2541 121),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u71 Z332 71)⟩,⟨Z881,(R u57 Z3021 57),(R (R Z5667 u100 100) u106 106),Z881⟩,⟨(R (R Z1495 u94 94) u125 125),Z3753,(R (R Z7695 u28 28) u92 92),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u7 Z1992 7),(R (R Z4715 u117 117) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2151,(R (R Z5209 u91 91) u96 96),(R u65 Z33 65)⟩,⟨(R u76 Z467 76),(R u56 Z2678 56),(R (R (R Z5447 u91 91) u100 100) u112 112),(R u76 Z467 76)⟩,⟨(R Z1072 u117 117),Z3321,(R Z5745 u124 124),(R Z1072 u117 117)⟩,⟨(R u65 Z1694 65),Z3854,(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2310,(R Z5271 u106 106),(R u7 (R u1 Z195 1) 7)⟩,⟨Z657,(R u127 Z2869 127),(R (R (R Z5492 u91 91) u112 112) u124 124),Z657⟩,⟨(R u71 Z1172 71),Z3534,(R (R Z5794 u107 107) u124 124),(R u71 Z1172 71)⟩,⟨Z1773,(R Z4247 u124 124),Z1773,Z1773⟩⟩,⟨⟨(R u7 Z317 7),(R u127 Z2441 127),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u7 Z317 7)⟩,⟨(R u76 Z785 76),(R u121 Z2955 121),(R (R Z5630 u96 96) u124 124),(R u76 Z785 76)⟩,⟨(R u121 Z1279 121),Z3675,(R (R (R Z6996 u28 28) u40 40) u92 92),(R u121 Z1279 121)⟩,⟨(R Z1921 u117 117),(R Z4547 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),Z2570,(R (R Z5395 u90 90) u124 124),(R u71 Z362 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R u57 Z3034 57),(R (R (R Z5673 u100 100) u107 107) u112 112),(R (R Z911 u84 84) u90 90)⟩,⟨Z1553,Z3776,(R (R (R Z7750 u28 28) u92 92) u108 108),Z1553⟩,⟨(R u71 Z2018 71),(R (R Z4950 u90 90) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2207,(R (R Z5220 u91 91) u124 124),(R u65 Z64 65)⟩,⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R u56 (R u20 Z2684 20) 56),(R (R Z5457 u91 91) u112 112),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,⟨(R (R Z1098 u30 30) u54 54),Z3373,(R (R Z5755 u106 106) u107 107),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u65 Z1704 65),Z3862,(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2339,(R (R Z5283 u107 107) u124 124),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R Z5519 u96 96) u124 124),(R (R Z702 u94 94) u110 110)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z3568,(R (R Z5805 u107 107) u124 124),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z1828,(R (R Z4323 u91 91) u100 100),Z1828,Z1828⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2477 u46 46) u64 64),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u71 Z321 71)⟩,⟨(R u65 Z849 65),(R u121 Z2962 121),(R (R (R Z5648 u96 96) u117 117) u124 124),(R u65 Z849 65)⟩,⟨(R Z1312 u28 28),Z3712,(R (R Z7512 u28 28) u92 92),(R Z1312 u28 28)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z4614 u107 107) u124 124),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u71 Z370 71),Z2602,(R (R (R Z5413 u90 90) u117 117) u124 124),(R u71 Z370 71)⟩,⟨(R u20 Z926 20),(R (R Z3094 u28 28) u64 64),(R (R Z5680 u100 100) u112 112),(R u20 Z926 20)⟩,⟨Z1558,Z3787,(R (R (R Z7760 u28 28) u40 40) u92 92),Z1558⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5000 u100 100) u124 124),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2089 57),(R (R Z5022 u107 107) u112 112),(R u65 Z22 65)⟩,⟨(R u65 Z424 65),(R (R Z2612 u118 118) u122 122),(R (R (R Z5434 u91 91) u96 96) u107 107),(R u65 Z424 65)⟩,⟨(R u20 Z983 20),(R u128 (R u127 Z3244 127) 128),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u20 Z983 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3828,(R (R Z7823 u40 40) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z70 65),Z2248,(R (R Z5243 u96 96) u117 117),(R u65 Z70 65)⟩,⟨Z629,(R (R Z2740 u54 54) u61 61),(R (R Z5467 u91 91) u106 106),Z629⟩,⟨(R (R Z1126 u94 94) u118 118),Z3445,(R (R Z5768 u106 106) u112 112),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1725,Z3875,Z1725,Z1725⟩⟩,⟨⟨Z268,(R Z2347 u125 125),(R (R (R Z5315 u90 90) u91 91) u100 100),Z268⟩,⟨(R u7 Z723 7),(R u57 Z2939 57),(R (R (R Z5596 u96 96) u100 100) u124 124),(R u7 Z723 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z3614,(R (R Z5833 u117 117) u124 124),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1879,(R (R Z4478 u100 100) u107 107),Z1879,Z1879⟩⟩,⟨⟨(R u71 Z329 71),(R u57 Z2524 57),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z329 71)⟩,⟨(R u20 Z875 20),(R u62 (R u57 Z2971 57) 62),(R (R Z5664 u100 100) u106 106),(R u20 Z875 20)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3738,(R (R Z7691 u28 28) u92 92),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z4685 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z2126 121),(R Z5049 u124 124),(R u65 Z29 65)⟩,⟨Z459,Z2666,(R (R (R Z5444 u91 91) u100 100) u106 106),Z459⟩,⟨Z1051,(R u127 Z3256 127),(R Z5730 u124 124),Z1051⟩,⟨(R u1 Z1672 1),Z3833,(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2256,(R Z5266 u124 124),(R u71 (R u65 Z126 65) 71)⟩,⟨Z651,Z2825,(R (R (R Z5479 u91 91) u107 107) u124 124),Z651⟩,⟨(R u71 Z1165 71),Z3470,(R (R Z5777 u106 106) u124 124),(R u71 Z1165 71)⟩,⟨Z1744,Z3879,Z1744,Z1744⟩⟩,⟨⟨Z291,Z2406,(R (R Z5319 u90 90) u91 91),Z291⟩,⟨Z774,(R u57 Z2946 57),(R (R (R Z5613 u96 96) u106 106) u117 117),Z774⟩,⟨(R u57 Z1239 57),Z3620,(R (R Z6493 u28 28) u92 92),(R u57 Z1239 57)⟩,⟨Z1902,(R (R Z4506 u100 100) u124 124),Z1902,Z1902⟩⟩,⟨⟨(R u71 Z333 71),(R u121 Z2542 121),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u71 Z333 71)⟩,⟨Z882,(R u57 Z3022 57),(R (R (R Z5668 u100 100) u106 106) u117 117),Z882⟩,⟨(R (R Z1496 u94 94) u125 125),Z3759,(R (R (R Z7737 u28 28) u92 92) u108 108),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u71 Z2007 71),(R (R Z4716 u117 117) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2157 u46 46),(R (R Z5210 u91 91) u100 100),(R u65 Z34 65)⟩,⟨(R u76 Z477 76),(R u56 (R u20 Z2679 20) 56),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u76 Z477 76)⟩,⟨(R Z1075 u117 117),Z3323,(R (R Z5748 u117 117) u124 124),(R Z1075 u117 117)⟩,⟨(R u65 Z1695 65),Z3858,(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z2316 u46 46) u61 61),(R (R Z5275 u106 106) u124 124),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z2874 u117 117) u120 120),(R (R Z5497 u91 91) u124 124),(R (R Z675 u30 30) u46 46)⟩,⟨(R u71 Z1174 71),Z3563,(R (R Z5796 u107 107) u112 112),(R u71 Z1174 71)⟩,⟨Z1791,(R (R Z4266 u90 90) u100 100),Z1791,Z1791⟩⟩,⟨⟨(R u71 Z318 71),(R u127 Z2443 127),(R (R Z5338 u90 90) u124 124),(R u71 Z318 71)⟩,⟨(R u76 Z795 76),(R u121 Z2956 121),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u76 Z795 76)⟩,⟨(R u121 Z1280 121),Z3677,(R (R (R Z7133 u28 28) u92 92) u108 108),(R u121 Z1280 121)⟩,⟨(R Z1923 u117 117),(R (R Z4562 u106 106) u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z2581 u54 54),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u71 Z363 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R u127 (R u121 Z3055 121) 127),(R (R Z5674 u100 100) u107 107),(R (R Z912 u84 84) u90 90)⟩,⟨Z1554,Z3778,(R (R (R Z7754 u28 28) u40 40) u92 92),Z1554⟩,⟨Z2024,(R (R Z4964 u91 91) u124 124),Z2024,Z2024⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2243,(R Z5233 u124 124),(R u65 Z65 65)⟩,⟨Z599,(R u56 (R u20 Z2685 20) 56),(R (R Z5462 u91 91) u124 124),Z599⟩,⟨(R (R Z1100 u30 30) u54 54),Z3384,(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1712,Z3863,Z1712,Z1712⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z2342 u110 110) u125 125),(R Z5290 u124 124),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z5530 u100 100) u124 124),(R (R Z703 u94 94) u110 110)⟩,⟨Z1196,Z3569,(R (R Z5809 u107 107) u124 124),Z1196⟩,⟨Z1832,(R (R Z4362 u91 91) u124 124),Z1832,Z1832⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z322 71)⟩,⟨(R u65 Z854 65),(R u121 Z2963 121),(R (R Z5653 u100 100) u106 106),(R u65 Z854 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3713,(R (R Z7557 u40 40) u108 108),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z4641 u124 124),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z2607 u118 118) u122 122),(R (R Z5429 u91 91) u124 124),(R u1 Z389 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z3097 u28 28) u64 64),(R (R Z5685 u100 100) u124 124),(R (R Z964 u84 84) u91 91)⟩,⟨Z1559,Z3801,(R (R (R Z7763 u28 28) u92 92) u108 108),Z1559⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5010 u124 124),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11134 ok11134)
