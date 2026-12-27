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
private def s26677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885426187) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 105558888153140) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306155323533) (lf 8191147077034557440008) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410315186392) (lf 936857585553293354) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 352267) (lf 1008892084880736284) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 16711950553) (lf 7969741114352389636108) (lf 16711950553) (lf 16711950553)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 918828887084204072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8412724216084984234060) (lf 136352328261814) (lf 136352328261814)) (node (lf 108203214782563847118798918) (lf 6493992586751244533782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490139)) (node (node (lf 4228128799) (lf 16643981352) (lf 4228128799) (lf 4228128799)) (node (lf 1876173) (lf 114362497851462) (lf 1876173) (lf 1876173)) (node (lf 893005) (lf 114362765885472) (lf 893005) (lf 893005)) (lf 94560953106443))) (node (node (node (lf 1138823) (lf 123154362794070) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 1117004865827602484) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 8560181037701221892104) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 8781541988576371720240) (lf 17249018049) (lf 17249018049))) (node (node (lf 6346382602072256233604) (lf 918820090991247388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 1008911876090413120) (lf 106114751766673) (lf 106114751766673)) (node (lf 123160269275294) (lf 8191327223218675843084) (lf 123160269275294) (lf 123160269275294)) (lf 3391789)) (node (node (lf 10256777044239291965446) (lf 864791188308672552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356211743) (lf 15033172054) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 114361558548502) (lf 131407143297191) (lf 131407143297191)) (lf 3359083)) (node (node (lf 53328528777233) (lf 9150404810258172526636) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007486189767) (lf 5534689829625983565832) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958094) (lf 7453277329477995986980) (lf 1958094) (lf 1958094)) (lf 123154362794024))) (node (node (node (lf 2483134469) (lf 737291) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 125351439925300) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 666609712812425228) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260681) (lf 130855843856494) (lf 3260681) (lf 3260681))) (node (node (lf 1302667) (lf 864776897476165660) (lf 1302667) (lf 1302667)) (node (lf 1387172460461588500) (lf 1116998268758081600) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1153045214564909264) (lf 999880487445200916) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309887)) (node (node (lf 118757323341960) (lf 12885426216) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691421873) (lf 1026943867457142880) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273269289) (lf 6493992588950267789338) (lf 57731273269289) (lf 57731273269289)) (lf 3252619)) (node (node (lf 11476983971) (lf 8265060173910305767468) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 6272586614173472079880) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395718072385586) (lf 8560262117887677497380) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 900814492534374444))) (node (node (node (lf 1122439) (lf 1117019160754192486) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 8265060179407863906358) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 6051225687487578062860) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 8191327255104513048646) (lf 3293461) (lf 3293461))) (node (node (lf 11879456905) (lf 1026906483659063324) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1026930673317609544) (lf 105015642841239) (lf 105015642841239)) (node (lf 59930162520101) (lf 936857584076898324) (lf 59930162520101) (lf 59930162520101)) (lf 3162443)) (node (node (lf 18143888187405) (lf 123151745499176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 891787500862357512) (lf 1728707) (lf 1728707)) (node (lf 136355080093924) (lf 114360215437344) (lf 136355080093924) (lf 136355080093924)) (lf 3539325)) (node (node (lf 88253503491431971867082756) (lf 1008900881645305900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385788735498) (lf 8560027915313891016712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 1044936279760633894) (lf 7986667575) (lf 7986667575)) (lf 136348770959412)))) (node (node (node (node (lf 155659) (lf 1117002667811340360) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 918844280247222324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 114361558433800) (lf 5302214727) (lf 5302214727)) (node (lf 1153058409375531192) (lf 114361558761520) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1400971) (lf 10469310492) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 7527172407557188288576) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357961242) (lf 7453277316283856453644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 10182836931262867980292) (lf 94565113888808) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 104466222563498) (lf 1026932872340865100) (lf 104466222563498) (lf 104466222563498)) (node (lf 128108608643239) (lf 6494001593950499291158) (lf 128108608643239) (lf 128108608643239)) (lf 3408225)) (node (node (lf 6375596059) (lf 918828887084269612) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 127557308473448) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 999917870841004064) (lf 7315497005) (lf 7315497005)) (lf 3489988619))) (node (node (node (lf 1204363) (lf 136348502523990) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 125351037157428) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 8560199052099731406856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3187075) (lf 8191327243009885143088) (lf 3187075) (lf 3187075))) (node (node (lf 7527046286980775231620) (lf 1116978477548339228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 1026926274868363328) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966964382) (lf 6493929535256949604372) (lf 14966964382) (lf 14966964382)) (lf 3178801)) (node (node (lf 100615985488019) (lf 1008906378532012072) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 868438) (lf 12953575607) (lf 12953575607)) (node (lf 8781695141208057757862) (lf 7453376400973216923670) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506539)) (node (node (lf 10625756950164884652048) (lf 8412580083304722071596) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177416278150) (lf 936830095480487944) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 202317522370664) (lf 8560081973902582349860) (lf 202317522370664) (lf 202317522370664)) (lf 126453166161960))) (node (node (node (lf 1122437) (lf 1117015862219309152) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 136347495776308) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 6493920523659648335884) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 936857586895470654) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 8486403079600620503068) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8265060189303468556360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589619408) (lf 936838892378947604) (lf 140752589619408) (lf 140752589619408)) (lf 3473729)) (node (node (lf 118759605043336) (lf 1026930672914726952) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115557171377) (lf 15033253984) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 7453250302382673575962) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 15235113123) (lf 112161729380396) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 8781343808202534502408) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 828759099599880230) (lf 1859795) (lf 1859795)) (lf 1026915279751708683))) (node (node (node (lf 1122313) (lf 136348770959466) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 100061598629942) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769417) (lf 891789696731185164) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 999913480042299466) (lf 3277079) (lf 3277079))) (node (node (lf 1204243) (lf 1008892085552283676) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1117002666804592712) (lf 135802505322647) (lf 135802505322647)) (node (lf 13134604257418382426148) (lf 8191264177221939052564) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391821)) (node (node (lf 10478164982626875817996) (lf 737320) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15235342531) (lf 1044912087619141644) (lf 15235342531) (lf 15235342531)) (node (lf 59930565173323) (lf 114360349671456) (lf 59930565173323) (lf 59930565173323)) (lf 85770967089180)) (node (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 7305658325498614562824) (lf 112163810721930) (lf 112163810721930)) (node (lf 136356019617974) (lf 7969885243834116915238) (lf 136356019617974) (lf 136356019617974)) (lf 918834388602028086)))) (node (node (node (node (lf 548883) (lf 112159514902604) (lf 548883) (lf 548883)) (node (lf 100066766635142) (lf 1035937872303685684) (lf 100066766635142) (lf 100066766635142)) (node (lf 7449731143) (lf 1071957875511640072) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 1071957878195994672) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 774704903586414620) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 972878683977744396) (lf 6241869853) (lf 6241869853)) (lf 3309863)) (node (node (lf 10537312389) (lf 105557411659816) (lf 10537312389) (lf 10537312389)) (node (lf 104465551409306) (lf 1117004865827848268) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805324288199) (lf 7969741119849947774998) (lf 135805324288199) (lf 135805324288199)) (lf 3539297)) (node (node (lf 10671579287) (lf 1026915279751774252) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 6051162634893771505672) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307430383788) (lf 7305658340891777351716) (lf 130307430383788) (lf 130307430383788)) (lf 105562176487464))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929608) (lf 125351037190196) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 123709085556937) (lf 1071971069651173384) (lf 123709085556937) (lf 123709085556937)) (node (lf 3285391) (lf 972886383511928902) (lf 3285391) (lf 3285391))) (node (node (lf 385055) (lf 8264961085922410414108) (lf 385055) (lf 385055)) (node (lf 3557187603) (lf 8412724209487914467392) (lf 3557187603) (lf 3557187603)) (node (lf 53332555800609) (lf 8191029990041315360788) (lf 53332555800609) (lf 53332555800609)) (lf 3375413)) (node (node (lf 14563860629) (lf 12214255656) (lf 14563860629) (lf 14563860629)) (node (lf 105565935550622) (lf 1117015860944044122) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908841) (lf 936859783234404374) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 5682272789415183171592) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007735) (lf 1044936279626416164) (lf 1007735) (lf 1007735)) (lf 136348770959400))) (node (node (node (lf 11074183301) (lf 1035953267681312868) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 105565330604086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777813) (lf 7453151215494289850380) (lf 1777813) (lf 1777813)) (node (lf 3211535) (lf 8560199081786545356862) (lf 3211535) (lf 3211535))) (node (node (lf 2214731789) (lf 8412634117704157593628) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1026930672914841672) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778806339) (lf 8191102047635353419796) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 10404368998033136959498) (lf 112156226453544) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231151800) (lf 126459138850916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121032745) (lf 114361558581274) (lf 8121032745) (lf 8121032745)) (lf 3187075)) (node (node (lf 29140078370853) (lf 94565114232876) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 114358336356360) (lf 14027399305) (lf 14027399305)) (node (lf 991349) (lf 8560081975002093977638) (lf 991349) (lf 991349)) (lf 11543863340))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 12214517814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101272265) (lf 6493992581253686394892) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 999917878491463768) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1008918473160179788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241445) (lf 1044949472692207636) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 86321998758028) (lf 1035953265466703912) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369576643) (lf 792724802137096230) (lf 15369576643) (lf 15369576643)) (node (lf 109412288176133265261609002) (lf 891809487940616224) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1026906483658555403)) (node (node (lf 125355399856260) (lf 136350985551916) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153036) (lf 8781397851398063046664) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1693419988264583256) (lf 999913477626380326) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1116992772475125814)))) (node (node (node (node (lf 1138821) (lf 112157300195339) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 112155958018100) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 936857585955946544) (lf 2105533) (lf 2105533))) (node (node (lf 112710479126669) (lf 774704904928591900) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 8412634137495366893632) (lf 3288703017) (lf 3288703017)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 1237015) (lf 123151745187880) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 7114276950) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526567) (lf 7969786155846221561878) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 14966579351) (lf 7379517379178834346028) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 7305541231908302716936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833839) (lf 6494019616045590200356) (lf 61030076833839) (lf 61030076833839)) (lf 112155286634507))) (node (node (node (lf 872488965) (lf 136348502523994) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 123152416636980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322191048) (lf 8781650052977196253192) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3482023) (lf 972888582535184458) (lf 3482023) (lf 3482023))) (node (node (lf 1187979) (lf 7527136358968959959068) (lf 1187979) (lf 1187979)) (node (lf 1466531) (lf 9150611986836148224064) (lf 1466531) (lf 1466531)) (node (lf 1585320401323098144) (lf 8191048004439824875540) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522869)) (node (node (lf 12416360585) (lf 1008911876090232872) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028256) (lf 15435874394) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121032807) (lf 8191327228716233981974) (lf 8121032807) (lf 8121032807)) (lf 3539313)) (node (node (lf 11208532131) (lf 900814490588217388) (lf 11208532131) (lf 11208532131)) (node (lf 12101532535098123534344) (lf 936831194992132104) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1007699) (lf 972891879727890468) (lf 1007699) (lf 1007699)) (lf 94561490010123))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8486403093894271664182) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 8559955859918876213260) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 8560262132181328658494) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 1026906483659030556) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 109958277054536) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 936845489448812564) (lf 15369789603) (lf 15369789603)) (lf 3293511)) (node (node (lf 1286173) (lf 13690830888) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 15435907174) (lf 1597507) (lf 1597507)) (node (lf 128108608659657) (lf 8560262112390119358490) (lf 128108608659657) (lf 128108608659657)) (lf 3416479)) (node (node (lf 55528894308389) (lf 94565114265644) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 6493992579054663139336) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147479) (lf 909828290939273254) (lf 8121147479) (lf 8121147479)) (lf 9060401204))) (node (node (node (lf 900799099506311300) (lf 819740897712603164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 8412724203990356328502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777865) (lf 7969732107153134878732) (lf 1777865) (lf 1777865)) (node (lf 3375389) (lf 1071984268622545000) (lf 3375389) (lf 3375389))) (node (node (lf 10403111059) (lf 136349911810076) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 1026932871938129996) (lf 12953526455) (lf 12953526455)) (node (lf 61029942616135) (lf 8560289130689348747284) (lf 61029942616135) (lf 61029942616135)) (lf 3359067)) (node (node (lf 103364630315148) (lf 126450951569448) (lf 103364630315148) (lf 103364630315148)) (node (lf 15369609417) (lf 114361021456432) (lf 15369609417) (lf 15369609417)) (node (lf 7315742821) (lf 891817184522125344) (lf 7315742821) (lf 7315742821)) (lf 1116978478823964700)) (node (node (lf 30239321546787) (lf 1026920777309929524) (lf 30239321546787) (lf 30239321546787)) (node (lf 15906480331) (lf 8191120055436793167880) (lf 15906480331) (lf 15906480331)) (node (lf 141303956185305) (lf 8560262118987189125158) (lf 141303956185305) (lf 141303956185305)) (lf 1026926274868150283))))) (node (node (node (node (node (lf 155653) (lf 109960223178824) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 1026926274868150324) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480269) (lf 8560081958509419560968) (lf 15906480269) (lf 15906480269)) (node (lf 1153058410315186360) (lf 7969885246033140170794) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 614411) (lf 1026906483658653724) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 16711885001) (lf 828755799320117260) (lf 16711885001) (lf 16711885001)) (lf 3277089)) (node (node (lf 1220629) (lf 94563771711528) (lf 1220629) (lf 1220629)) (node (lf 12819341467) (lf 1008918473831350348) (lf 12819341467) (lf 12819341467)) (node (lf 108203214782563847118798886) (lf 7305649325995941199894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539291)) (node (node (lf 6375612447) (lf 819749693805723692) (lf 6375612447) (lf 6375612447)) (node (lf 1679493) (lf 118761215402072) (lf 1679493) (lf 1679493)) (node (lf 892973) (lf 118761215164448) (lf 892973) (lf 892973)) (lf 94567328481320))) (node (node (node (lf 1204359) (lf 125353386082390) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 13690830900) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 8781541966586139164680) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 936859784979234864) (lf 17248821441) (lf 17248821441))) (node (node (lf 7526974222789667537028) (lf 85767678754844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 1026926274868330560) (lf 105564995944592) (lf 105564995944592)) (node (lf 15034212510) (lf 675621310113693716) (lf 15034212510) (lf 15034212510)) (lf 3440941)) (node (node (lf 84023517546408279781031942) (lf 900819985864507432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 125351439925334) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135805189808295) (lf 972878684648833046) (lf 135805189808295) (lf 135805189808295)) (lf 3391851)) (node (node (lf 53330676293661) (lf 100067101294636) (lf 53330676293661) (lf 53330676293661)) (node (lf 927851487757353094) (lf 666607513789169672) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040902862) (lf 936845490522554404) (lf 16040902862) (lf 16040902862)) (lf 125353386082344))) (node (node (node (lf 2483200005) (lf 123154362876000) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229187940496) (lf 6051198665889813790732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293449) (lf 999917876880851032) (lf 3293449) (lf 3293449))) (node (node (lf 1695883) (lf 7527172387765978988572) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 123709958062288) (lf 1044916484389994516) (lf 123709958062288) (lf 123709958062288)) (lf 3350935)) (node (node (lf 118759605059732) (lf 918844280247222312) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 7969732114849716273178) (lf 8121032805) (lf 8121032805)) (lf 3375481)) (node (node (lf 12013854883) (lf 8412634126500250615852) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 6493947543058389352456) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 8781695104366632828964) (lf 2023651) (lf 2023651)) (lf 918828887084204043))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 8412634131997808754742) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 7305604284502109274124) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 8560262136579375169606) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 85769021243420) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 9150611991234194735176) (lf 100617327796375) (lf 100617327796375)) (node (lf 13134604257418583777378) (lf 8191246162823429537812) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3195211)) (node (node (lf 51129505521685) (lf 126450683035688) (lf 51129505521685) (lf 51129505521685)) (node (lf 1859779) (lf 114358337101832) (lf 1859779) (lf 1859779)) (node (lf 128108541542600) (lf 999889283538255904) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927853687049044106) (lf 6272640657369000624136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 1071957877524906022) (lf 16712130791) (lf 16712130791)) (lf 1105972)))) (node (node (node (node (lf 286731) (lf 1117002668079775816) (lf 286731) (lf 286731)) (node (lf 88859811120685952419553286) (lf 109956934729780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 972878683709308936) (lf 6375989323) (lf 6375989323)) (node (lf 1007723) (lf 972878686393663536) (lf 1007723) (lf 1007723))) (node (node (lf 1663115) (lf 774704901304713244) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 900825484362317888) (lf 4228243495) (lf 4228243495)) (node (lf 104576584816600607743361050) (lf 7969786150348663422988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211559)) (node (node (lf 1243008891726479364) (lf 1116987273641295912) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 104466222563482) (lf 9150611993433217990732) (lf 104466222563482) (lf 104466222563482)) (node (lf 135805726957799) (lf 828753600967917590) (lf 135805726957799) (lf 135805726957799)) (lf 3440993)) (node (node (lf 4228112407) (lf 94563771777068) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 5460866824533992112136) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676941) (lf 1044953867785797664) (lf 15906676941) (lf 15906676941)) (lf 100059182333959))) (node (node (node (lf 1335435) (lf 136348770959446) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 136347495612468) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858317001) (lf 972891877848842248) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195139) (lf 8560262124484747264048) (lf 3195139) (lf 3195139))) (node (node (lf 385041) (lf 10469408796) (lf 385041) (lf 385041)) (node (lf 12886352016) (lf 105560230543424) (lf 12886352016) (lf 12886352016)) (node (lf 1843297) (lf 7305586274501646270484) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 819742003734659206) (lf 1026920777309929512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 16643981398) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 936857584211116054) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162479)) (node (node (lf 87046201075363972919820304) (lf 8486367059599694495788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 8191020976244990836744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1657385143260479536) (lf 891813892295540772) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 7113867275))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 868404) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728659) (lf 828743704692031500) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 7969885257028256448574) (lf 3244301) (lf 3244301))) (node (node (lf 927828394321723526) (lf 109961632350236) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 11437512784544503578646) (lf 8486421118188385828936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 6494001592850987663380) (lf 1859683) (lf 1859683)) (lf 3506497)) (node (node (lf 1269787) (lf 1035937872303685672) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 136354475212896) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738601) (lf 7305703371390492999706) (lf 66527500738601) (lf 66527500738601)) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 94564040491052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 747672307484590088) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859763) (lf 7305703377987562766374) (lf 1859763) (lf 1859763)) (lf 94565113888779))) (node (node (node (lf 40134925950981) (lf 1106026) (lf 40134925950981) (lf 40134925950981)) (node (lf 130304007577741) (lf 1008906378532274230) (lf 130304007577741) (lf 130304007577741)) (node (lf 1549291054346977352) (lf 909804095509102604) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293463) (lf 1044949476316086346) (lf 3293463) (lf 3293463))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 13422641224) (lf 135801968320663) (lf 135801968320663)) (node (lf 13134604257418583777316) (lf 8560199058696801173524) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3457357)) (node (node (lf 10478164980977407000588) (lf 1026943867054456872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161633475) (lf 114359142408212) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 972868784883023904) (lf 61030076801067) (lf 61030076801067)) (lf 819740903148535836)) (node (node (lf 94569074278532) (lf 125355869110316) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 7453232278088559411208) (lf 113263322349706) (lf 113263322349706)) (node (lf 2039929) (lf 8191246172719034187814) (lf 2039929) (lf 2039929)) (lf 100064618528822)))) (node (node (node (node (lf 548899) (lf 1008918476045942860) (lf 548899) (lf 548899)) (node (lf 126455045701766) (lf 109958276907060) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449862223) (lf 7305766411889671651336) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 7305766433879904206896) (lf 893021) (lf 893021))) (node (node (lf 81000833945388945089052676) (lf 774704903854850076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 918839882871832640) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321741) (lf 7453340366678639755276) (lf 6510321741) (lf 6510321741)) (lf 3408169)) (node (node (lf 1286293) (lf 109955995041832) (lf 1286293) (lf 1286293)) (node (lf 1581245) (lf 13691076684) (lf 1581245) (lf 1581245)) (node (lf 135805324288167) (lf 7305703369191469744150) (lf 135805324288167) (lf 135805324288167)) (lf 3391845)) (node (node (lf 12819095707) (lf 94565113954348) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 6124949611188743929864) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 936839992964333604) (lf 1957999) (lf 1957999)) (lf 109960223064104))) (node (node (node (lf 1597603) (lf 125353654517850) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331913224) (lf 136347495645236) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724066449) (lf 8191327221019652587528) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 647199) (lf 8412535038512355262492) (lf 647199) (lf 647199)) (node (lf 1499315) (lf 1008911876761583680) (lf 1499315) (lf 1499315)) (node (lf 1585320401457348696) (lf 8559964871516177481748) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391797)) (node (node (lf 12416376969) (lf 900825483422728232) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 15033172058) (lf 1581121) (lf 1581121)) (node (lf 7047274597) (lf 972891878788366358) (lf 7047274597) (lf 7047274597)) (lf 3441009)) (node (node (lf 2885984291) (lf 7527172396562072010796) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 6493929528659879837704) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 936857585150640164) (lf 974947) (lf 974947)) (lf 1105960))) (node (node (node (lf 1220741) (lf 125351439925259) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786243596) (lf 7527172402059630149686) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14497235092) (lf 936830095748923404) (lf 14497235092) (lf 14497235092)) (node (lf 3244303) (lf 972891881472720958) (lf 3244303) (lf 3244303))) (node (node (lf 3288473613) (lf 918820093004709916) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 109958277021768) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181492323) (lf 8560036929110215540756) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 10671595675) (lf 1008918473160097832) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231151792) (lf 1117018059967381604) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047028777) (lf 936857584479551514) (lf 7047028777) (lf 7047028777)) (lf 3219847)) (node (node (lf 24741763391493) (lf 1116987273641639980) (lf 24741763391493) (lf 24741763391493)) (node (lf 15638012041) (lf 1044909887320227848) (lf 15638012041) (lf 15638012041)) (node (lf 958565) (lf 8781442903887011250214) (lf 958565) (lf 958565)) (lf 100064618266676))) (node (node (node (lf 79791760605864921497911300) (lf 16644137080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 1008906378532306998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950553) (lf 828752500785184780) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 1044953874765250648) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 1035913683316555804) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 112157300277324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15906676901) (lf 1071971070456479764) (lf 15906676901) (lf 15906676901)) (lf 3178841)) (node (node (lf 103364630364308) (lf 125351439925288) (lf 103364630364308) (lf 103364630364308)) (node (lf 1679555) (lf 114360350367782) (lf 1679555) (lf 1679555)) (node (lf 109412288167125515646877738) (lf 114361020842016) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1026906486276390940)) (node (node (lf 1026915284114751620) (lf 900819985864507444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601153036) (lf 6494019600652427411464) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1693419988130267224) (lf 1044949473900167206) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 112159515033676) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 112156226453556) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 936857583271591944) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 7969885249331675054128) (lf 1941693) (lf 1941693))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 918839884214009920) (lf 4362477613) (lf 4362477613)) (node (lf 53332690034775) (lf 7969903243938975268876) (lf 53332690034775) (lf 53332690034775)) (lf 3244331)) (node (node (lf 47832447049751) (lf 125351036878888) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 737366) (lf 12953559197) (lf 12953559197)) (node (lf 127008828350631) (lf 8191147084731138834454) (lf 127008828350631) (lf 127008828350631)) (lf 3359079)) (node (node (lf 14966841503) (lf 8264961094718503436332) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 7453115184498247565320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 828759099465662500) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060401192))) (node (node (node (lf 1409359877) (lf 136348770959450) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 1117015860944044084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8265082710607389065360) (lf 8781695088973470040072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178761) (lf 118761215950936) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 864776896133988380) (lf 1187975) (lf 1187975)) (node (lf 1466515) (lf 125357211287616) (lf 1466515) (lf 1466515)) (node (lf 123710025179345) (lf 8559982885914686996500) (lf 123710025179345) (lf 123710025179345)) (lf 3359031)) (node (node (lf 14564139157) (lf 1026926274868150312) (lf 14564139157) (lf 14564139157)) (node (lf 1441187619047604256) (lf 136347495776346) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047274569) (lf 8560262110191096102934) (lf 7047274569) (lf 7047274569)) (lf 3359091)) (node (node (lf 11476967587) (lf 109962706092076) (lf 11476967587) (lf 11476967587)) (node (lf 1477237858288345096) (lf 7969669054559328321544) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 1007667) (lf 999913477492162596) (lf 1007667) (lf 1007667)) (lf 819749699241558060))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 900819988146356278) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 972891882009591878) (lf 3178773) (lf 3178773))) (node (node (lf 9731940489) (lf 85769021210652) (lf 9731940489) (lf 9731940489)) (node (lf 101717107859607) (lf 13422510152) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 8560081965106489327636) (lf 15504007363) (lf 15504007363)) (lf 3342663)) (node (node (lf 18143888236565) (lf 123151745466408) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 136904835915977) (lf 792723697592205344) (lf 136904835915977) (lf 136904835915977)) (lf 3441021)) (node (node (lf 55528088969221) (lf 1116987273641672748) (lf 55528088969221) (lf 55528088969221)) (node (lf 8560262142083443769480) (lf 828752500516749320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121147447) (lf 114361558679590) (lf 8121147447) (lf 8121147447)) (lf 125353386082356))) (node (node (node (lf 1138699) (lf 918820090991149084) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1008906379203444790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2040025) (lf 828753600296828940) (lf 2040025) (lf 2040025)) (node (lf 3522845) (lf 8560289168072744091736) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 94561490010152) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 112157300310092) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029942616103) (lf 891795194289324054) (lf 61029942616103) (lf 61029942616103)) (lf 3391835)) (node (node (lf 1302559) (lf 1117019159478976552) (lf 1302559) (lf 1302559)) (node (lf 1876169) (lf 1044931878828441648) (lf 1876169) (lf 1876169)) (node (lf 7315742797) (lf 114362497417248) (lf 7315742797) (lf 7315742797)) (lf 10470088732)) (node (node (lf 30239724216359) (lf 1116992771199516724) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980237) (lf 828759097586614280) (lf 13758980237) (lf 13758980237)) (node (lf 141303956185273) (lf 7305703380186586021930) (lf 141303956185273) (lf 141303956185273)) (lf 1035933476740448320))))) (node (node (node (node (node (lf 286725) (lf 109957203165195) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 1116998268757737524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697804) (lf 8781442887394336833544) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153058410315055288) (lf 891813893100847152) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1155211) (lf 85769020833820) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 12214681654) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 29139004465171) (lf 1008900880973791272) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684976283) (lf 9150593979034708475980) (lf 12684976283) (lf 12684976283)) (node (lf 131407277777123) (lf 936838892513165334) (lf 131407277777123) (lf 131407277777123)) (lf 3277151)) (node (node (lf 2080595991) (lf 864785690750517292) (lf 2080595991) (lf 2080595991)) (node (lf 1876101) (lf 118761215451224) (lf 1876101) (lf 1876101)) (node (lf 7315693645) (lf 127557308317728) (lf 7315693645) (lf 7315693645)) (lf 3489988615))) (node (node (node (lf 1335431) (lf 125353654517846) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 6040502324) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 936859782294880264) (lf 16040714439) (lf 16040714439)) (node (lf 141303889002688) (lf 972891880533196848) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 7527046280383705464964) (lf 1008892084880834588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886352044) (lf 12885606464) (lf 12886352044) (lf 12886352044)) (node (lf 123160269275294) (lf 6051207677487115059220) (lf 123160269275294) (lf 123160269275294)) (lf 3457325)) (node (node (lf 12282159251) (lf 918834384642424872) (lf 12282159251) (lf 12282159251)) (node (lf 11732417495893667069982) (lf 15301640278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870068535266394310) (lf 999900282413105174) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441003)) (node (node (lf 53330676293649) (lf 864785692227010604) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 6124985639985762959368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040902862) (lf 7969786163542802956324) (lf 16040902862) (lf 16040902862)) (lf 125353654517800))) (node (node (node (lf 9463472261) (lf 123154631311456) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 15301640244) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 1044953873154637912) (lf 3326217) (lf 3326217))) (node (node (lf 1302663) (lf 900805693421453340) (lf 1302663) (lf 1302663)) (node (lf 30239992635415) (lf 918844280918343752) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589668568) (lf 6125057704176870785044) (lf 140752589668568) (lf 140752589668568)) (lf 3408193)) (node (node (lf 972878684649324680) (lf 109956934729768) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197744825) (lf 126458870415456) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258185) (lf 828753601236353050) (lf 7047258185) (lf 7047258185)) (lf 3408249)) (node (node (lf 15235080355) (lf 918828889097732140) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 7305604282303086018568) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023635) (lf 828755801064947750) (lf 2023635) (lf 2023635)) (lf 94567060389932))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 918834386655871030) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 7453178237092054122508) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 8781695123058330501190) (lf 3211543) (lf 3211543))) (node (node (lf 14027202705) (lf 10469720092) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 125357748158536) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076773038304280612) (lf 8560181044298291658772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244363)) (node (node (lf 51129505521677) (lf 7114276904) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 666609718516678668) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093896) (lf 101166210138144) (lf 136355080093896) (lf 136355080093896)) (lf 9060401163)) (node (node (lf 88255274414891845003001860) (lf 8486529189186280128556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 927853687049044106) (lf 6494001586253917896712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130743) (lf 7969849215037097885734) (lf 16712130743) (lf 16712130743)) (lf 425995)))) (node (node (node (node (lf 548875) (lf 13422878792) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 109957203165236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 999900281473581064) (lf 7449731147) (lf 7449731147)) (node (lf 1007707) (lf 999900284157935664) (lf 1007707) (lf 1007707))) (node (node (lf 1155085) (lf 6715389547731715719196) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 8265042170506912530496) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 8560081960708442816524) (lf 6510321755) (lf 6510321755)) (lf 3227943)) (node (node (lf 1220755) (lf 11543085096) (lf 1220755) (lf 1220755)) (node (lf 104466222497946) (lf 125358016593996) (lf 104466222497946) (lf 104466222497946)) (node (lf 131407277777095) (lf 7305658333195195957270) (lf 131407277777095) (lf 131407277777095)) (lf 3490145)) (node (node (lf 6375596055) (lf 94564040212524) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 5534653800828964536328) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906676909) (lf 6494001601647080685604) (lf 15906676909) (lf 15906676909)) (lf 100064618266664))) (node (node (node (lf 1597579) (lf 1106006) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 704564) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 999913475613114376) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227907) (lf 114361961480254) (lf 3227907) (lf 3227907))) (node (node (lf 647185) (lf 7527091322972686172188) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 1116998268757950528) (lf 1466419) (lf 1466419)) (node (lf 53332690051105) (lf 936831195797438484) (lf 53332690051105) (lf 53332690051105)) (lf 3260721)) (node (node (lf 10134659209) (lf 100062672109608) (lf 10134659209) (lf 10134659209)) (node (lf 106115691372703) (lf 1026943867054456922) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266164902) (lf 7969885235038023893014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 864785693569187884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 8559955857719852957704) (lf 1646665) (lf 1646665)) (node (lf 202317522337840) (lf 114361558663204) (lf 202317522337840) (lf 202317522337840)) (lf 9329000488))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 16643981364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777875) (lf 7010429357724455305228) (lf 1777875) (lf 1777875)) (node (lf 3293453) (lf 8191246185913173721150) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 918820091662532636) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 918844282260521032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 10404098780955983101962) (lf 1117002666804314152) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 869299194305118384) (lf 1035953265735155812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139051561) (lf 7969786158045244817434) (lf 57731139051561) (lf 57731139051561)) (lf 3506553)) (node (node (lf 1351717) (lf 1008900880974135340) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 792708304429383688) (lf 14564335817) (lf 14564335817)) (node (lf 1728691) (lf 936845490656772134) (lf 1728691) (lf 1728691)) (lf 1116987274916986924))) (node (node (node (lf 40134926016521) (lf 868363) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 1026920777310191670) (lf 103915460010125) (lf 103915460010125)) (node (lf 1549304248486510664) (lf 114358604791820) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326231) (lf 8191327257303536304202) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 1026906484061798428) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15638241507) (lf 972891878654148628) (lf 15638241507) (lf 15638241507)) (lf 3490125)) (node (node (lf 86322065875085) (lf 123152416636968) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 792723702222815268) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 891806189405683744) (lf 61030076604459) (lf 61030076604459)) (lf 85771235835932)) (node (node (lf 125355869642914) (lf 1116987273641803820) (lf 125355869642914) (lf 125355869642914)) (node (lf 1679437) (lf 936839991085285384) (lf 1679437) (lf 1679437)) (node (lf 13872496543863466164312) (lf 8560181054193896308774) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026920779659116598)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874287022156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1117002666804314164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 936853185225015304) (lf 14027448523) (lf 14027448523)) (node (lf 1711434936395595868) (lf 936853187909369904) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81000834017446539126980612) (lf 8264916049926136627228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 918839883140268096) (lf 4362477615) (lf 4362477615)) (node (lf 6510321693) (lf 8560145011103226118156) (lf 6510321693) (lf 6510321693)) (lf 3457321)) (node (node (lf 1220741) (lf 112155286732840) (lf 1220741) (lf 1220741)) (node (lf 1548461) (lf 136353133035596) (lf 1548461) (lf 1548461)) (node (lf 128108608413863) (lf 7453277321781414592534) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 6272523563778688778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 7969741127546529169444) (lf 7449960551) (lf 7449960551)) (lf 109960491499560))) (node (node (node (lf 7158066364012550996100) (lf 7114276875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 737332) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 8560262102494514708488) (lf 123709085556881) (lf 123709085556881)) (node (lf 3350935) (lf 1044943977549987910) (lf 3350935) (lf 3350935))) (node (node (lf 647215) (lf 100066027552796) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 123158187999296) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457348640) (lf 6051225691885624573972) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424565)) (node (node (lf 14563860617) (lf 105558888153128) (lf 14563860617) (lf 14563860617)) (node (lf 35738356162593) (lf 125351439925338) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498697) (lf 999913476552638486) (lf 57731273498697) (lf 57731273498697)) (lf 3457393)) (node (node (lf 2886000675) (lf 900814489246040108) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 7969885242734605287460) (lf 974899) (lf 974899)) (lf 327691))) (node (node (node (lf 1351813) (lf 125353654567012) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 900819986804178998) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 7969660049559096819724) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 1044949475510779966) (lf 3260687) (lf 3260687))) (node (node (lf 2214731785) (lf 112160655638556) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 13422477384) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 7453250299084138692628) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 10537361555) (lf 1026932871938015272) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119024) (lf 15301689444) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500509225) (lf 999913476821073946) (lf 66527500509225) (lf 66527500509225)) (lf 3375485)) (node (node (lf 55528357437477) (lf 11543429164) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668971721) (lf 6125057697579801018376) (lf 128107668971721) (lf 128107668971721)) (node (lf 958517) (lf 855785095410728998) (lf 958517) (lf 958517)) (lf 109960223064116))) (node (node (node (lf 9740205152082650513412) (lf 774704900767809564) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 100062672404534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843417) (lf 7453223273088327909388) (lf 1843417) (lf 1843417)) (node (lf 3277083) (lf 1071975472529522776) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 13690912844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1062977070778040484) (lf 8191327227616722354196) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277145)) (node (node (lf 103364630364300) (lf 1117018059967332392) (lf 103364630364300) (lf 103364630364300)) (node (lf 1876163) (lf 114360618803242) (lf 1876163) (lf 1876163)) (node (lf 1941613) (lf 972874282441244704) (lf 1941613) (lf 1941613)) (lf 1035913685262712860)) (node (node (lf 125355869642884) (lf 918834384642424884) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495254456089550860) (lf 7305676339897124077576) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 141303956299961) (lf 1071971071664439334) (lf 141303956299961) (lf 141303956299961)) (lf 918839882200645643)))) (node (node (node (node (lf 1335429) (lf 13690830859) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1008918473160097844) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 7969885227341442498568) (lf 13893198023) (lf 13893198023)) (node (lf 17181802684) (lf 8191246178216592326704) (lf 17181802684) (lf 17181802684))) (node (node (lf 112711552835717) (lf 819740897712701468) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477609) (lf 9150503900445091135552) (lf 4362477609) (lf 4362477609)) (node (lf 12913153249393756454942) (lf 999913475881549836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867)) (node (node (lf 10256632915856606773254) (lf 136347495333928) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12684992669) (lf 1026943867054456918) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941383) (lf 8560081966206000955414) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)) (node (node (lf 35736342749213) (lf 8412535047308448284716) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 936825697433911304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958118) (lf 7010555471708161441828) (lf 1958118) (lf 1958118)) (lf 9328836648))) (node (node (node (lf 2483101701) (lf 737287) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 15033172020) (lf 11611234467) (lf 11611234467)) (node (lf 941365585509941392) (lf 5534689831825006821388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 122059750834270) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 864776896402423836) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703204) (lf 1035933474525855808) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 141302345490641) (lf 738671705165398036) (lf 141302345490641) (lf 141302345490641)) (lf 3244351)) (node (node (lf 14564139145) (lf 105560230330408) (lf 14564139145) (lf 14564139145)) (node (lf 175926222913568) (lf 868442) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274537) (lf 738675003700281370) (lf 7047274537) (lf 7047274537)) (lf 3391859)) (node (node (lf 12013838499) (lf 918828887755554860) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 8191029983444245594120) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 1044949473765949476) (lf 811059) (lf 811059)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 15301640203) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 109963377180726) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151174) (lf 936831195260567564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 999913479773864006) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 10469687324) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 1008916274808094792) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 114361558532116) (lf 15504007331) (lf 15504007331)) (lf 3408201)) (node (node (lf 18143888236557) (lf 125351037157416) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630403) (lf 16643981418) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 891802890870751264) (lf 136904835899593) (lf 136904835899593)) (lf 3473789)) (node (node (lf 29140078338053) (lf 11543461932) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 7305649318299359805448) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 972878685722574886) (lf 7986798679) (lf 7986798679)) (lf 126452897726516))) (node (node (node (lf 106507) (lf 85767678656540) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930377) (lf 7453232280287582666764) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178785) (lf 8781695132953935151192) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 819749693805658152) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1117004865827717196) (lf 16711622839) (lf 16711622839)) (node (lf 57731273252903) (lf 114359275880470) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 2214846491) (lf 15435874344) (lf 2214846491) (lf 2214846491)) (node (lf 1646725) (lf 13960151157) (lf 1646725) (lf 1646725)) (node (lf 7315742765) (lf 972886377069330464) (lf 7315742765) (lf 7315742765)) (lf 10469212171)) (node (node (lf 56628003282983) (lf 12214255668) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906513101) (lf 7305703361494888349704) (lf 15906513101) (lf 15906513101)) (node (lf 141303956054201) (lf 7969786166841337839658) (lf 141303956054201) (lf 141303956054201)) (lf 1116998270033264704))))) (node (node (node (node (node (lf 548869) (lf 109960223342664) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 12885426228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 1121531562716496056) (lf 909828291610361904) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269899) (lf 1116978477548240924) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825608357357961290) (lf 7305703363693911605260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309861)) (node (node (lf 29139004465157) (lf 1026915279751708712) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819194011) (lf 123158993305676) (lf 12819194011) (lf 12819194011)) (node (lf 128108608643271) (lf 7969732112650693017622) (lf 128108608643271) (lf 128108608643271)) (lf 3318163)) (node (node (lf 4228112411) (lf 900814488306352172) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878649868420) (lf 122059750285406) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 7315693613) (lf 130855843250208) (lf 7315693613) (lf 7315693613)) (lf 9060122664))) (node (node (node (lf 1597575) (lf 126452897726550) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 123151745466420) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 1044949474571255856) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980976582794) (lf 1026906483658752028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879678096) (lf 1008911876090445888) (lf 11879678096) (lf 11879678096)) (node (lf 123160269275294) (lf 6124994653782087483412) (lf 123160269275294) (lf 123160269275294)) (lf 3522861)) (node (node (lf 12282224791) (lf 100061329932328) (lf 12282224791) (lf 12282224791)) (node (lf 1432179319744348190) (lf 15435874390) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9076870068535266394278) (lf 8560145016600784257046) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457387)) (node (node (lf 10625612834976808796176) (lf 8265006130714777223212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035937878814244998) (lf 7453151213295266594824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944113) (lf 8191147092427720228900) (lf 7449944113) (lf 7449944113)) (lf 126452897726504))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 15435874356) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 6272559594774731063308) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 8265042150715703230492) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 918844281186779208) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668560) (lf 6493992585651732906004) (lf 140752589668560) (lf 140752589668560)) (lf 3440961)) (node (node (lf 118759605059720) (lf 1008916274136809512) (lf 118759605059720) (lf 118759605059720)) (node (lf 141300197744817) (lf 1117015860944126048) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258153) (lf 7969741122048971030554) (lf 7047258153) (lf 7047258153)) (lf 3424633)) (node (node (lf 12013887651) (lf 9150503889449974857772) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 8559982879317617229832) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023603) (lf 936842192121839654) (lf 2023603) (lf 2023603)) (lf 94564040146955))) (node (node (node (lf 1630343) (lf 15436177510) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426882121) (lf 738667307118886924) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 972891882278027338) (lf 3227927) (lf 3227927))) (node (node (lf 936845489248239752) (lf 8412724189696705167388) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505322663) (lf 126457259802696) (lf 135802505322663) (lf 135802505322663)) (node (lf 13134604255219359170596) (lf 936859783100186644) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260747)) (node (node (lf 51129237020685) (lf 136347495645224) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161600707) (lf 666609718919331852) (lf 14161600707) (lf 14161600707)) (node (lf 136355080077512) (lf 891803990382395424) (lf 136355080077512) (lf 136355080077512)) (lf 85770966990876)) (node (node (lf 125905692565667) (lf 1026915280154820652) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532298) (lf 828753600028393480) (lf 113263389532298) (lf 113263389532298)) (node (lf 16577781943) (lf 936857585284857894) (lf 16577781943) (lf 16577781943)) (lf 900819990092513334)))) (node (node (node (node (lf 286739) (lf 13422362635) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 1008916274136809524) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1044936277747367944) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 1044936280431722544) (lf 1007725) (lf 1007725))) (node (node (lf 42334217805837) (lf 7527046286976412385308) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 8412616123096857378880) (lf 7449600047) (lf 7449600047)) (node (lf 6241869901) (lf 114361558466572) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 10537312403) (lf 100059182432296) (lf 10537312403) (lf 10537312403)) (node (lf 103366039781530) (lf 126457528238156) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407277777063) (lf 936839992024809494) (lf 131407277777063) (lf 131407277777063)) (lf 3514795)) (node (node (lf 6375858207) (lf 1008900880973856812) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 630578716770140168) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906480301) (lf 828753601907441700) (lf 15906480301) (lf 15906480301)) (lf 100059182333963))) (node (node (node (lf 1335443) (lf 704523) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929636) (lf 123151745499188) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085573321) (lf 1044949471886901256) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 114362498351174) (lf 3252619) (lf 3252619))) (node (node (lf 253963) (lf 819740899860201500) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 12885639232) (lf 3691421747) (lf 3691421747)) (node (lf 53332690018337) (lf 7969669061156398088212) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 12416376981) (lf 1116992771199516712) (lf 12416376981) (lf 12416376981)) (node (lf 12819292319) (lf 123152416637018) (lf 12819292319) (lf 12819292319)) (node (lf 9076870067985174806694) (lf 8560181045397803286550) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 8781316786604770230280) (lf 57730333745223) (lf 57730333745223)) (node (lf 202317388120112) (lf 972878685588357156) (lf 202317388120112) (lf 202317388120112)) (lf 136348502523944))) (node (node (node (lf 1155205) (lf 15033524320) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 864791191127326774) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728661) (lf 7305577262904345001996) (lf 1728661) (lf 1728661)) (node (lf 3162383) (lf 8560181067388035842110) (lf 3162383) (lf 3162383))) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091763) (lf 112163608428616) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 936839991890591764) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 13422362664) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121032777) (lf 8560081968405024210970) (lf 8121032777) (lf 8121032777)) (lf 3539321)) (node (node (lf 29139809902627) (lf 1026915279752052780) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638077641) (lf 891787497707929608) (lf 15638077641) (lf 15638077641)) (node (lf 135255098540210) (lf 7969786164642314584102) (lf 135255098540210) (lf 135255098540210)) (lf 11543085067))) (node (node (node (lf 9740061023700435124228) (lf 16644104312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 100062672371766) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956297288) (lf 972854491231813644) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 8560262138778398425162) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 112156226535500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906709733) (lf 999913476418420756) (lf 15906709733) (lf 15906709733)) (lf 3359063)) (node (node (lf 103914386137229) (lf 15033172008) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646787) (lf 792723702625468452) (lf 1646787) (lf 1646787)) (node (lf 109412288176133265261609034) (lf 909820588183601184) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1026906486007955484)) (node (node (lf 1026915284114751620) (lf 11543593004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254456089550922) (lf 8560036922513145774088) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 1693419988264583272) (lf 972891879862108198) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1116992772206690358)))) (node (node (node (node (lf 1106053) (lf 1035940073541779532) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 13422362676) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027448519) (lf 8560145008904202862600) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 8560145030894435418160) (lf 2105581) (lf 2105581))) (node (node (lf 95118293082253) (lf 8412490002516081475612) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 8265060184905422045248) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241755165) (lf 936857583540027404) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 10537312389) (lf 6040223784) (lf 10537312389) (lf 10537312389)) (node (lf 1548445) (lf 125351037190230) (lf 1548445) (lf 1548445)) (node (lf 131407143526599) (lf 936845489583030294) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)) (node (node (lf 12819095703) (lf 11543150636) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927759) (lf 8560036937906308562980) (lf 7449927759) (lf 7449927759)) (lf 112159246352424))) (node (node (node (lf 1089541) (lf 9329000538) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1026943867054456884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085524113) (lf 8560289124092278980616) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 114362766786634) (lf 3449251) (lf 3449251))) (node (node (lf 81605370723245044590002182) (lf 7379562406379015110684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1026926275271098432) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457315872) (lf 936833394820726804) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473717)) (node (node (lf 14564139159) (lf 105559156588584) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028272) (lf 15301640282) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498665) (lf 1044949472826425366) (lf 57731273498665) (lf 57731273498665)) (lf 3482023)) (node (node (lf 3422871587) (lf 8486403088396713525292) (lf 3422871587) (lf 3422871587)) (node (lf 1477237858288345158) (lf 7453160220494521352200) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1007715) (lf 8560181053094384680996) (lf 1007715) (lf 1007715)) (lf 1138728))) (node (node (node (lf 1105927) (lf 1117018060974129252) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 8265042165009354391606) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232775720983) (lf 8191020978444014092300) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 8191327250706466537534) (lf 3293455) (lf 3293455))) (node (node (lf 3288473609) (lf 85767947468828) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 1008916274136957000) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 7453277320681902964756) (lf 15369789635) (lf 15369789635)) (lf 3260743)) (node (node (lf 711654513434574986) (lf 112157300195368) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620096901296) (lf 136354743648356) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136904835916005) (lf 8191327230915257237530) (lf 136904835916005) (lf 136904835916005)) (lf 3391869)) (node (node (lf 29139809902597) (lf 1008900880974168108) (lf 29139809902597) (lf 29139809902597)) (node (lf 119311039013001) (lf 6272631650169745866760) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121147495) (lf 891813892429758502) (lf 8121147495) (lf 8121147495)) (lf 112155286732811))) (node (node (node (lf 9740205152083120300038) (lf 85765396955164) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8707709976289488486540) (lf 12214550582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16711885001) (lf 936838891842076684) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 1044957173300133982) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 10469851164) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008918473160212556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 8560262109091584475156) (lf 1892455) (lf 1892455)) (lf 3293529)) (node (node (lf 846763051944411276) (lf 15301640232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1679561) (lf 101166881923120) (lf 1679561) (lf 1679561)) (node (lf 893035) (lf 108863999754272) (lf 893035) (lf 893035)) (lf 1035913685531148316)) (node (node (lf 1368103) (lf 1008906378532012084) (lf 1368103) (lf 1368103)) (node (lf 14027432139) (lf 7453250292487068925960) (lf 14027432139) (lf 14027432139)) (node (lf 136905775456441) (lf 8191327237512327004198) (lf 136905775456441) (lf 136905775456441)) (lf 105562176667712)))) (node (node (node (node (lf 1597573) (lf 6040502283) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 112157300195380) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 8191246156226359771144) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 8560181059691454447664) (lf 17249018081) (lf 17249018081))) (node (node (lf 112711552966797) (lf 900805692213329948) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 112163071557696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15034212558) (lf 1044949472155336716) (lf 15034212558) (lf 15034212558)) (lf 3375405)) (node (node (lf 10256777031044682629126) (lf 426024) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 123152416637014) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 8781442895090918227990) (lf 135805726941351) (lf 135805726941351)) (lf 3457383)) (node (node (lf 53328528793629) (lf 819749697295401004) (lf 53328528793629) (lf 53328528793629)) (node (lf 113812943986883) (lf 8190984947447971807240) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040902862) (lf 7305703376888051138596) (lf 16040902862) (lf 16040902862)) (lf 6040125451))) (node (node (node (lf 1409392645) (lf 1106010) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1035953265466703924) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322190992) (lf 5682263784414951669772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 127557308973160) (lf 3227913) (lf 3227913))) (node (node (lf 1695889) (lf 8412580074508629049372) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 126456722931776) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 141302345441489) (lf 114359141662740) (lf 141302345441489) (lf 141302345441489)) (lf 3277119)) (node (node (lf 101165137297544) (lf 1116998268757737512) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691421881) (lf 16643981402) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500754985) (lf 891797393312579610) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)) (node (node (lf 15235063971) (lf 918828888023990316) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 8559964864919107715080) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 8191327236412815376420) (lf 679987) (lf 679987)) (lf 864785695515344940))) (node (node (node (lf 581639) (lf 126453166194790) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 918834385582129206) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511405016791359471638) (lf 7969669056758351577100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 1044949476047650886) (lf 3227925) (lf 3227925))) (node (node (lf 14026940557) (lf 1008892084881145884) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 123158724870216) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876069) (lf 8560145015501272629268) (lf 1876069) (lf 1876069)) (lf 3457353)) (node (node (lf 15944730714125) (lf 704552) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 747672312786239496) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 909817289648668704) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506557)) (node (node (lf 55528894341157) (lf 8412724198492798189612) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 936838891573641224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798647) (lf 999900283486847014) (lf 7986798647) (lf 7986798647)) (lf 136348502523956))) (node (node (node (lf 221195) (lf 85767947091996) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 15101272265) (lf 936839991353720844) (lf 15101272265) (lf 15101272265)) (lf 3211553)) (node (node (lf 14161240211) (lf 864785690750451752) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 13690945612) (lf 16711688377) (lf 16711688377)) (node (lf 61029808136231) (lf 972859988789952534) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 2214846487) (lf 868392) (lf 2214846487) (lf 2214846487)) (node (lf 15369576581) (lf 13960151163) (lf 15369576581) (lf 15369576581)) (node (lf 893029) (lf 1044943972181000224) (lf 893029) (lf 893029)) (lf 94567060045864)) (node (node (lf 56628540153895) (lf 900825483422728244) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027432077) (lf 936845488643506184) (lf 14027432077) (lf 14027432077)) (node (lf 136904835801273) (lf 8560081977201117233194) (lf 136904835801273) (lf 136904835801273)) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p26677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b021aac68d0e821af21a6c3550c320d32337c7510cdd3f0e011802f04213f0603e80d3049201040484fbf81d604727dec2f905553eee04381951f090c9619983249f73076474c4fb7837207c27dac0bd017e12a27bcc4251ef11956030804700f102de32a80b69f6711fc2644fb18b2a2a127d7c0e5082e032a7c2c0e50ccf106406546358c6a0252329c059016e016432987410cce3e127d6c335034d3e167c2811c9f571b4431d4fa98e721b3c366833c9f4f19c43694f8786b63e1a344c689016d3c161428f049f4b039479146e38ea61b8a791c08901950f9e04583e68dab02dc791811e8c9f02dc32786530ea21d0431d86d500e2001c1ca43eb81160faa7d1c06501953e8620c84a89f3f10647cec4bb09493e6e16386909f33109c2544f97807202527cac0bf05553e4e31f869a9f07035c2048f829f1f3e3c05b4f918116032a7c7c6530c7e01ca7c6c241054d3e2e02c811e9f1302f41534f878ada0f827c2c2c304213e0e11683b30c5f01643174f8185320a6c4a04f7f8c9e02da0fac1f5040d1cf63ac873d0b813df602c821d007a01ba355c63f0d553dee06a822104fe1a427bcc5210b493dde06480c106be0faa7bac17b017a0c9419982aa9ee70324787c50f0b491a4602c8f2d0e0e1a44102800f000a3c3a796c0590c8619ac79646898d12082a35fc72d0d7d3dc612082a29e2b005405b8f150c551a76383869c8db706ec13b46c38d861b6a7b7c343055519de36087070ced18d631a80b68ca3194405b4f6d9eae0cf27b5cf41034d19d60dc86749e9301447a44f698c7e192a7b3c0ef023912262468447093612227b2c49b168508de04082369ec70a5c19e4f6184e609e47afc0dd05553d7608184610281198e33187510cb6042a7adc05901aa05fc0d3811d1e4a1a027acc0bd05550e8e033841706ba0e8a79cc08501ba099479c4f578e8e1b1a7aac5ef1ea718543a287590ead1a5639b86949ea311d422946fb8eb21bea7a7c55709e93b4614e83368e8f1d243a346578cae02da34bc6971da20a7a7a6c41b0b413d2e20d80ca9e9306e40f54f478192168234cc239016e3c5434c4f458ea21a5a7a1c7410d193d06340863f8e8218fa79dc05d04423cea79fc05b016e3c8c0914f3d8baa0af477785ee9e7700ec03746498ea6192274dc5c10c2a3a6c39d4f39809a0282798c08100ba06d479882391e431a2c78fc7530d311a26790868c8cb3017479846358c9e1d4432346338db602dc31a86588c531a2434886290c6618ec36c8f1e9e6f194c05b462f816e193c32986290c5e18ec36a8f1f9e3e01ca79ac7410da93cce34887070db13cc60da82069e5f0d6c22d839c9e5b01bc001811c9e57011c7594f29811610540654f279e4602da318c631016d3c963a086669e47199c790c7410ca518c631886548d5f18cc3574f1f800e0e5a0edc7510cc5075e0ec899683a7074c0ed81d713213c7602d803d01aa3c6e0378f03816e3c0c31d467580ca0b5410846698e5a19d2318c6310cd20472785cf0b0d113c660c2811c9e2f1d4434446718ea619c2368c7510da13c563a986509e2719f40d44f118cd21cb43474f0f823a01bc786c6631e171d4431d4f098ea61972783c6330d211c8e3ac872283eb1a4405b86330cad07b60f6801d03e93c160da82048d530a7c05b86a91e071d443274f0180ca06e4108473585fa180a31cc6390e693bfe033835d074d3bf600f803303d53aa60248ea88eab1d5430a4efb884612a277cc46713a93bde234854f1db53bd60e181c50b9d3bce23b8ef18ab61802777c7450d671d6435946378e8e18dc36383369ddb0a4419b4ee78bba0e4c22e44b58c2a12d477387569dd7179431082fb0c093ba675f80348d771d8c35d4ee78eb21c22760c1a306711cfe08981728d6b0afc30a8ec10d6917c62e885f08df31cfc2e046798df21d8c33c4ee58ec61be2377c7630ddd3b8e185830d057208fa770c7490d693b7e0e4823e9dbb11cc30f86009db717b4221c4b30e8e1d243854439887202fc22141bd837a06ec1874ed9811206ec11f4ed7811610741b283ea9da73b4c6154ed58c3e1822769cc2f075e306a768c7510d513b3e18a830e9d9b0c6430e4ecb80ce0e8a764c6d70a231cb433445078a0e14442e74ec78186031c01a4ec58afe174c2758ec38c2a1c54760c7490eb53afe0de81bf0b9d3af6033841d07453aee03386010bc60eaa75cc42701953ade31086089d6b178c3034eb380c20f6403c4eb188321102757c5670ac6178c2e74ead80c2038403c4eab80c20f4c03c44a3897a18721f1c08b06be0f8a24fc4a30192127a754c06101c60f4403c4ea7883212921f1c3f7082a0f8a1e4c41707920e8a752c615066e1d5c3ac86c49d470c7430e4ea18636187274fc48f0c1a0f742bd84871d3b185437c8e9b8ec61d5274cc5d10bde139474bc7450e271d643894e958c1a123c2c48e93849a3a4630a86a50e6e1d72747c58f0c393a36306848f07ba122a10cc521043110be217843701953a2e30f82fd1d1312043024e8781fe055a742c5d10aaa11a42f94e838ba2176c2f84e818892112c01a4aa18b060a6c2d7421983820862546c48d0c1a126c22384869517160424983ee94af295c23284671519295e54584691541295652b8a5508d229aa52bc46508ce295a73fc29b0b0609322f6c5d10bd9) (q (ReplayFast.packedGroup 6 0x17ba852c1c10425428e786811c8393013c05241c7838e07242e750a18372084a84fd041063a028a84ec4a7213702f421f509981ca10fa84bc05d0362189a7fec35d1ff9425607786d4a127020c205870ea12308b46f0508f8516063c79b508d895e30b2845c0dd04b20292844c4250751421e20b843ca10b15fc82650838a864206275907f9d2e17ba83ec4cf09d141ee79180cb010e0c3a752c29b1d4940a68148570a0f316ac83bc6390e9540368068394a0eb1c343ad507381d603bc61f50718c5618f236ac05b0da93e4e7c98236a0df0914836c1b5046d41ae02a84f103e141a602a8034a0cf06cc1238236a0cb179c2e75063882213e41cb5061817e084c00e8078a0bf064407c812a9e4f05fc7938120a0bb0c7c11a8308a0b709ac82cc0dd0149415e77086c6a0ab0ca41598308a0a7027c0bc5051a09e24742a38a42a09f15442a1891a9feb0d5c7fa84c8a09b1334272504b89021312824c6210c39411e27187150e4941162ea873aa0871cec31c85aea083037c052503f8c02170c27a503d855e1ae415e471b8af2408a34fc71b0d3d1c2638484b2a0771d342f850398e8a17c281bc58107e1135e26c84d7006940d60898452a0670a6c1275031862a1872817c6150b6217c2816c3130c3940ae7a985ec8dff1bac37f50238106020481150298e8e1c92813cf530be140960d18168a047133c2b946d980ba1b6479a8f0720433cdc0058206a03f020c206870ea03b006c0f543bf86ba0efc765501b809e028a80cc05103e1405e1ad83b31d930e5c7d580728247016c22d87591d92048a80ac03f00b60344809875303b6191a809c1610121404614083350645403e14083350cae1a34191500d9f5601c2084c0430211402e05f85a0a0130384755c0491d5514760c582c70239145e07282a686d3145c28e85ce86cf0da41b385cea00f0d0c7ff5005882e0e92801c3c51d9540060d88f7d1e160812084c1d102113ffe07282aa9ffb0f041d24ffb82ba069a7fcc3490c393fde19883171fed05360c3814c9fef0acc187432b8656032a7fac19b1f093fce0cd8eb89fe303c40954fef884e168a7f6c42307553fae1ae8fe988463b2a759c0e31d653f9e01c806e9fcb105c7654fe38d661b1419b4fe19d7e07c2788c11f1e220832137c417087509b6137826d0c390d161a2861c9fbf0d747654fdd80660e1a7edc45b02453c4e3878f129fb312ec2204fd786c63cda7dfc35d07553ebe01281ea9f2f09040524f8b82b2042a7c3cf3b1f0700ec32e46b18b821ac213ac425019509c613a861b04e13dfe2bf87269ef73b0c27446ed8dda192a799c4f103d93cc606f83ff01493cbe32e806e8d2f020412181b30d2d197e32583638cbe042a19cc6150d9a0ce21b0c36306c2173a78ec04d04de100c0524ed380de3c3478c46ed8c7e01ba17ac6ed0eb50bb617685c705e91d8e79983968ca70194329469784fa1a5a31ac07d0c6907d602e81f48d130174344476181063e0a314c05f0c511d7e0bf8f1c8ebb020c7c3475988163cba3abc5311da51d4e0bf8fbe8ea3019c7d7474982fe3e2a3a0c17f1ef51cde03e8f968e5b0a14798472b80a207aa039c05900e501be02c806e80eb016403a407180b201c203bc05900ed15ce30585728ae3182c2b8456f8c1615ba243c60d090d139e2e984e689d3174c274414d80fe0532102c05d0409025603e80948473020411c414f80fe053a0a8c07f02a10e6602f8398872f017c1cb409180fa02421cac05f07290e7602f839c8737017c1cd420980ba0822106c05d0419081e02e820684170174105412380b6048a08fc05b023d048602d8120823b016c08e43df81060f7a049c07d01250afe2ea82be8583175416042bd8baa0af211dc08104750f8604183e08bdf17442f7448b8c1a122a2f9c5d10be513ae2e984ea89c7174c27144e58ba6139237cc7490df11c563a487148e4f1d643ab46e98eb21ba2350c7590d4100563a080148cbf1d0432f470f8ea23dfa313c7510c4d1b863a8872a8d9f1d4437046cd8d9e1b3235cc6cf0d711a9e36786a68cf71b3c33d470d8e1e1c32380c70f0e011bc638786f08ddb1c3c37647218e6e1c9a38fc7370e3d1bae39b86ea8dbf1cdc36f47178e6e1c5a2e0c7630b811c6e3b187208e0f1d8c38d46878e0e1a1a382c72d0e091bd639686f48d071cb4341462b8ea618aa342c7530d0918563b086148eb71d7c30a47578eae185239dc75d0c2918b63ad86148b831cec2e040158c5a0052315c62b0029189e31380149ed7035402c8f6a9e0b01747824f1981de016c78c4fcf82fa3f3a244c60d09113bce2f18ef29dbf022476f4fd580aa3aaa1e4c067079102a604280a8814b0214052421980ca0862108c06504210f9604583e487d3022c1f4421580ca0852109c0650425085e0328216847f022411f43a580ce0e92095c0630255028e04280a28143021405040a7810a029a03cc06100f13a1e0438e8682af021c0ab43a780ce0e9a1d4c06707513af61b28ebc9d5b011c7564f2b81c63caa34bc6970471197631e87530cba042a7e9c58b0c393dae7b5806e9fa309040f54fcf80fe03b40ad814c9f9b0ffc21e46a58e6e1a9279dc0d71e753f2e2c782729f930a0406c8335053d3f1e31183191d1d3d9e0c3805d058e3d9a7e2c4f1070d0eae03383aa8d833c9435e468d8e0e) (ReplayFast.packedGroup 6 0x1efc14e877e8f8b1e844138ce319720eb406380bb00ce01840128c33183e38cc1d78c2d186e45b426286170c32188c7ff87f7087a30041ff829b04f61f1267bc3fd087933d605d82a699c711d4413c7a108a2209a423c21d1b59209e1d680c7018a211c2538826908f031c0628061108e129c6194847858a1fac671884699d30b1c7244ce388ce2082668c06700ca379a660ce5b076a397a3d0c0670f42338403080670f42338c0318bab196312ec0a04bab875a44a23d0c3ad018e02ec5d583b307621e8467b8cf11fb233e23d0cbab058a0eb465891290f42458c66447a180ca333c10e87a099630eb45d583b1196232e606380c5095132c6032806300ae33d46778cd1196212fc660913907fa33a48ac8cb8a273031c05d843c99d303bc0bf80d507da0fdc1ff8ce918ae102469fc15d1a7d17062e0874297570184031814108ea018489f8baa858b0eb406380bb00c212ac162913922cb11045d4515f8dae3cd42888f370012047a89cc4ab0fd6457c16283ad018e02ec03091390882302289cc13b058a018406380bb075a11046154e4d899e15e4272452d89aa13d225bd13917dd110e05d85670b1a0a9a162c443058a04ec8b242c58a5a14c422183ad004a45ac1d8916f0be61d3438684b7096612548b68e4c83cb06c413f803d01aa1d0403782c50c7618f415f8f170d0a07941038f6b899a138a72ec28b1f35393606380bb00ca018c2208d331bde36e40bf803d043a3dac1998e4d00ca37bc0318d330e820b0c72e516fa2d60ec42968443075a1fac06380bb00ca00942208def22da36e410e87aea2db13c480c516b8fd6457c1d680c70176019c8b6452d888645941d680c70176019c296916b076a11448b6c4411cb545ae3f5915f00ce04ec731452d87620ecc22183ad018e02ec22884411ce5110e1d680c70176110c29683b322d3110467847978d660b02296c3ad018e02ec03387968a5314b42e1852888870eb406380bb00ce110c3cbc44119c1110e1d683b12252110c3f585668887019466785310fd60e042788cc9043a1ebc3cb85f30926110a8b2c3ad018e02ec8b2844119b9459622883ad018e02ec8b287eb22bd459e8b383b5076238d28b3ce31076639128b2c4411c7505be0b780a0a2c713c48954d3f80fa00e4049864b0c8e18fc792870f00de07ec08e465f82c2197a631cc631a7e057c6344c6382c2056c631426984d20a8a8b0c2c705163c9a8afc46908c620a28aec3810acd456e1ad83dea12b061484a5159818a008c8878156a2af03148aac33f0661454e3a291518d660af28a7c1df0b0e13aa32fc65f01253b2600980051d91439e2c390e6a29b179417d8602a2970a7419e4d9180ce01940308be91b22089c6e5514980ca01845f68d93044e37328a3c6b1057921463f681ff10a145168429143a1a20af272ec0c500c634cc72bc2c70662394a726c2ab1c491fae89f87eb05fe11ec72680651bee018c69c8e71105a38cc3f580c505fa39743c682c70662395a72ec2211c533ffc7144e4d88f620b471980631c9a34d441380c701760ddc21f4e4d8fd60bfc0328067105a11646f58e5d08f638cc3f580c505fa450c3c682c7066239328a1c06500ce37ac11091419ffe3872719c06700c601846198bbd08b2307a692c29d0fed1fae23d913f0fd5209e0318067018e02ec2208e711a6a39741d8845910051fae031806700ca390c71e8e331a4a377c22c91410bc6179441387eb03fe1e6a8a0ce4300ce38cc0318d2508b2181431087f71ffe1e6c14e8e0ca27f031c06284a6a27b031c03380650bc644ee2d0852ca273086c6015053863a414a89bc0bb055544d60328061226a44dc6c9822517bd44de0328061043e08ac5f6513580ca01846178df3043a36f2899c221043a366a898c06700ca44be26a852aa25b0884702512b802e00940f85129818e02ec220501183024042893c27f03e918a63148206a24b17242e681caa24708fc890c2b3223f0c54185511d8362446e1468206a2333b1c1d25117884a0e9288ac0bf0b45444e076815f029d444677a8210a21f0c5c30e4151890a0542886c0530069442e142820ca21303f4095510781b601e282ac31320a9441603180610281440e03282130056032a33cc7450e26138a0b4c67902d144062c483ee9d9b188c76650ff88920e1a87ec5e50ac6180287dc4cf09c543e639885aea1ef186c0ba81730096029287ac589011e2a2e39d86eb07e90bd624982f5151515be2ca84d30add0dfe18e858f013e09da1b8c37106fe00d2879c04f01511cce38a8732a1e3218429e87b0a1df150c2a8854f0f4a0dec3ca50ed8bc6180e3108602a1d718b477082bca1d3188423d8604a1cf075427550e580560842871c431099143861ee8a8ca1bf0afc35c874f0be143762ba861ca1b7125c2488810a1b3163430e50d78aee431a86ac085011209dc138858d2161434e27290d18e2e1ada867c2af057d433665e815d1885432e2ed90c78ba2431a864c4cf09c9431e7a990c58aa217ba861c11302e143062a384e4890f0f7424350bf87ba15ca85ec31b215542ee2a387b08a0b14142e750b98e7618e42d450b78e761c5c27150b584ee42ce05c82aaa02f102480b50b1803200ac0f8481b8aee160440d50af8b021d6a853c6b9214d42b62208404a15702140438174a15302e415350a78e9e))) (q (q (ReplayFast.packedGroup 6 0x1eee3e28cd887230fb420783ad00c632b467b83ff097e30f4651861d03060e4467c8ca88723018c0308ba1019e00e41d98cb300ca329c02b8017004a088413f83910c6a1efc65247918eca0eb40b780630f22116c8948cac8f2305bc3b2840f0dda0eb4162806500c61e441d987bb225232b4667818d1042314c1fd840319ce1fdc66c88278106015c3bf4821875a44a42ff83ed0f8a3364221c4430fef44dc1a5c34b1ff11f16067803900ca333c02b8017004a088413f83910c6a33243dfc24109e207ba3ddc0c7017645a23c8c061018e02ec8b2476b80fa020c5c583fb174d1d96033876519c211441624765858a11d45d544bd81aa12f2395c6b905811bb61628451027f018c030813e8a6b17642f844bd81de34fa24cc21d0f350b160b78061058a12f429a8c2b0d221264030845509861bb4410469180ce018460d453580ce018c29a8cd10d2234ac70c84570ec91a460338e5a8a6b019403183b11bde34cc3b58e24897b0b140b783ad018e02ec0318057004a12f434883b307621cac29a8caf1a3234ec06b822122da341c21e8cff007a0fb41ff81830722317a29ac16f0a6a1a42395c06500c614d4688469182de019c03280630d2237a43958d0c8d2305bc16284bd075a031c05d806700c6015c01286911a5a32ac68983b501ae088413f8d2f22da10f46818cfb07ee00f40c18d2900de424c31d469182de0b1403386911c361cae22b882c8d2309fc25e822101ae05bc0c68bab09321a447cd82c30e561e423d0c5ef1dde0afa3c8c0671c961314062862306611dfe06b822104fe1c3c36a863b000601ba3b5c45b0ecb08843cd472b88ae1e6a25ecbab02de019c0318061097a30745dd853588b620b225ec16f058a1264033806300c214d45fe8bb508ae12f4262453588aa20b225ec6231a4a1e6a1a4c62309890b160b782c50a6a0d2425e46ed895e2f421a4c349226d14d630c8499075a031c05d84c508810b160318061058a051a25ec0671c6638bc1d88e3a858b05bc162834b226d0c162a78828858b126430e84c5058a44da0f9c3b103e50b161d6912900c20d0c18284bd0a6a0bfc22182c48a6b018461544bd881e019403180570762360c6f78d331ca6035422d876522c10c161d6912900ce0c1466082ff08850c1624c806700c601845e78c1d211a2ed422b8820858b0ebc1d88c2e83e70ecc739416f8f42209c67187c5097a05bc26483ad097a018c0308cf70c3a33e40a3416f8f8a1e844138ce3097a05bc26441e5836a07d20b7c7a1104e338c3e281e5076214d41d9806700ca018c0b791671b1637e469d8e2b01aa05fc3a0822104fe3e6c16191571cb105be3d0882719c61f140f283b10a6a0194031802503e63464688916d0442341c18a816f18be09243bf41f38f42338c3e281e507620b14032802503e6373c6ba916d01aa05fc6d28f7d0c7619047a2868303520c540328dcf02de322c0ae8d4d060a37f436ec28520cd07ce3d08ce30f8a07941d882c500ca009406b81f31ad645b40bf8d95007a089c03786410d0606a40d683351bca0c54181816f1a8e057464041f38f8a07941d88ce30f421dac1f683f703e60ffc12086ed0dba020c64d41f399c61f140f282210ed60ec43d083ad02de1cac1c081f30f2232441248dae83e7005c01281f28f23352c3c8476b875a44e2395c2210efd1bb613f8221076200941f683f70dba31bc64d916d08121d7c63c46dd8442035c01c86ec8a6b12f426483ad19ee18720f2c7a1104e338c3e284bd09921e844138ce30f8a12f41d680c500ce0194031876b1c6234b46f48d7d01aa05fc0f28e63044a33dc30e85351c3609fc3a08f9b05864554725453580ce00941a486dd1b6a00f403380651bd2089405d806f0c7618f478b8685055206c4120825703c6380c29a8659850a196236ec2630e5507962988ce300c6019c3b58d2d0f421f146be817f01aa01946f482c5004a45b41db8db50dba00f410e81b11efa1c4c359863d0c821a1434181ad06663ffc70d874103ca433c12581e08ed7338c0318061028e1f141da88270f42338c25e83ad0176019c03180170f7e35fc69780d502fe362467b861d0fee427c0898c990ed6455c727476b80c6019c697817f01aa01946f6828b058e3e6c3f487410ed6087470f808f1b6e098c3dd47f780c6019c69780651bda455c727828b1f3608743fb8db699ef031c05d8cf69b13018c0338d2f00ca37b416187411c3e02ec7de4c87843a40023dfc0bb075a031c21e83ed104e1e8467187c5097a00948b683fd07fe18746438d890f7d1e4614d87908f7f0eb46a587be8ddb1bb439b4d89852208846c847bf8f220a6c18a87be9a970bfc8ae4c878c3a40b40338065226e372c6b88c871b3e035401c8f7d0c7a192439b8093048e05746fd83051a9512f603386231b1237ac71484bd228138a603391371c3137ae31183b11bd612f489b8e249bd738a47384d89875a031c05d806500c6015c01280d71bd60ecc1d88fd90442395c7388d391cf645b421e8dbf1b120fb41ff803d02fe0e446504e578c46031403184bd1b0634cc3a082c31cad3f666fb84bd1bdd37ae03380651fb237ac25e8cd09fb308843d94e3380c230221c8c27f036209241c8416f8176005c0b743918c6a02541c8864b1e86081a67cc3491ffd300610d91268fef00941c090188f7f) (ReplayFast.packedGroup 6 0x7ea25ed0750971005601f807d01d605fc068801501250e2e07583ad018e0314032806107161a1c5cd8b8f1726020c20482a9172e09fc24c845b1f3a2e7a1c5c06117a22e741c58bff002e0e0482d87f6871701846128409010601945f680eb04fe126422d8c2d08ea44fa181c027018e0faa00ac64b0c923c94181811f016a0e2c00a438f871e110224cc17f01b21b521c7c4bf0c390c0e33283030ca10e360758fd686070e3c08f42a9875a031c05d843d088233d425f858f01760d2c30e8315055107ee06380bb097902c624c80b083f301f40418c7c816309a41d9816f00761b2c09f83ad00ca11d41c680d5016207e46f985ff03f601bc2219163229107ee03280eb018e031431d81db0cba12846f841f981aa0eb402b81f903f60c0c2ff851d1efa1daa28ec05703f200ec075863b0c7a076c78487490a3a0e2c20183fb0fee388c6d18083212d0c0e06a83b3007603ac1d68057226a36f403781b10c7618f433081db07f61d24735838b010618aa0fdc05703f20ecc05d91631e3a389c132830283f305fc06a80eb1e76088413f863b0c7e076c78b874907260e3c81040b1876602c40fc9163193d07e61d9806503f2458c6f941f982c201f406a803b00ae005c012873700de07e433286491fa202420fcc17f01aa00ec07587530e9207ec0fc838b071e3c52058c0d5076600ec075806500ae1e6c3c88df3016236f23cdc0d5018e03140328c7f18ee3df431d81db0cba129c64e47918bfe03541d6803b01d605843c88f2f088645223c8c5ff01aa0eb401d80eb00ae02c439b8f3b0ed7110c6d1473782c21daa058c07d01610e361d683b3007603ac03280571ad236141c68c6d00fa033c8b18d61016306c40588f7d071641c21c6c38d22c635821c6c0651ad200ec02b821d0362198420183fb0fee36046b9808306b641c479d40b18362087403e80cf1efa18ec0ed8f17212e047c1c680b1040d1bc622c882c8d9705bc08191048d3b0cf425c870d0d95005601f807d01d605fc04980d10c96191c79280150e1e080408e4687818e02ec7e646618176009c00b8387014a147426f82410cc21a1c0f1469b87ee10f232ec18d0c9b116c08f451d8176005c7c580a287230924048432385360cf2135c18b1cb909a6134816f00ce1bc46bb87911ae20c8c67a826b0fed0c8e033806319f603ac0328d67007631a406783230a3a192c04882410722357432e8f7c8a3b0c8c033806319f603ac01d83628647019c63480cf00c633ec07580651ace00ec05d8c630d3635e40c5828b058e14747cd866b043a1a346ae832306660a8c12082550c9a35b234dc0bb00ce0d0c1838d6d1ee2193603280671ace06d414280cf075a009c00b82370d361a7431f864d00de3df439b82251aba0fb47e28d7e8f2305bc03380630de233ec07580651ace09a479d827f0c763d140ed851d1af21e443cd8c6918c60c1c8378d6c8f3705bc13486f100ce1e440ac80bb002e028c1ff8d7a8f23019c0318cfb01d601947c38d668de31264378879104d205bc033806500c6379c6958e190ed63cea3c8c6f1093209a40b7806700ca018c7178de71a5603ac89b8333068633a47ad476b81d63e0a378c49904d205bc06a80bb00ce0194031801702b205840ad8de71a56325c6a9817f014209043788f3904b236cc7008f7d03620a147c946f180c6019c69580651bce38643788f3b04423e6c31d8e491e8a0c1c8368e008de3019c13f828b050a384c1838dfa8d2311d4264445d8bb21174378903a827f05bc081813e89330eb406380bb0932110233fcf691e7512660b7810300c6018423a81408723005c7d7430381760d2c151426980ce01840b783ad0176018c6038bb501d619fc3b58c1d179e05fc08f8f250d021a4460d830301a203645cc8bfd09320e441a58268860712ac030806700c62ed40bf81a90606058424c8b988127058406880928ed701840318f5c8cff01840338063176a19fc60e84571972307a33fc4750d210c0e030806700c62ed40bf80eb00ca2fa43b581a90d0219fc79286710a3a304c1818fcf17891dae033806102c22e6405d801702b20c5405047658b8a114a376c03f0cbf034432f4691875a031c05d84410d21126625f861d0723031c05d840108790c161638740812b092404a42c58e9617ca0b7c2c502de0eb406380bb0eca0e442288499060a0ecc67884bd88ea10ea182c061075a114406380bb00c62e845d6845b175210ec239830489330b141d68027002e0e4422883870eca05bc06380bb00c213c423a843b175201940318cad199e332422d849887230b1422883ed02de1d9420786ed075a0b1403280570f220e440c6845b0f361dac1d98cf119a633dc1fb83ff097e33ac62c8cc30c3a020c06784bd22c232ec1818cde8ed7063420780c700ca018402b8ba9174a1dac5d683f707fe13f45d38b8b17461d640688f351e6e0a342d08bae8f3705bc3b282c50dda1e441c8845b08c214c42ff879b07761b7c3a585f310511e6e16286ed0bfe05bc3b287910722116c0c6840f075a0194221879b0f760ffc1fd8ccf19b2209c67347bb80ca015c6298c4518920fdc62880830efd1e6e1d6840f07da0e440c685ff08861eec1fb80cf00fa116c0c6840f075a159c2b284f109ee1efc03280570efe3314113879a8f7f019402b8ccb19ae331c3ac8fab1ef9)) (q (ReplayFast.packedGroup 6 0x12344714f1593de161c5aa4ad388ca11a45694eed83be3dea598c2fd15c52c160ef81d912092bf657e848f091a2c1257ecb3109262bf276fc5e709ba173a764c1df03b2242a760ca1d091e28ba735c3910611388e2e485c51c45398e51a848d1479396e11f830e991717446454e579c9612342498afe9ca717448134e4b960e123c5994aa79bb608846044a979c962a5c2478aa69c9712342498a949c67176458d4ad188d22b42714c5d70bb22c9a711c20f0a5d386e2e8902a9953068c6544e138e2a13a2701ce970bd9380602983869bfb040c8674c8b99fa18b42da8c8a9bf707444b54deb88ce289a6f2c1d512312c065808493092a23426e7c493092a22e26dac49711012c06580849711cd36562f3851c9b1336245838d91892e23aa6c4c493092a23526c1cb431b03124c58648a59b02287424b88a49b03124c24a88a09afb17546924d79856617942e74d778b8e14aa6bac2f915c518de31b85ee9ae30acc1884d6d8af241fc87d4d6b8b0e1c9a47fc1df03b223fa6b3cec321f5353635c8d4c9abb1c543634d53855e1cf481c4d4d8b6a0af267bc1df19ed352e6278d4788b6315a69fc5d521d50bbe15990550652179417d839105dd34d60ec890c9a670c7c7764d31a1a20b02696c1df19d733ac7414d2b83be34a615782bc8e571cac30a49c38af2270a4c4c57d0af62622692d03d0c29346618982b306520c2a687cd0f0b0e16144e24d0f93ce162458449c38afa15ec4e1433983460ce2683c5d911b90cee33d86cd03460c54767830902960c7c812833b011a0a4413b4d058af615e45804d038af615e45854cff839a09e267ec5d5204d33de30584cf0af233d676184e499d70abc8a94ce98bb629c2673c0c906612ba62a1854515d1338e18c904899bf17442e98a4299af068c25c4b1f88d2119c58f4cd3802a2032404c0151011201e00a880698bf176462f47098df61c22164c31f059110ce21980ca99a3187c30e4ccb9eda17c2662c5d91649330e2a785ec85e30bc4660c19101f2055a65dd1530be532be14e8cae99731d142f74cb3863e3b02330c55709aa178c29241f383e61982657d0cf20ae0cf2655c54b1f7132a619e8f570bdd329e00f81f0994b1efc0a34ca38a863a6264fc2a104f5326e1c98500993317b464bc5d91459324629785270ab63b2a645cee1057d320602d8f268fab00543ea4c7f853a410a63cc7450bd931be2bf8b5298db3d4c2f94c698bb627f2631c60b1495317e2329026897b068c25e4c5d8a664512612c49721e90aa606c82a8983b01748474c1381aa06a2600c4192139048e0c68122979f0a1c193494b8afe252a44bc5cb112d0256020809482a306240a84bcb81ca421a5dac03f20252ebe14382368ebb10243ae475980be1d62441c1c311050e360ca838c975b06540ab4093807e024a5d5c57920f92e9e17f90e88adf15dc2b74ba58a6642125d1c19b06612e7e06f909e8ea7016c3a94b9d808a441a5c9c1951d0d2e3e27f862887e31f941f8886c8f03077c12843f18aea1e0430585d5010601f439d86eb07e11e063c0858b10391e0642e8575171e1e042c788192046133c392871512961e625c7c575010201f40ef82510d463b8435385d5057a16ec30a47818aea1f2c81184cf0e4a1c544a5878095c70acc177494b83b243024a4c02f003607c2327c64f00020034806489786160c4418a8ede91070b4410a487583720852414cec90411209e2e5852a904302d41cd47f78b5e41dc2f947c581ae18a2179c5cd05e51efe7f881488f77037c053479b84863f223c8c4210b4918a676486288ed706d488547578aee16042bf8b088cb7151432d473795ce165457546cb8bce135429246878a7215444a541f383e61d5a33fc0e10555198661781f383e6330232fc65b15c615444a4465b8aa6153c4ba462783620a2c102451d8b9e0d8425fc4dd0069110e1988313061d100e28691168723070411f425d89e201540f7856704ba097c2fc861c871b107c252438b87160e3444581d9112d0e360e881d5114d0e2e43a888303be21da181c197066109a6342868a82df013c050413f89fe446a00ac6cb002a11d409f83ad018e02ec220806319f904fe23a8063002a04fc134816f075a0194181803b07660e2c1f6838d2252343c69b8c5d0bfe110c049867f1a2d0e361c583ad018e02ec22080d500c6031c062806500ae343c20183fb0fee34c468b8083081209fc79d863b0e1e060c2528d3487170eb406a83b30076018c06380bb00ca009c00b843b1a1e34dc1c385ff09be13c42218d051a2e08740d88f7d0c7a192434282a903c63e5c62e430380c20054031847517562ee2154c16107210806110827f1e3507ee31d806e816306c4600401584d205bc09f86cb01620c0c1d68061004e005c0fd838708ea005410082a9184a2f445ce840301d601841c587f717fd0e2e2048083018e0314030827f0932116c2508c2c85530eb40fd8475002a080407580c7018a01843438b9b171e020c20482a9172e09fc24c845b09422e7a100c06500c22fb43438b92802b005c1d68027070e0fb4075806500c200fc00a865f1795005600b83ad004e0e1c1f680c70176018402b801508822f420fdc0eb00ca018402b838b00fa00fc0fd8c2517da2f44204835b02fe0584068810b071a196c0ed862704021d4a0fdc3ad0702) (ReplayFast.packedGroup 6 0x1d5439f8579099e27444e685d9195624124e8c9bd099e15e43aa873f03be451c59044bf89b612fa4dec73f05de2d2a3aac73f147226f43aa873f0ba6182c2bc8a27145e111c2338a0f06ee3b04809814b1d3a421a4dec73f14721d5439f89b5931e289c2ec8de48eab1cfc1778a3a8e7f1cfc3aa8f5713a11cfe2bc875513a211a42328461207645ac246860d0ba63d4c3068317136a044c1bb873f08a626f40a5844515153d4e2bc85d303be18b438a8baa93a345b481d916b0eaa0bd44e84e979f16267a4e8c48d0c1a3a5c4e88f151ea53a5e2e985871d2d45b681d916b0eaa15e4246860d22de15e48b6516f9ea627528b6c5d31d2d28562328a15093e044c1bb836f06fa05e450c83e920820f747344e6b8af20754735503b949645ac18b8579091a174c81d8a2c858b0b14272516b8eaa0bd478a8a35167a2c6c26785d9195625a2274c58703be0abc15e86b70e2e13a28b4c5431ad945562e981df1dcb18b438a8ee1057a16f4274475585de45a4526848d0c1a458c8aa814b05de123430691630ba61d547728489165545562e98317061e27c411a86150d4e45543c0516985de2cfa8b3c5d90bb629a28b2c5d1132e354c4d151638b0e15e44f64e9783be409a162c7170589177e2ef85f29bcb15e448c8de51cd7152c7354d538bb6354a741c1df1d2d17062e08e82a28f150c2ec8e98849b1a9411a824c9d2f150c735c5ed0bbf3a5c86443ef8dfe0fba177c2ef0bbe0bd45a142ef8bbe0bbc5a44de583be3792571c2b31cd62b8a358c2af228d0bbe8b182ef099e182c2ef85d316661ac44f14d5d9aba0cda8b1c5df22c62cc418f8ab513c628f414d84cf066e1b14389894b12dd458e4f18b33099e182c2e986b194fa2c8451e81df055e111c2f086b11a5145764a9848f12c134d60ef8d348bbf177c5d385c522ad34d669a89968bbf0bd478a85de9cc71c9c67bc6c50645177e2ef82f51f8a404c0a58b25166e122424687010eb6175452245df8ba6404c0a58fc522ba33dc4ea85df13b933de67b848d1cc62cf40ef8113099e43ac2744cf78ba63f1431687551dc23b9467b8a35091228b267bc5d303be34a48b18489165229c467b85e505fa14c42a2860709062b528b1c5d3167a29dc67b85e505fa14c42a2860709062b6a8aecaaf154a177e24685dea2b317348abc11308f6114a8aac08d02e945260ec91489e2b15dc78a515383a225c26b3c60b1acd452669490d121914516306860b13b1450e2a282af2283077c89fd14321913ea67d485ae8e671ccc2d751398c1a182c59a50eb8e2a3f3a2efce9d091110ce26985df0b2a07fc281442b885610ca13ac06704e9343e0ef90ea98bb07641578c5c9387270c687513786ce0eaa89ac551053a1fda894c551124524de14d8299126d107e20f83e6a24f10541f3511b8c1a182c57d4eb789060bfc75b510b85fa181a883c3dd0add4406198830a8e5f0a6c2d547078e0e1cba4d3d0f5134e0a7448250f585360a6449c50e98c162d7250fc2af0d69264e1ee83ee9313262450f8992a18318343058b2ea0cb13548324fc58c163f12813cf6d0d720af42dd85b5204d42b6856857b0afa2702856cb030b12278284fc5bb057940a681485eea13b0a641265097852e0cda7ebc0c11fad396e042808b0172030c8564a13810e008483f470ba0de0c22384c0870056396a17ac381062e0bd4089847b0e7e05e40e480db20da052417e905e85eb0bd41bd8381149a28f450d8a0d142a12cc38587471932284c2a78708942b285423484631455285650a8a0b88ca282a512ca3308ca2892847c4d30b2a15c2846c5db1c35283651a849b14591c2650d8a0914161c245065087945e28747468a38a10b153c2a889129427153c50950838ba231b250fc589143d286e249848d143541fe185830d011241ba83ec08701120c3283ac31720de00d40aa8e5aa0e3276c24489d2a0df0ae415d8034a0db05e406d8140a0cf13640e5503d8516321a817c49309651ad62ea86b4a0270c5c39f4aab8c1a182c555470987ba1c227b6c74f205d297e249848d14bd3a7e06f844095ff17642ed8a6a95171d547728e8c85eb0bd44f7c57713dd0bd680985d5062e0e0472b82f5167a2bfc3058a8b011a408217ac5d51eda40f4306837b07020bd424d844708c63a7c567503d86f62bac2318b289edb1754306875b0e1a3db481e82f585ea416e1c08af4a07b18343aa8ee5062e40e281dc60d0eaa3b9481cc4892057052c39f42f587ba0bd2546c46508d22b52384c49b0e122a327b6cf6d09653e1e2bb8f86a04b155c30350238c423bca7aec5771eb940860898178a02717545a489e31666182c2be83811cae2c1c39d83dd0dd64402806c5c5089a18026bac3291ae940060e882bc9ff314ac2938fd9884a3b2a7ebc19b1dc529ce539848f14c13f4675f81ea96631794159831716613f3e14d83170d46094c04681789f9b07644844fc58c1a2cf27dcc4831d693ebe0e88d289f2f153c3fb4f8b8bb633f27c3c58313d92cc6184839116613e0e8a7873315413dee310902c9ee3125424988d293df160c4f74f6d89362ca27b4c35f07d13d762c0858313893d6e14186a89eaf11945944f538bb233f2645cc8b0b6216ec86f4f3b9d321d142de91509e7327845a081df0a86160c841914f1e5f16d48a14f278926123457d4f1d892a)))) (q (q (q (ReplayFast.packedGroup 6 0x172c17b4e8b8a42084a154c03f05513a0e2bc90fa812b034c04a4e6b8c3e412a5e5c3c717952ed60688bb4968f16345a34cdf8baa337a709c5e51d1509761e7825c9bcb0a3c7ba4d8b80ba4582318c05b0c6135ae0c0900e9a5b016c8af476389fe1d8c09f4a6982fe29a2691c68f0c8201bc00282069a1f174c6b54cab891e18b2496d1351259328e5ce8270993f11d42624c998aee16045884c5f812e327a61ac5c50b8e0402509c317010e02240608ff714252f6e06d80a49437286c76046718ce218f228fc51f0b9d2f3e18d81789757179c2954a3b947600d25a3c4d903ce13d2214c49f08512cee01a815520fd2cc6489846912312c8e03c814095d30e4c5954add8b1215f454d4ac1810e02241874aad8c3205e253ac08b14e90c2e0cd830a953b02e41514a8b805e407253ac35f006929a6075811e847315b411c4a499816382c1108ddc8cef05b40a4414d81da053433b8bce8e83362c61a8e2b1a761d046fc4a4188b6425251dc10f062e28e60aa8172942b179c4da85ce93db1624129464f8c9e2f6c8998d8e936b0ad44da49db809e3cc2403c199028d193e403864e936b0adc01a4917883210ea3c9c0150f251dfe02e877e920b124c25c483f9bba36bc10e8c0a900f089c10d8be68f2f212c41f849b10591c266078e0f04423782358ce81006a043c2294679813e1012327cdc922662fea07bc05f0c9d03d607a80f70b9d157e241860085770aec6e4822517f510b63cb87308803160482142bb844608b45f340998132118433c809906ee1004421809908c20aec20083771e2a157c5608ae91492044c4f681df085a3f3a2afc2ef06ee0c5c15987090c3e2cc419788070d61100604c83771e2a157c20089048abf026423082bb122e27c41778377062e0acc384861f16620cbc2af86b185ea1322200c4010a86133c3584917936a0ddc78a82bb13b629340ef8aed0a8a044c48b49db8132118452049b581320bbc23083171586334430f8a3a8d63077c65185b5227d0aee04c82bb06ee1ac4482cef913751ac604c82bb1e2a0ddc358884395d6119c59446b18c160ddc20081df0d62150c089891714a1100650b846714590aee78a82bb08011f06222884288032d741bb87c114990aee177861f062e334404c846108020ae415d838306e60ff476384c1136a12a2200c2ef062e334430f840081330bbc18b80990c46187448285908d630abc2ed84cf0ba6077c8a086b10a922b542238ada920b0bbc04c84750cf11f0657689f122862a1a33cc2ef062e188c51d861c81331f0404c86791e2a17cc3a2871321f613ac8a78fcc8f83150c04c46799e2a02645258543099e19e464c455f802a1f0204cc90516ba026448290e91e2a174c5268ec902262eac38b87150e76276c24789c71f9e2a72216c715229d026621682b3062e1c244828a3905de044c1bb845302e605e4437844907060ffc0a9809920ea130c2548efb084e388c2af807903e62bb2216ca39120a10b418b8113202605e482f906d039110b61778301142a26d4254842d1c7528561778301098610b4218901320be28541b98eca942b348c7218e3108b62caa482d15905de0c5c66885910c3e28e44828a1494830bbc18b8cd10b22187c482cb31065e24142624a3b87fa132250ac2ef0c3e0c5c6688a390b2210062008a1502a6241251cc47505dd289605e833088030bbc18b91011fae10024edcaad1f9e276a50ac3fd098127ee2ec8636880305d430e8401098d27362ca8c9a936b0c5c0a98fd6922f43ac86448458bc62112482c4a9085a1322422c61f08fa3bc241cc61f08fa438a39fc54d21cd13a62188fb285eb10d421680ca85df13a417a8b4309d20bbc17a873f16a6211441c848d166921162328b2290730bd4274873f16460bd417784e90e7e2d4c2ec8a4122723c5467e473f89d20bd439f848d166d1cfe27482f50e7e15f44f5473f8e7e182c27482f510722c92421c10308a520e62e88c5e8e7f0bd427482ef16ad170682e833689d30bbc39f85cd055a0ae415d82b309d220e451c8b4713c229ec0ef82bd0d721d3c2ed8845108633ac2f784610a92114c2e08adc90731cfc2e68839122e2414267860b09d21cfc15985d3136a266c4eb8d53088e27324dac1df19d629f248bc90509d226d2482c2ef169613a639f85cd09d220e6230903489d313a439f82b31072241448b848d14ea34b44ec49178e7e13a441c890505660ab417a8f150ba63db435c82bd03be451474b4905907213a4177916313da43a459d848d22a920e62748a4a8b83045c1b7803489d320e439f82b30b8213a44ee8a3b099e182c4ea844722c913a626785790c1627ec246916709d23a0c2328a688b831cfc41c84cf0c160acc15685d305de0c5c6348a0d120a26344c58983142a111c2e049058e7e0acc41c84cf0c160ab42e982ef062e245c63489051459245e6348a251cd6245a51dc46513a927ee2e98eec9343174c6874839899e182c39f82b3055a174c1778317107226844e989db0bc2111c37c86fd205641c241cc31705de174c39f82ad0566182c26789fb0af20aec15c883893f727ec51585e11466241622386f90dfa40e241cc1df1c2618b4246883b10722bf41c1837300691d562478b028e7f1d5439f890505de2d1c17a8f38945f182c2478a8a93a33cbc27249bd8b9211247fc4905937a) (ReplayFast.packedGroup 6 0xac043853110c2085442f8311061a2fcc3f085cb0c360c5c3e684f50ef215f441d81cd0922349242fcb6109fa2d7a25ec495097919861ef87b10cc2219c42ac0c30b4a00ac10a88552291198606185a10cc1215627e85348ffb3c0429647b18f6214c40448087061a2fcc30d8619017200640158079090607ac81f47b197ba1ff43d885310666008406080c301723f5c044808706222fcc18085cd0b8e3f445a7479d8172008406080c31fae168429443df87be1e745ca48278b8e209a412c089010e0c4444b8d768f3b030c060802101723f5c4128531171a1e72412c5e30f390f7e1ef8531172a1e962f280b9003201e4241910a87bf0f7c3cec7a510cd1b7617f86028a6b030c2d1802b042a022c5f580890a6a2fc427c885e8a6b2f8c2b68bf087bf0304044808717f20f7c2e385e708850f7e5cc83df17f213dc36e80c1011602240438531226614942e584430586215429a8c2708b61e742a388248a6b021c5d0856d187214d45e44ba18112021c5e28bc090ab1eb42a38854971b030c89d43df97320f7a372c15d03510f7e1ef8bf90186030401485310256179c172913a87bf13dc36e808b010a021c5d88b8d177a2edc242840f03120d6c60f83df0dca1b9c79a8669073a444c22a8ba108a22eea60fcbbd01162edc0438bb1090a2ee441d80c3017200b400c83ed070e211421f4bf9972a14c45fc85e30186439489d4535830a03bc22d85350eb12fe60448bf5810e35c25eec089010e2f725f9c089010e0c541864bdd86260c325ebc7591f4e05425e2c0ef02462fe25cad0bb10b11e0e5ca8bd704922fca36ed1470dba1e0c5ccc0c3018212a23c1c087178a022c60f46dd810a02e400c8089005614c436e914d03e22f743c18a9d855609c23c1c085173202245fa8247153a1e0c1148bfc8dbb13dc015821117d200648a1808917ea087c36e8f210cb11b760448bf5010a1b745cc5147a28e1e96299853d0f49307e60f883aa293308c27d8be8a28f1ea400c802b04262fa410f914383e22f72899c0c30b4130660448bf501163064611856d10d2198442f50fb8c1615ec24b8726a1d715e48a44e039c063a0a807c6131e4f152c8074b2f8226414a3aacf270eaa2cba873c27901ba028a78ecf1d11d2124459750e38c1615dc72950df8562041415f50c9892a1c9a862c713214f45442de84e6836f06c40db82bc841306c410e8208a12b176c8538d289bf7246451b81d5131d2c165828dfb13bd421e2de82bca0eb1b4437950718afe27427d5cfab174d40762c3901ca0bb09fc103504b87fe406a6b3c5791acd40ee06f80db07b540e62f382f6a053134c2ca8539205140ae2ca85a886d70dac1f5501d83be2742809c23d1d9d3f7600e8fdca01f07644e84d978b1a13d26cac73309d50c2e0ca830a936b26d46ca49cd8a76273225bcd97096e2f826cbcd97044208746d44d979b2e089c6e84ff781aa35ca7edc0330056009400e83170e153b6e0dc90188d573d5c11386aa97b7176424d8eda89a301145ed4487888e121a069c5db2189004e12480d30026001c34586490d0a024404a81e3092e15fc26890b6971f10445c74db1882e0ea25a7cb4f1b62383c10d8de0969f2d3c114821f1b912d3e6cd82231b1d25ee7ed8b4f12ea14cc4bd491d92ea24740ef890a948707440ea8a429d8f3b1c2d74fdb8aa2150c29c89709307260c4fc81d11339260e0ec81d513053f460238fd0969f151c29e8b4e9faf43940654f57807a3d5a7e7c22d00ed1ab601e8070835706ac34186ac9f9b00e40484fb388323ed421e4f8f81de047a7bacebf2031307e60f848518313db607981568d571aac14f4f57844e01ba7a9c45908d53d3e1de83a29e770d6c20483969e7300e40384f31817a032421e4f2f8c4611d40a484c50282114c17c8efb8332442277cc6230d213bc600d8031070d3bb675484c89cdb187c2644e6189aa3d3a6fbc1c10421107620e8365075537a636c83971aaf003400981f49aa73e542d14d39882612ca4e8cd390b66274269ccf3b0bdd34462ea8d529a1b0be41a64c6d8ba2125c63647c584fe1f12681c5770b02255a588cd0316a616145884cfb8b1e0a92659c0591f1d32be77a8214994314547fe4c33807603b40ad80d5029e19c4038488391060eac89b803305ba0852333c0e300c2066c3334ba788120d6c1ca484b877a3faa416c0ed02fa053a406c185023d1fae0c68fda8f2f0f5c07184bb122d1dee38385008ec707642754027804e005423c880c8a6b1b5c288811e804f441401387e3040620b43b181031096019403181130ef61e5c43785d921be14d415682af0e9e1fcc36682f905ee32cc3ff479790962e9c17e87ff0fe61ecc0d18cae8ec7212c033806308ca21bc3f5845708aa12bc67d420380c601840a34057882206c43b140279a1a1e5c06380c5094e171405d806700ca018c0308057004e008c00b8cd3075a11e41bb8df71a7230cc730903507ca028c0ab8e6d1942355c041835b081200e4067818500e218ec36881db0e1e0e5c1018f18900700544014d0d9a1a212c232882c9a1b019c0328063002a21bc3f585e50bc61fcc4068477105a37a443187b303fe34346884de980ce019422d845710c61ecc0ff8de89d8f41dc2f74ec19bae3a7622d8dde9d2f2f9c27f8c069a1b11546864bab80ce019403185e71756)) (q (ReplayFast.packedGroup 6 0x2e2c06a80ef187e065462b8bf1189a0314060836b0456310c62581b91e0203dc85082dd05a2313c28d85cf01fe21821b5cc5708260dac1618f0118861d7c291cdf70102311a1b5cc4d01aa05ec796868d1bc903de06a817b017a0ecc22d840f01ee0a041438c49188e095415340ef97e205ec5c5807f06d6313c27c8411076618bc077822b0372310a1b5c07f17e203245c58653006606e462183ab0456148c3af8ef5081a0dac628465397e22e2c077840d18a631441b280c9077a3b2a077c0ef00fe05ec3294bf1971602ac144828f188e31340e08197032630f461f832f188600f41158ed317d70b0c108432f865e3c025f1c0670e13008406543d7833631043848c568787007403c83d70786313a1ebc01d00f20eb40e08c4718b60a24107802f09ee10445f1839b07ae2f3461e43d7988204640bf8d2d01b2312462983d71ffe0d0c0a14be3805e2f3461e8be308b6066c62b4be3987a116c62b802b004a2d86065841918a520c60dc8c43005600945f1852116c220c46274be3806600ac0128425189e116c22c8c5718aa3fcc0cd8b8d085e039a5eec27d17ab2e346244bcd832e04aa5e4c021178a31345e48825904a311a5e2c281051e2f125e4c27d05122f166248c5b01ca106c7d148298766089427e8828978737dc6234bc181c23ef46254bbd8b4e312234dc3ad0d352eee004800b1e212ede32b868d058640425d8c17f03022e8661e82e518992d865d08b6117152e862908c4f0a1e316427b80cd017e00f4115901718a20d7c6298b9987ee0f925cac1b3050a08741034b919e1601ca5c6c0e518a5212622d8848970f0eb40668c5301c60f1c5c58fcf18b12d860718c5296bf0f2c28a906107492d3e03080e1019528be623893984aa0a92499c18105021c3a285c081050e3cda1e4c3c90a16225e09b8c4a879304d41e4466784fe0a146248fa5188d10be20d8f9c8793314c2178c4d05c20ba41e48667189d0f261b383c88a17052416b8c4d18a610be620812700c6315428580b901ca038c6248b8b02920cd416d82f905fa3114110893f126a11942338939085e24ca285c12700c6142c0a482df05a6225c6278367077a3f9244bc40708123e446284869843a219e62582db188921861b09068806f01947ab806f188600dc0dc83610069217e625885985b630f242ac1c1062a070c767802f02f2055a424c12b187920ee41d801d078601e241dc0bf078600cc76548319fe6351a333c40f0cce315a415c2db1895209e7808c42904b37dc409c2d518952046183880b9e3230fa0f2c08103c91a260bd81831f3e315a0fdc20b0d123c5c00081fa8ff73cac3f8c5a718b11f86111821b044231646218b8b1e56314a3e8c13d1895199e2048c5118a6022c33347cd9d7a31423dbcf9b18791ec66258133026e2e2c1d88c548f5331040be905f187d142e0998c4a83573f2419a81810355141628585048f4b0f042014097863a025c0bc479da12e415c8004535862a14d239ac17f08b204820f5c08103d5109621283aa8e13104c3af469d892a1a7236ec011072914d6767819306110aee15d8708896f12dc39a85350dba12dc39a853517b11de648888ff12751cd625b82290456087c5f246dd84462f522cfc0e1096b012403c430d8af628ba010d0ef004109de13b8813091a204213bc48f092620c2010c735004220ec424827700421cd418686dd109220ec246860d018603040428087094a167c64e8d55170e12d40ae90c30ef11b7606180b9087d0c36010838106ee21642a2880a84ef126c4154021861a030c01680210755091e04280890c2e186413c41eb850e18c2010c0c3005a0c34765902301823bcc04286170a6211dc2f186070c320c34061802101720064044802b05fa0aac7eb827703d61edc3e886dd0786091a39ac30d018600b44398ecb108a0eaa319c58f1d45180e2e385cb0a49167e2bb88688887160c7524339892a0ce2186c30d017221cc22187350b3e0aac86a459f8f6e180c22180b9054608ac11680590116021403d8019011200ac04381eb0b3e366c6d08d411b3e31c46cc821305b60b54204835b0766033c27b8d011b3a0e5c0c282870c651cd630185e50a62186439a4783a19a32d23bbcc671a7a057c65e46038c061eda36ec0b9055614d22cfc0b9003200ac2cf46038042030406180b91fae110c00c802b06622fcc2cfc2a303d614d2221c0c10a624534044808717ba110c2e386dc8a6b0894116822b1b190f7e2c68ecc861b14d4301830d07be14c487885e51dba14c43d2914d0186167c3bb858b0f391dde0158213018602e421f87770f521fec14e8bfe8eef1e0c3bb8bf08f3b0de472d478389f613e46f3477789fa308a301c5350c060c32330c089010e0acc7674603817214c4155914d21e114d618683df0a6244cc365430d8a621e7418690a9061a14d404480870a6219845f98ecf068621542e3860310c11986859830c8a6b02e400c8079055614c475b90f0861b14c41868535018202e400c807906623adc43945358cc20c341ef80c30182021404383310b4621541898c190a6a1ea485582230eee2e5c5e1815d17991986186802b0a6208440608089010e209c2214247810a02243c182471722090c5cb4247848a091c5ec430d87be14c43d886610f9a0224043830d104a186c3fe47cd87be21a430587f10112) (ReplayFast.packedGroup 6 0x3e461f8187063e0f0c622805d01f603bc0178403188e06d420e8baf0476312c120856d026631445c5851903ca08745458c428a3300c40118029000e101c20883e518a6313c2158fe4883b01fc0778f1f0ca210442068c4f1dae3142201d11f047d0f0e4158fc281ff314c07280e318922e2c1d98fce81df0f0c0178211078603fc62d828f01dd03fe07f83d78836314a07fc02900460f0c018801b005e41bc07f82130a32147a07fc031078603a400380fd01fe30f41f58c3f18a2169427b8521189e2f5c1e2c4a918ad0c4688f839106210f0e622802318a60a3462d80070836199a1dfc18318810e661e38fe4871f15844bd8c58865f0ad47118ede85c710442068c53189e314404587508487086c1118c431e56316211cc0d500e1065e1f18c5082f7311c0d7811f851208e2003cc53000e2fe2007c40f023e313a003c00f18b20f3c00383a3189d047e209840b18b60e3c6284007823e31340c98c3f00fe310406a819b18ae065c61e9073000e31140bd840f08b619743bf8a410a2231241428641188e3df40948c42823f003c62c8007188a05ec06480bd0516090c61e8191033230fc62b8c4100fe035408f8c49065e0e6433e82e28733001c622805d02f6424c3878c510826103c62d8c4f078e0e3e1b28402865f0ccc7ff411f848630f462080d50332315c0078c59000e31140bd80c9017a088419a811f05c706b425584af08820f5462a411f848630f462080d5032230fc03f819918ae001c622828b00ba05ec33e86830e1e348c20784f7023e313a121c007188a0b1c145817b019202f41218f67024230fc620819501aa0c1462b8c871892115c22d8c4b1886145c67c8c55189e099c1e2838e8487001c62282c7051605ec335868d1e0e090c1108c49064a3ffa121c007188a0b1c0bd8e5d0c4e3c1406b8c43188e3124094c2550a2d003e00780c181aa3102007c00f000e3114112817b0252313c27e83b31bd20a2c62680c11e1a01da094c24318a2020c00780c902520efc62a4129800e3114112812918ae0ed403b863b0c7e076c60e8c4d032e064c61e8c3f08ae41cc4064243877a3af2007c007188a089406480bd015a04a462b840b18a21a6c056812918ae103c627800f038b18ec03b4129800e31140bd8199033630f472e8c4c801f3c5c0ed80b5000e311409484f7040e082c00781c5187a0b1c626819b1882315c3a4840b08ae314475e83c518a90716064819918ae102c628836507d504a60568007188a05ec0948c4d023e315c0cc8e5d187904a60cd8c57023f102c20e8c50818b036462040c182f6065c0c9819b187a41cc3268c56801b035c7ab4007800e00345c5882b038900360608007188203540cb8c4d001a02f4037863b0c863d1435780c5042237dc0d781b9188e310c3cd8baf1f1a3122062c82b000d030600380c5018200f462181b9042608442f382e302522182077c8131899001e00387d10485001e6208c3d02822e2c00680d5065e316c00381b9188600f4037863b03b6047c0778bf2823f05ec0c9883120e6047a197cb8b10160e6401e8c43065e1aaa1ccc00d078603540bd839900de0024851439980b200340bd80d507863b4c78d8c3f051e064c6264243838a00340a182d105ba090c41d8367000e2d7c62d8c5917822ef2121c14318aa30f4620800d189e11641218c57095e3aa4261895a8487071416882d5032a090c0e091228487065418841c5801a37dc10881c31076313c0e28c3d189604f462a84591882249c1e18242838b065c0c88310802319b4361839a801b1ab45c5800d2142085c621822710d2312461e81c51ffe314a006c39918b22e2c02c817b017a143c28a851318b6313c208800d187a065c0c88c4d187e3104147807f01aa194478f8011042237dc0d78c47175e090414c82a71891004606280c1041e21a4171812910c2310a006c39918b2143c62d8515189e10445c583d7001a315c0cd801087af2e2c05e82110372310c1138c49055607165c58c4b044e31241a18011838a3102006cc4f08b6316c27b817b0586048433686c307ae0e74036800d002218c41478289104a31321cccb8b0456310c6258f0105b60b541cc40078426143c7458c4f000e30621cccc3d01de3102003cc590422049c61e800708b6315c0cd8c410fa203ba003c211024e30f462c82c3042613dc0bd81210cda144436186410fa22e2c1d98075000e0e6260cc2130a1e31647458c4f04220b0c27b817b18aa0ebc0938c3d08b2048433685110d8619041cc800700ea314c5fccea917152fce7b98c5897e30eac627480b882210346278c5318a2142e1e28ebc87af116c1cd43c38b260b0c05e82111bee085c0dc8c4718860204144850b07ae0f0c5c5450b858637dc6238289010208440dc8c43042e142c356cea918a5142e5c580ef0ebe31642088515189d07160778c5917160354626817b00b2202c1618f01042237dc10b8c43038a070c62385150a26143c2e78c4f18b61044285863f0d5a220e1d8844d18a9202e0778c591716035462680c918963dcc62d880b189e1454441480b82f60a3c208880b08b6315c0ca8c3f20e601fc318480b9a5a3204040800d188e0e7427b90a48d5703bc62c8653837241aa1b5c1db101503be07782439e8e316a07bcb8b189a0cd414080d51e02310c355824104860e4462340ef977a))) (q (q (ReplayFast.packedGroup 6 0x314462b835b01fa1b0c32283691e02310c01e807486d31ab45c580830766065c060862e82a300840a842eb9dea084a146c85f1091053e065828d00421ab45c58007080e090c171814f189d0b8e1d9862884871ab41b441ad804206b2105c6ad171608941158c4503d7428462141ad800e03a46294197831a063c5d040ad800e2e347d14037989600dc624828701022ec406a82c300ca001c16d8c3d18a602b464081eb20e6021c7dd87511a9502b60728007080e0b8c7d180ad18b500de143823501022ec406a806500b2008c1488037045a089c62c8c43176e06e4203805514ea32846288409189d00de6248813189a2fd45d882c3018a008c15990110d7a1a3431f8f2d006e0bac61e40b1987a062c3db400f8162038c5c581971892316420d8c4b1e1e3114110827f018a090c27b800f18aa0f542ff856709e2310c0d882071e2e18ec7ab400f98b2143462784f70162038c5c581971892106c7878c45044209fc62080c50b262d945b383c300ee348c3e2863b0c861a0c059800f1e2e1abc0d68c5704160ccc19a82c317463132121c41b0b4502c620d8c59000e0f940cb8c4904fe31641218c4b1882031420d83d718aa0f542ff84410aca12ec27b850d18ae313c00781830162116c09b8c3c87af31640cb8c4904863aac5c5841b07860f3c1eb41ad853e160c0d684b121710f5e20d80070f2a1e4c06542438836001c1eb8c450442090c5c543e5988a0f5e287910287870ec4627850d1ff90c961ae87a4832f316420d80e503130f3c21e8c4b01ca3ffc1a5858f054d04fe16182e51ffe0c946264101827e0404623413f83b637dc16182e5102230f2080c40d0ada1b8408084f70b3504062b68f45042606bc11d40fd8766418a07bc1832125003e2078c4f078e003a077c05b18ae103c627840b18a20d94203900302320502074c0e51e9502b6011802b003200b4045802118a231642048c4f0a1a0f1c88c405b880e001c25381191961008e0038029004600c40c48c4f00b630fc0568407081e102462b8c5118a60f9417a838c815b03dc62b80fd0312313c0568c3d000e314c20c8c4102fe03a422c8f9d18a903a60568c3d01de03a436a8083032d03f60118029000e03345b040f781ee311401780fd027e040427b8212827f062462780e9015a30f407e818d08b603bc4178f3e81fb03dc07e8c4481ef02b461e80f7058e04fc62640f78312313c07b8c5b09fe02b461e818d08b603bc074810117763cfa09fc13f1892001c16183c3189503de0568c3d031a0624627845b01de03a420e86d5006203da09fc0ad187a06340c48c4f08b603bc07480c518821b54040813f188d0f1627f87e1016104fe02d8c3f0312313c0568c3d01d20c1c62682c70fd603fe360901081ef020c628842107d502c636c8d570739016e058805b0b42316a058c05b07ae316a02dc189189e03dc62284ff015a30f407480230052001c02d80cd0196314c20c841518ae2f5c628405b8312313c20880f7188a02b461e818500fe016c07786571e0e03fc62487e1016204fc5c58123800a3c6a07fc0ad187a03dc62280ff18960b1c6268123000e0f0a091c189189e104407b8c4509fe02b461e818500fe03bc07482c30c6204060c48c4f015a30f407480230052001c06680cb18a6106420a8c570246314207bc02f042600bc07b8813042103de07b8c5902020314624900906d1040607b8c590a1e316c07e80ff8312313c20880ad187a01fc0c280e901de18c207bc14b0312313c0568c3d004600a40038531020210741e284070196314c07f80e501c6310431d8c4903b63c6416180f6878b02b40c4814b0a62040420e8c3d030a01fc627805b01de03a400380b70a2203f43f58f9918ad040661a86030a4a172408043c386860cc20c4c18903cb105c629418980623b2c1de8c5282a3001c0a7c75118a503f60178bea8163031427f80b118861fec62940ad815a03f4628803107d503f60a78c5b081a00a40118007015a032c06683c3188a03e461f80ef01d203f41e2414f815a168207ec05d00fe062405b866902a102b607e80ad189a0f0c62280f9083a314c0a781e506d303045c541e5987e314c20a8c510832315c242841718b6310406c8c4903ca402429441e5988a314c20b8c4f09fe258a0a7c7e11892401c62540fd815a313407e8c4b05ae1ea207ec0fd082a314a07ec0f9187e01fc07784070786311402e80b70cd203f462d8f371e6a03a4628815118ae108c62784ff06b61ec41cb40fd81d2053a056c0f9187e03a4056849d0cd203f40a7c4270842315c0a88c5081fb02b420e80f9187e0c7c1e18c4501fa03ec014802f0a3213dc1b48505189e316428f814f030e03bc01881e508120fac628451f800e088c1128c49169e2e2a28cc5a30159127601880fb01fa02b432080f9187e061c03f80ef0786311402e841d016e00a40118007080e032c24e8c570d1e0c7c0178c531f0a038c6248b8b0442168c27b8659029d12762078c53189e03941b49117170e312220ec0230052001c06683d7019502b607c8c3f030e0c7c07d80e9004600a4017800718b6107406680cb18a6105c20c8415189e315c6288485015a1b9c3ae814f8806311a056cc530832315c20a8c51090a02b43348705029e12740d08c40883b316c1e18c450062107427f84fb189e31641cc8c52883b) (ReplayFast.packedGroup 6 0xdc0668009188600f4001828b189a09fc6248343050a311c003800b00ae0b0c769805a80af0c042ff8140801700dc001827f18920a2c626834318b228943568b8b006e03340048c431efa18ec78b80030516313405a80bf05860b64167820910520d8427b8bf08013000c1458c4d04fe31241a18285145d001e00186ad1716001c622827f05160a1410e8c49189a311c6218c4b068624e2003c003006e02e4003800b189a2f14629400580060a04626827d188e0a0c62d827f188a204c10c400380061ab403a803701ce008c0778c3c800700240028c450006002e40980370d5a2e2c7808c43044e2f52001c023187a015c0048005188a02cc0118c3d006e03343568b8b00b23c6c001803d0c62310c1618f00800b00240118c3d0166015c03a8c490016008c61e8037019a02fc3568b8b00b21c3c79b8f1b0efe18ec7a1800500ee081c1d6839309ee0ea462740b3810201fc623805b860e30fa005c0370d5a016c5c54009806e2f5400486ad1716002c1138221018e310c0dc8c44801700dc06686ad1716008c61e8c4d0316002c72e8c44801700243568b8b001600f4413400b804630f4626818b0d5a2e2c02c8037019a3c6c0048c4d004630f404080010016311c0598c430376031c062863b1e2e03f47808c4481fb0b1c10240c78d5a2e2c11082111889031601b80cd0d5a01bc5c540b38012008c61e8c4d0d5a2e2c11380b3188a0b1c3c740b38a4600260048c4c815b04747868f56801300dc5ea80ad00120b0c0118c3d0316310407f811c815b0b0c01b80cd0d5a2e2c02c8c5301ca31046b58c4880e706e4430405b84422f52011c023000e04ac433805b189e02b40398c52815b01d4624827f0d5a2e2c110805b189e008c003812b079200dc06687b10c5101d65c6803680b7225c011800702560f241618037019a02fc3568b8b18a60394620814918920b6c16b82df05a631146269137044209fc0c084f703f500de629805b189e019c0038417006e1c240074037815a016c62780b3006d015e0bf8c40806f01d46288c5b00b6313c20b800700ce3c8c623856d00ae31140da803704fe1ab45c582210cb21a2c78f823a816713dc6d840ad98b6016c6278037078e1fc203ac05b189e0d9420b800717c60e6462c405b8046001c03a80b300b60f24095407580ae311462980730d5a2e2c01b822104fe01d40628629076231543448c4080eb015c6228c5300e600dc13f86ad171608840628023000e016c09582c303f501ce27f84fd001e316a02dcc53006e015c622827f0d5a2e2c11080c5187a01cc27b807518b6003c171840f00b6315a03ac6ad171600dc02b8c45187a314c13f8221018a2e3c20883c5075a0ec422d8c5518ae12ec7584073806e015c622827f0d5a2e2c11080c500b201cc62d84ff0822219409181f480e7314c01b8057188a09fc3568b8b001e13f43b0879118a1015e0328037018a1ab45c58059000e314c7948c51010601cc627805708120d6c116822718b2003c6218c4b18b6428433a8f0105b60b4416e828309ee14246268c3d0b9e062c79b8f3511060e5a039cc5300ca001c20b80cb005a008462c8515078e401202bcc5300ca001c0398c5708323c8c0658c470042003c02b407398a600dc3568b8b00e60ecc0078c5b077e0a0c1ad8409010603143568b8b00b2008c0038f371e6a01d43ac828d073901d614180c50d5a2e2c02c901f0c7613dc8508f57188501ce204808318a6019401b80c50d5a2e2c039800f18b60a0c03a862f196613dc01e81ea80eb1ab45c5818f189a04040e24073806e1ab45c580070042032c20d8c5b09f20a0c1df8760806f00dc629405798b615b43d640379892001c0398c59006e105c0568c4500ae019c7918c47036a0f1c220800f18b62f2c03a82a519f60904063868b1e3e047c3e640c7854a1ab45c58b950ed6310c16182631896334418040ad8a2a440a02bc07318b200dc02b8bca806f01cc62c80370312314a02bc3fd015900de02b82a70d5a2e2c00380c70556096c1338c47188608746228c4b06863104626803710aa0842063c0ad0555015e627805718a502b61a58c4a80af01cc03a8407018e030c62c86ad1716001c0078fff1f0a105462d82a718ae314418c8057007a310c1e784f104ce41242b3405784823ffc0568c4500ae310c0948c470ada1cb202bd11d04d2015a056c35b015a0e7436986d71e3e144435f813f0586065c07e8121187904fe1088df702f503f60cb813f05ca0a3c62640ad8046001c07e405786b6090488e81b100ae1a2c0f183ad1e3e137c2b3811f19c6096c623407580ea311403980ad18a5053e0ff80c18b2a25fa056c4f718b2001c0078c5b09fe313c20b8751078e00b41d2407589ee01cc62c90a1214a085c6298fff054e0c6413c858d0ac60e3c1ea8eea80e71ab45c58023000e008403a84f70416030462280ad2142090c621803d03ca313c27c83b318b601cc21084270c76314462b86d1174e03f6625845b10b22122060c0750042001c27d84fd18b609d462740b1841200f45c84075989601d47b786ad17160194622822500c60304626828b016101d601086ad1716008c03a8225045631146218c4b1e0206e416e82d110c101d60d68c5b0042001c03a814f188901d60d68c5b00421ab45c580071f46101c0a88c4f0766314c20a84191792)) (q (ReplayFast.packedGroup 6 0x200c05d85d9004e005c03087511e5e0be408180150faa1f9c15785510f4102ee01385b7017615643f780170632188c3e984e90fd21604793861d0b1a1fb22acc6f10ab102ee05d8197002d02ee30d80bb054e16dc00b862306ae1fcc378c2f9002d172e2ed8ec68b6f11fc882810310de034c3a286b3219e1f8a2acc47f040514e676e84730ec9019e2ca82b680c714e403140658b1a3a8a00bc7b300ca1ffc14e8551002e218c031886a80cb1d642db82fd10dd018e2eb8766802f334c2db85e7002e156489840178eb216dc03182fd0ffe005c42b87a30aa20a7431b85d91045005e3ff87b3053a1ecc3ac85b700c60bf43ff80170fbe076419b86c5004b1c4c35990871295005e032806101760aac012801703e21ecc25b85310ffe1ecc031857f1e4e27ec3ec40638f661ffc14e80650b6e179c0338063063e40e42e5852f0b26334c5d585590a621d6417e86f10fbe1f6c3ec857f0ed11bc62db806700c60c7c012801719a62eac2ac81f101760aac013847f10b607646cf8d010de236923b4c5d9051916de2db8cd28ecf15dc2ca828c8ec3183465545b786f644ac1bd85b70eb20c0441c80268c7f0abc31f45b78eb202ec0328061055616dc29884b70f4614cc18087770f4d16de3f9878100c2018c3ac84790282040c18087770b6e02ec15580650ede1d843ed88150f4621441578783092e2dc435a45b78f021fcc3ac806300c211e40a0810306021ddc3c185b70ed21dd462e87668b6f1e442718f6b0b6e205c3d387dd092e07aa3c8c7ff0e321c4c35c8731219e16bc14e87868f0715fc2c088148f03018c03084790eff044c0a047778ab644f23b0c7ff053a1e8a3aec31d013e163c13d475999a6018c0308479028d1d46030806319a611fc0a3474988e2009a397c57720551cb66ba905e8e13172c2e385cd222214aa382cb7920851b9e6cd85ff1b491af611d87070b55014607a844f00a1136626c81b909e91aae5828dfa82b71e0c3bb816102b6318232fca0d1479194e32985430cbd194e32d865f0a8e2532090c0470d5601e405f8fdf008e1aac03c900b008e42840dc82110ca61af2008c45900220482372c07d010631921cdc41107351b8618a83088db3176467446d3810201f40418c848d972a9414e895e8d83116422b8e1c8d7b06e436581f08d5b242c14d893e8d57011c0dc837b03e1004620880108d53011c0f8469d8bae40a234dc4931b6919c620386710cf10d3e05f834e8d3330bc2d38bfe8d1f022475c468d81ae016414184111e351a2e05e80c908811a2669a891f03af07540eb46859cea169c712467980760354037467580aa3eda333c617099119662e385cb0a4d195e8b189e90afa2d4a326c5d31acd19161418d390d5118fe2ed87a08a7f175c29f85ee8c6336bc705821b1bb918be18081428c5715dc52546298af23c9a313c57f03d5180e3408f25030917c60678fe68bc3150c4e845a59ae6169c6c3459b946e229c0d18a028adb176c533454985160a1c6e240fb81f62f32294c5e1150d02d624d80b48a47043488645218be21d2c36f854f076d147e09289b48a3341f4771434782fa0d1a15bc5830e5d051615b81448a1305f4619442f833610ba260c17f0241121e247848689630c6c62f409989be026224ec221212110ce204915a884f188c64f42a381ca0a8a20ec0d71fed10360678f38880f056c416402d80ca3c8a00cc02d00310fbe06f904a84bb06ec12e43e5862e2cea1ebc579227d0f562ea9026830f178c648414d830e05321e4c57d22810f162c387808033006450943c3892640da1dfc2b51dbd0e6675e83a3080909be1de826e80a30144774434781a21b920c2c1851f1d09161228fcc86830d041a3861c85e71714179439588e6187c260438f83461a721b5c63305dd0da62f187fd225d0d9e24a862c86a73efc1ed434f817a129a1a1c2fd04fd0b962c085a885c7083c0e542df88e639b216ece1302550b662398e1305a744247f88452818f188c18d8ff5018d0b3e23a9034851b41e42f742858b1e40c213fc55b1f7107862c1909c820b1324754814080bb2d6c2ca8b5c8027086c0d8805d0492010403e868b00261924342862b1f8202540f082b1092e160408286b484eb023c24b8e9104a509a62c490c88487020434c423b8a7a10ca10ccd312099082e6988ba484130764698894a840f13bc2b142058bb608062e88f5483f7124c20041f583463ea20f5c1d903c7175439d86150e2e1ae40f141e58b0e077c38986b303c7421c27241c5862e05e20dac17f035106b61b38eca832f188c816418f881e12bc22a839520ea11aa0c5c0c92135062602c820082f718b42db84e282a316142bd8b54828b346482a832901f2429417b413f8906179430341298b6e3a62091c31d02e5047e0ec896882030144023814481ff185c30d834e81fb15fc5a140ef86260d42063c62306360d42062c58f087902d6247857b07ba0fbc243407380ca01ca059c577211d01d62ca853b0b51016e6fc82c71a75015e1e68452806f089c1dd402383b225ba007c54909d5002e0cd84a68013163c17740078b1e19e2002c31b06a5000e00282c3000e3114001803717ba2f0a002c023187a1ab45c58003006e033403a8c4901ce0a0c13e8281000a316c6238c4d189e003c1d98fcf060e0dac31d40079896008c61e86ad1716) (ReplayFast.packedGroup 6 0x1ec2274c5db022617ac0b881730bda1d1438986b310b505ce18e81790136414c87f82ce82e311fc317905f02e605c430c84e9098a13240cc8b9f003604aa3fcc11308ea0dec0b9905f070a41b459142cd8bb607bc1668a57118632e2166c2cd0702182c2ed8577152e394a166c1ef0bb624cc3d881ef115a15dc0f785db0bda1d143598a031a52433c02182af0ff22a8c3a186bb0e9618e438f86df111a0eec29085a90b5e0034113868d0c76046c78b911d059924ce63c88c38e261bec741837706f62a645588aa321c22aa242cc60b10b1224630589cb1122124446143c9940226941e48aa2915b176c6b642c98ece1734456823d03ee0b24370492792e63ebc4f347fd8afe25ca1b3c1d91a510b162f987470c1617441b390830ffa0b1449488e910f10b16267857903b20b1210ac033042923fe14c89a48f031e0400348e9892a420a42dc85b127626a47d78a0290b739340eac8ff0ef207544c2480983de174440487270ffa216c80e836691c3023c1fa48d193c224144e248c78922123c46a48c38aee18b244ec1ef16021d5c1024367913a0d9c4fb48b38afa4322456c767047a449244bc163064522361018aa2905b11d441647918baa43ea294c5d90a5109160678244825316c409446e588ca1e4234ec5770d390b8603f86e481f70b8407d417b8ba605ea307c0591e350cee24a833a8313035c0c443698aae0da2094c60f025101d62bb80749107036449940b1843a02c20d5c0d903551c2e83e870a84071774101487f83de29fc80e899e90df15fc2bb8a7e87930abc1e4486b8e263a0a3aac7551d06360a434c44f0b9d219e53384971169218e4788491166d218645f84911551217e3a586391541216e44684951335216636c820090af124424b8afa90ab3dc43588497160521462e8862d04021c542d985d90bb6138c536484988e220b241dcb1d092a236241cc49711e11f163e2896a9063185c30c8272905b044c31184c91d523cba132c26520b120560a388151799208e2ed8926902f208c24b881690570ddc5804829905221ec247887e9053125c2488950904f176c87147fd94f2125445941ef8ffa07ba412d0e316a920560a480f1028d19662e685c7222219623e8c76708f311e43e88452902734145a048119392124c4f147af8f5e125424b8a608d371a6c4a9849510f52026404899d0af2267a404c57d0b0e29fa3f7c57d16a91ebe456849311611ac67b888e88d0f182c54241ef83de1a1a296c31d147107be010854f0a5a20442988b4709aa365c1ba83850ece1fbc0e69085102a33ac2a881ee8a5b153c3d8852d0a9e1ec41c087af0d6114b629688248f5f20243d78ad68d631ac42ed854f102615642a881ef1ca520962a787b107021e942a786b11376153c50b854f0ab2174440986150d723ebc4a746b18a9e2052333c667136615ec4dc46678afa1624566452d89aa008429884750cce0b3c1ba852d070a171435881b91ff1131e7da84c68ccf11d408986669047238424788d0902f124457c46678c36199c4ed8178902b1fec89448138aee160c4dc48118bd6194a406c4d5225e202e1ae8ff89013124c246854f158d200e3118ea0868b0d1470547ff9dda05223fec37b0f4d00c601980308ff71e9c3fd837b0d0d0cb6305897e806300c419646878a9e1a1a3fdc7a706f61fea3f9c3750fe50d161168c0a867f0cfc1a247fb8f4e0dd43d3853109aa179c0108ff9041e1fce26a83850fc11fc61bd838108711fbe2918f50865b00841b8412785f20cb409382ec83df2514232894681cf126c5a240a98152039a00fc033003e07ba3f6c31b20411fae47889eb011e2c323f4c3911ae91f9e02781788fc7124c51e47e18ece1e1a3efc35d1fb11f763ee845306e6148a3eec3830ecd136e26e84da8fb712d40a044db8b92136c29184528fb3014c22941ad882e06b23eac19b01951e9e2a187a68fa70acc19482f11a3109d62c4827481df0ca407747d186de148a3e6c5810ec11f16249837712a91ede0e6875c8f4f15444bb47a58f4e1e9446247b385223b1a0bac31d013e05d23d8cae50693285c2bf8f27129d00163118004818f42f4063834885ef330417b47af891e2b223d6c495040105a60b4848a8f531d9c22947a78922125c56347a5891e230a3d1c7a3092e125456447a3918e124c461479b8afe15dc5704795a19e1e4e08190528f2312345ed46f19416283a2efc5e10bbe292a06ec31d0de1029e2ec820080a303740534015802a0142347c0150d1d148e00a85228a3f005428f40c7802a031a25fc015097d1e3600a886081d300540744787802a285226bc01509ad1c2e00a870a87cb00541f24783802a28ea3c0c01514e90cae00a832a8d63005435842f5802a0bd2215c01508551dde00a906e8eeb005483f451d802a14721b8c01506e11dbe00a8f228ed3005483d40cb802a032a01ac01500691d9e00a8e808e3b1c8c38e476583460c8a3acc2850131189e2a386268ea3163c6714749a01e189a378c58f013e09e22dbc0df087915663058aea89eb159427a40ad81ae02b200bccc30a9e41dc1724015802a005c17f87588407134c4e64015802a1ebc10187490f25080e00b8203220a0be43c981030f0e1e342ed82af06f61e8c2a187a0817738c46ee84ff1c8d01862c28760802b02ec00a8808804f15dc84140158176))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc030811b0c160dec52a80268237018408d824b94be29ca08dc0610236182c0f78850823715e42bd8a6280c311141c0811b03de01842ed85ef0e8e092c22285d109d2215c2cd406180c20e04222406180c23d740f78fc50409092e08d8061088a0bbc125838110a9092e08d8061088a292c2ed81ef0bde1d1437486b31a520bbc270874d0e1a15a42b5858904960e040f790ad1952234a2b5c9e11132068c1c0837b0cce11a446845698bb6046c0f785ef0e8a1acc5258061088a1d3438682ef0dd2138410285691f5e18344b2456993c222641c089c506f61b92270c9ad1566230424a838115362b74470444583de018408d8a4b212a15a42b5844511da44e459a84911e2a2142222c2af03de176c3d081030bde1d142e8901d11323d444ec9145088a124439e84e110a115ae0f785db0bde1d143598747124e07bc2e8901d013227144ec89c30ec115a608d80610ad2292c0f785db0bde1d3c366856b05de1a3447689e70eca2d02346c5db03de17bc3a6870d203a278444c849503460ddc56984b88ad7046c030856913860bbc2b5456982362adc08d8061135a07bc80e8a4a82e3022404290b480c301841c0811b02e201842b485db03de17bc3a186bb14960abc3d08103212a07341bb868d0d623d441c185cd062a2b0416446b18bb607bc2f7874d0e1a3c74358857f1682223466b46b18bb607bc2f7874d0e1a08142ac8b1f0d62335c5a046b183de176c0bdc5ef0e8a1c4c3a3817a8d1b07bc2ed85ef0e8a1acc4768367110915a65258ab70bb607bc2f787450d660d9c49e40618ad2176c0f785ef0e8a1acc08d8a4b219e040c84a81cd055e05c43a186bb0e8e17447a88061070a166c42b868d040a206c164468d8c1a20dc164459b91a61f3447140618bb607bc2f787450e261d1c2e8806110ae1d5c0f786b110a1018646988ed00c2238a2b4c56903de046c2ed85ef0d1a0dec3a6870d02e21bc44698b030b36125466b46f18ad207bc08d85db0bde1a341bd81710e9a1c3447b8b490dcb068c56989048d6305ec89c468d82e2046c2b487570ad7176c0f785ef0e8a1c4c3a3856b11a62c0c584849502f515ae2b584970d6115ae2ed81ef0bde1d1c3a287130ad6176c0f785ef040a1d1c2e887610e9a1c3458c90c108ca335a2b5c17b11d915a60b8811b11822a6c24b85810bb607bc555820082e3046c2ed81ef0bde1d1435981710f2a292a0b8c17109d215a40b8c17102362c4c08d85db03de17bc3a385d102a21d8459e45698bd60b2a166c089010a09e2127c497091e22f208dc11b07020b34127811b0bb607bc2b485ef0e8a1744274837b0ad643ec4518467113d15ae50c8467141115a62b4837b0de115a62348dea859b046c1c081ef059a046c127856b0d1a176c2f787450d66433c0819095039a0abc3a186bb0e8e182c2e8837b0aee08143d286e508ce15a444846e588c20e142f584530bb60c043ff824705911a36346837b0b351a362ed85ef0e8e1d1430585d10af643ec3b082050926237a2cdc59b08d2119c578459b958a1194564456b849e046c27482ef03de11842ed85ef212a073418e82af0e861aec81a90ab070a0b222b4c5db10be17ba15bcb9d201209ea127c11b03de0adc12784e90702176c2f787450ba222ac87d8a22879315945a342b78236176c16681ef0bde1d3c36687430d761d14359860b0bd617441579095219e07340818381049e11d42748f510f820dd41f48385056e33f41e490fb0922058c86d8323059226fa1e4d095039a0abc2ed85ef0e861aec3a586390e8e174446a87610eda2a841648892856f15a41808e38849f046c127882707023622127c11b05de05c62f5858d0c4a443a08dc1ef0236093c0b882b70bb607bc30583c9102e0ddc3d8846711b2124458b42b783de22b20b8c5db0bd6044c0b887b108ce35b4592424f8bb607bc2f787450e26182c6b6888d06ee15dc3aa8200823707bc305868d0b363c5410288630d1a166c78a811b08ea176c16681ef0bde1d2c31c87450d661a84305824f0f822912127c113062e05e44f5808d056e0a6c2b5824e8b371a3408d85eb0596176c190c86321c50b2e089817102e5046e2ed82cd03de17bc3a786cd0c160c8478a82050d1a1b9441d811b1322166c191411b90561ec42ed85ef0e9e1b343a186bb0e9618e436f87450d660abc84a90cf0236010c89a82cb11ce225c4ef46e586420bba346c1ef10c10c860f78861064228dc51486e514610c8616683210aee44d2190c2cd03de218430588b7113a0ddc3d885770bb617bc3a286b3219e425402182af0e861aec3a586390dbe33f441d811b0596239c2488b2c859723a43b88f97076e16a434683ba82370c8408d82ca916f176c2f787450d66182c3ca85771b0633f23e0d0cf0f823442446c88d15a22c72446c46715c921862ed8e02859b218416681ef06f6176c2f78745111a0e0445b8467140222ec3c88a92916f176c2f787470e8a17442bb88b7117e43ec2488a94917f22e43b088bc916f15dc305908c9167125c10247ff88ea1ffa446c9ff116e1e441c08a8890c30b340f7888d0bb635b45518a8f10c2119c871488d8bb607bc2f7874506ee35b450188bf0f222a6242dc60b11651fe62bb87268c5f182c1e4c57704010b3616683c909d30c5c3fc43c983de0b3408985eb02e205cc1e484e908ce) (q (ReplayFast.packedGroup 6 0x37dc43f843900d6005c0838189033f0eec3fb82270442364a083c1070aee2b32083c1ef0be61d143598d290e961b7c2c684390776089c10e8ddb0696373201bc1ef0be61d1437480430b1a018418c887f006e1ebc08340378b0201ac43f8037031315643d18f8a806f01ac0f785f30e8a16043a586df0d66005c2ed8d29006e3b1a035c01700c2010c18c887f114a01ac4fa89f713e63a1423487450dd216340f781078b02041a035c87f10ae010c2c6806106320e143b68df710fe10e40cf81ef0bb617bc3a6870d0e961b7c452801703421f5c5048ef70a4212e41dd8183081e01ac31587f70312089c6c941a1808621fc2ed88a500c216042c681ef0bde1d14374805186321ecc028419f83de176c2f7887f114a010c0308319143a1d14374858d03de1a5c083c7f70522014613d808d07e9005e021801700a2090443f8061066607bc13484690be6041c3a5874d124a1e3c43c878b0c721c342c08905205e0b942d7819f0342104c7ad42698d3615644a1858104d1041e0f785db0bde1d2c31c81070522340c2d7410783de176c2f7874d0e1a1d2c31c87450d66005c43f84390086014434d858d00c20c6413d808d173a340c200887b0f3216bc2d490cf020e3e2c25c80d91a720a0c5b1819f0c1d10060f785db0bde1d14374869b07e9014643f81ef110224a44a985db0bde1d143c8896c802f21fc34d80430482018419981ef166224643c28789122621dc48789150be6176c3a6870d120a067c0d085f30e9a1c342c087f70c8a005a021c87f0c221c1414881ef0ba2010c23485590f4601442008a5280a311a43d185590f260812021c87f0872010c308870500a20a440f785cb0f6e266c53088b103a2023c63b47b78bb617bc3a286b31f5e42b444945cb8d2e172c4fb461183de21fc7ae882300861edc21c8611104d208e0f787b7008621fc2c188228f6f21fc3db48238be63bbc4474705808621fc0f788231eba1c1441388911127224c23485590f4608144cc4893912a266c4e08497040a18344eb489190fe10e414c81d11b45209e21c85f30e8a1acc4478891170a209c8414891912a266c4e08497170a3e2a382c43903de174445287b70e0a0a644c38469131d208e43f8439008607bc23085f30e8a1acc4118f5d111e184644884610be61d14359888f0e9618e42d788930c22209e3d785db104d224e230908307aa2dfc113813d16c5224643f89e2911f07447d787af07a9208e23087b783de26244528c6321051a5e2c08a1c8087010c43f87b708721a6c0f782690c1a15645c2846912c109a68418205125211a4491404383de21fc230888f104604f40f785f30e9618e43a287b708721a6c03083330bd61744448856509ee09a464583d52106438c02185a916c616bc06b806f0d2e18ec5ba8f171bee44745b9489183de1edc21c869b1712420a134c91918c609a2447c7b7111d09a647d887704d22452447c4390d362dfc841488d9b5e302c1138e0a90ff0dec43f48858532247a43fc0611df23ecc213486f8aee160456684691605219e26184670f492186462846711ad217e3a387450ba21d8487d8ad908ce2c623aad11b0eaa1c9a3c9c5810b061e4c4d9485790ae11a45054859973a40241384857944e119c50743f3892e0fca42ac1d1212920ce8528f6085ef0bdc88f4105898a066408246ad90661ab23fec5770ff920ee41d85ce90a3022404280b9153920ee0e587668f771eec264483784b60012419c29d106509962a389e8809b01341324809901245722b7c3dd0add20ce14c89ae90471764411482b8b0615fc483456f8ade1c7411d41f5853a07d2413c8e91ca6124c4474809891a124c4a848078ece3d423ffcf5106f6172427a47c18b0616044e347b78b06160448042f585ea10123d8c57718dd1e565748aec8e8316cc3a0479388d227020c9c30903260c3a3b9c4530b8a26f23b8c80719491db687382728ecb187c30247558922125457b47418ba633d239ecf65166d1bc62ca8b508dcb348471682c71bb510f6072841908791ac604789ec8d1b1214614405b9cb2016c3a04685892e343a1a8c81506a1199e12a8ed88b37106426245898d0a39ca261caef092223320e4c1c920823ed4261456b892636422b4c569092e123c4494569911e12444df45138bb238cc248848f1199093e1278a95092222e2270c8ab092228d20b9c11302e50de63b9849110650b2e248848f119d0b162ec84651c35046e2c08a6480c3018408d8a84801f003c274811b00c2003c2f582cb10fe292a007c061023629bc08d8061058a299453d8a4f03de176423285ed0e8a1d2c389863906f2184c1bb8a5b070216bc5508a7f0522267c3db800e86f3018408d82c514ca0e04030811b14f611941628a6510de018408d8a4b10fe1e4c64542c580c2046c53d8a4f14de1604232892c82370b14030811b09d20e044338378888b2d1c0f3823d0a26072a1bcc1ef0db218ba162c2c500c22a02050c0a1086a1322162c6d922d1046e162838102350b1608d8061088a0b14030860b03de17cc3a2874705de2022162c379023601840f782c5088b0ddc52a42c58c262cbc162437980c2046c270844506f22952270c0610c1607bc270856914f215e457f82008ad3119442c857914d91386030860b03de21bc841411b80c2092c08d444583de009e30580268237) (ReplayFast.packedGroup 6 0x25a127c47102260df4127417386ee05ca15ac06104eb150c13a8313165e0ad431182750eb20c4a15ac2b50e8a1c4c164ce8305910ad62f985ef0bb60ad2189c017039a0c4c18d832b0afe15b474c432b8b0a1b6474c431b8b6616f479e4313802e07342bf8c6921010bde0198ca6859707b400b42b594fa1194538427580c2150c13a857902f635b42ed8e33092222d213ac2b50592163c47b8197169215fc24a82748593137c5258f15203a3c9c48442b589be150c16482b505960ad44fa85db054207342f7874505cb1c4c7268a4a8597152c48a42b5854207342c285e1209e161415081cd0596091a150c00f05420ad458642a1856a003c41c800f056a0a843fd8581164a176489c820085c707fc51f42c58b2e140a15ac2c50afe0ad451142cb892e22aa162c2a10ff60b1424b88f71a0e35b2162c5850ff605ea150c01700c105ee2e8817b0b6616c485b42758db205ea08dc4dd023509ce24682ca82d312440b4412982521d220ebc4651315054614c8274802f07bc0eb800f002e09cc0a889590c522c4a0a8c1511e4e25bc4bf84930c9909ce58691391686360c0a882a0802f005c0078273058a075c164c57f1e4e2564444897f092e1932162c017001e25dc139800f161a054489c8817198a431a15acf2712b10a861628b2484e721240b941d7801e2914063c91f1496325c2a58d6c80a3188c8878329106e415200bc00f002e014406389c30ff64074793890c818f003c00b805113861fec48f8a2303ae031c51e8493048f04a43a08200818f031c007801700a21fec48f81d70252288c4e185d11156125c7618497025213942d990c680a3005c00789c3148a25dc4f581d1048e09cc6c183d508c20142139c0c7048f003c00b87eb13d629144bb81d121e60be4639418d8fd2415200bc00f0f4e005a044c5430aa2241a00bc00f0112003c00b82471386075c139818d0e9618e41344273825220440f18996848f091c0444269853216ba00bc017001e022211fd0d1229d005e13481d7001e11d400b8273047e04a415081e50d0a22aa150c745031909ce23a801703ae04a44e1889b134622cc4e44269801e091e5228a8110aa27aa11fd01d144506362f7901d18d1031e23a8016811324344bb901d123d005e08980c7002e3cba035c90d12ee34ac48f401789a204e45e7400f801e005c056806b10a213541ba838503420222035c37b03de3d740c6824704d201ac11f8113062e0444139406b85de01aa139c461047e0c5c127423f90ce144c11f85ee84d3174431682011dc216d42ec895f13aa4004516418d83de003c00b80ad09aa3d742f9874b0c72179c15990651f8a420c1c28869089a063418b82ef049f07240bc40ad86f617ac1278017015a09a4177424f815a17ac127426980320e141ba83c900c9093e0898475070a07140e4858d0ffd044608887e68497166c26442478c16210a11fc5d10e8e217c3b08860815b0dec056418d831a15a2056c0ad048e07bc714824b047e182c4338200849738a42f7874b0e3e1d142e888430c1643ec10087a511ba080c47a424786f616042bb823f95e6119c56640ad86f602b20c6caa1049d02b60f785f30e961c7c0568b1315ea2c3c1018ace815b003c0f785f30e8a1d2c31c82c30ba2160405690fb205623d2056c5811c5217cc3a186ef0e9618e436f87450d66292c59488f716b22bac11f8393092e437c2dc83b908be11741ea85af031a02b211fcc6d11ed084e3058b28831315dc2c08af2828b415468c90a5048d005e1bd801680a30be408987ed09a20522021ca8d00862b7a00bc01700a2005c0c482ee8113046c3f94017802e003c0a2823f0542406c2c6831904f2022426a8385042508fe00780ff028906260c48016828b005c00785eb047e163418c82a10aca406c1c28d9704f2170c044814509ad08fe00790551a3208fc1c8802f024e055a123ccc105d90626213843d1df1005e007801709aa06242c6831904e609ec86a804f04270dd40d0c23d0fc1067e31184c68313003c07f801682370ad417140ff8bce0acc19490551a320e443969038802f03fc028801681ff003c2f5811b002f17ac00b80ff001d046e08d85c30aca365a07fc31306522b8c07f85c309e9046e82a823d06520acc10982f680d715ac433404388ce2c8200bc2f9001f005c00784e90d0e010c0f785d104961c9c3a2837b00d501462c6831b00a1041e249904280d729542f940519d46091c1ba838500ca08f413983410e15003e007806b0bb607bc2e885ef0e8a20240284065820e00d2028cd03065a1c9a007c06b001e0dec43785db1f8a395c863400f802e0144007806b03de0bbc7b485db0bda1d0c35d85eb055e0194123858d09620dec1ba838508721ddc164811b09da15942e785070a0a1114214832b07c9046e1238d9709ae041e087852c80a307bc2ed806b14461f8c028406b89d2005a028c62f1495010e2bb811a802f0dec00b40378b0216ba013c0271495005e43f801714aa005c43f81ef0ba2176c2f78745006e21bc02184690ab21e8c393404383de176c2f787450ba21d544674037808621fc2c0856b03de176c2f787450dd216340288060802f010c2c6806106320e143b68df710fe10e400b81ef0be61d2c36f803700d6294c0cf857714c901ae01b81ef0be61d2c36f80430b1a018418c83850eda))) (q (q (ReplayFast.packedGroup 6 0x6040208ccd02c2376c5da812d034e09046e48333054500fe0488dd5030206d46ec80830082333414780c518f600fc0688ddb030a03e40cdc059048906160fc8ddd1bbe0eb40c28be7076209220c2c0c518f6376c0208ccd01a202446ea828f030207e46ee8ddf036a3764041884b1bae017c1d786511bc219247958185176903166ef801f03360eb46ed841913b60fbc1ff80c4833702446ea828f030206d46ec8083008233340cd8be700b200ec06a82459e0608e20cdcddf003e376c20c89db07de0ffc1e880c5863a0314251843a8123376c07c8ddb03f2377404883b102b9024606a8041199a00ec6ef819b003e376c20c876f1b8a08e431e864904ba31ec0b08091048a090428b8dc884bb007c042868684933fac6eb41f99bbe007c6ed841903f2110425d8dda83f30f346ed41b587c6376a0cec041199a00ec20a84171bb2375c1d884551f5601c20c7cfdd100d06161208d8f0492372400f82a6812701046668161007e342c0758363012505f668580411e9e050c6eb87971d39024e0be8041199a0584068801f0c961a0404981b507da12ac1e8826f122e3b020bec041199a03ac0b0803f0cc629a2096c0d91f5903c630183468083376c0968dd708a237747548be70762376c7548be702260fbc63d812d1bae103432086830dea11446ee8113008212ac7a9846b1a1611540788ddf175a35141a38d64825b3d3c6ed40f99d522f9a020cddb0082007c07c8415087d03e607c83ad0082007c1378dd708a237746ec812d1bbe106421f412d86b6063c6b240f9887201060ae8d6508a237741fb8dd906b601040968be70762063c3828dde812b0ec407c404187ee376420483ff03f231ec6b2805f08a237741f68d0b08b205f41d78de11aca342c0bf80d1003e051c7ea90091b1e372402080950492192c32386351e4a220c13e81851baa0a546e2417d88b20d6c0c78ba71bbe1b5c20c84a50a2206540c28d4482630ec422c80f99f56103200fcddb019a039406f80e31b9231ec6b28be700fa00e402c80f91bc604c400680710be2363c1d6817d053e1274524819d1bae007c12e86491b8a0f8c13e8dd9081219420cec0f91bc603946e480e317ce037c63d81310be2127401c80cd00e20eb4290413181f2378c0718be71aca037c63d80e51b9204c414f8ddd033a1ce214fc3b5076237841928dd682fb060c0be8ddf1bba0ec4141c84b1bad04c61f18dd9026205767a78dd6826304c46ee863b0da203e46f18ba71e76115427b8fef1bbd04c60988dd902ba1c72098c0e51b92037c63d8d6501c62f9c07c8de302fa0674666850b026105766b280f91bc605f406680e51b92037c63d80e317ce1904341863b00b203dc140827d1baa371414181a702ba0a561838d448507039414a8dc8833b18f4324816105522ed41228d8f04823b646e2417d830606046ef842f1ba904c66eb86410d0603e46f180e317ce01646b280df18f603946e480cd0262102427a8dd9097610bc1c68dd51a8a0cd47fd41318c7601f44418dd5085e377c20781311a1503ee1838dc481f303946e4828301c62f9c02c80df18f600e403e8d65019a3d3c6eb84110c1e37741d882390c7618f432188830e1e19243578dd502fa05fc6a28d0b01f2363c7e08249033a193c14f40f981c6052407c80e3017a02e43df80fb05d21e341b081bf0029183e7a78dd7082203946e4828301c62f9c02c80df18f600e403e8d65019a0f3439586510c921cb4307801f80aa1274278870b003e09045da873988a23332396c07d17ce00e4327860e8e5735940c1871d9bbe12ec1a7470b870e11441f6809319991c1e26c82108e0b066475346dd83da0a946d446d983a20a5c30987310e721a8435986cd04a640041608f6305621bb2215c5e30c01001e21580068d8342946ba46bb81aa3c4a34bc5770b022b32343c4190fa91a166c28d7b07662f42333c6671239045e08b87668ccf199c5218ec91329199e4ba8a4313d119163f789ea8c5f07bc2d7462b8bc64092314c6151a9a0802077c62105f603ba308c4d50aae178c7808ff88bdb07bc84a41e183b207843518ee10e2a40042de894a8bc3289415544c7898e24ec14c89a88b9711ec22485c50b920dec2ab8ff908961734300861700e639820f4c1e903ce00d22dcc5b90b9630841118be88b9708b41108dec8b73387c5fe82251b9516d602f808308123cda009c1b10026086c82e41d583aa1de450181d1135116a633f827a8b4b186430b82a51eb21dbc13c459b8aae365a2bcc73d16490c2e18584a88ae301540f8456d8baa0744395456b8aa616ba2a5c5d50e5514b608981c48a4314348444513839a10a2207c1db0da2116c20786dd0cb9141e3608d1b08aa344a133c267054914162828903053624d2282c29d11fd140e2f28764815b0e0405644f59bae103c6ef44c7853a0a6c48344b18b4a361208dc23d023511c623b8eea88cb0dd4291445f870a1d9a1dccebf077111762f283ba889b125c1bb8b0a887b1c742b844298702003a101c53b040510064bd85611b510fd615283f4849f0ddc18b824e87eb194c2b38da887ab151c4434145865205142f387d287930ddc57e43bb8c3e3a221abc6170c360d5a101c72f0e0e080a1dcc1c70ed90e463ca8b5a86830c5c85541d589be0752195c23d1fb50c6e2bf85ae8627199c68640978226) (ReplayFast.packedGroup 6 0xcf436286c70e8e17bc2d8805f0d56191419e86c50e4e093c431405f86ee270c6c08726802301642b383ad0ac2017c2638041007e07b4152806b00de02241808011079e368a008c1d50022074c48381dd123500461d6808909ee1184008814105b6022c06a80b1079e3732045c3cf17fd004600880cd01a203540d28bff172e1aac0258431014900461d68089025e13dc008808b01262ecc6028bfd0a1e1cd422c8be50cd619b40d88f070d862084106409389ee08e4058863b03b6024c2878e210e6a347a049cd090e6a372a045c4f70a1a145460280b11ba500461d68089025e13dc0458bb302fe00445fe83c717fd022e1d682390c760eb409783cf078238640ed86d10b2613dc79d87351a2a022c1af832f0a45022627b846103da366c0a3814917f600f406a8239016218ec00f86d10a1e14547088e05073610441cb8f3b08aa0d647038e0d011604543b8844f0a3d01be23081ed0586176c18085ef1b3605243a581d5020618e431f8aa1132101ae02c83d30acd016602f84c7008200fc0f682a51b52383c5bd81d506020b0c02c809300d6022468e80ab027201bc66d40ab83da383c0448d1d1b52074c2308c03096e0504168820f0156044c15083790fb902ae06a82c316f6118405580710c76076c2608f190bb2353c10080870fba270a055c5e7075a0ec471381ad1c3d022616d8133096d01be0e984f708c2337c08c80eb0ea60504332866b00d23c24783806f015617bc044874b13221a540e7863704620a2c10640ab8bb2410c2c189ce80d70b0c5bd8e0f03da36a42308907123620ac0ee806b180604e40998cdb1a3a03ac3a986651e1225742ec820100df058c085406b8586383c03480d500d601bc0a08d1d0c76040c0bf81db098204742ec82b10f41024e02082a5098e00fc0f68da903aa0cf436387470bde176436486391542273a02cc1ed1b52016419e86c70e8e17bc2eb89e522a628fa02cc2c300b2024c4b8882b01b1024e0f68da9012627940e88a3e8127383c601813919b604cc68e87530cca3c2407581ed1b522dec2eb8089202a32345ce837709a102262c1810902c6080202cce0f03da36a4230806900b2035403581411a3a040c0bf808903ee0b548528e171bfe020414380930156264451f858301b3175c76340ab836607444f285d70a7e018c3d0874b048616f438f82c4812725c4415875f0bae165c146408980d212dc6e8897104d6175c31b406b85860b6c16b8dd1207a385a02fc4c7007e010478a87f6808300fc66f86530ff60c0404482a50a86131c5bb85430ff6154449585830082185435c806a80831f1412781ed06ee0a8201fc041007e0994485403f854a1ab40f6866707ea366c180804116de195c01f805f079100fe8288cdf0c2a3a4c01f86cd0d4e1ae411a84430646094c16082b3063e0584184831707aa23ba02fc0930a8e017c127888680bf12444b34041854a07b4356866707ea100432b8cdf008202ac35682a500be27c435682a51b360c0406c8a0503ca43e206cc98108fe369425582c3075a13dc06c849108de1bdc7838a3303ca0784349876b045d03667c1824f115102ae35681ed0cce0a941fa80410cae337c02f8093889a093c477405f96de410a020c2a503da1ab433383f516de195c66f83c90e76010431c89e904d225d2020c2a503da1ab43338b6f0cae337c39d81e3007e18e45508994807f24fc5028627157100ee3c39110803f35946ed803f03060104666805f003e342c06c8a691e4a14443408641007602ac0d383331d522f9c0498678807700fc00f8d0b01b2010466680eb00760eb40da8dd90816060c04186d5093203546e4859f17cd036622d815c803f00ec1d6805f036a376401f840b0306020c7548be700b2035406c8d45010e06440748de1003e37747a780f71bae0d6c66080ed0d7616d4255849b1e6a0e7427b85650bf2032e1b58438803f035401f801f033a032a07bcf4f1bae3aa406c8d4501ee06d46ec803b1d522f9c06a8059075a017c01f840b0306020c35d865109561b8c21983ed087103de0c880ed810e007c065841b1bc60a3c14480fb1ba903a61d9815c81b32f9c06a8041199a016402f81b51bb200fc20581830106121433884070cd219bc05b867d034e0ccc049c2931ffe372201dc05f01b237740748d45010e024c0c8803b026a2f9a01dc1b51bb200fc20581830082333400f805900760354038863b0c821b4436780f70d0606a4065841b082e378c6eb835b174e3cec24d859907c1024e01f8041199a342c0498be700760354038863b081e0572049c0d91bba0f340498c7b07fe05f456a40e981b2377401f81b51bb2010466680ed090a14242038be70ce63c9409a8d0b0cba057206cc05f007e060c0208ccd095e03e4062c03b012308e47a08c1280bf0104666815902c20fbc63d403f836a37646ef803f0812375c4258dda807f376c01f8de303f2377402f829f01f1017e0488dd5030206d46ec80830082333402f8be70076035411c819b0c7a190414085490c921a0c6e480c518f609644ed8dda80bf00fc6f180911baa07e46ef8041003e036402f812d0a92050c347405f9bbe376c02f828281b3377c0fc804101a203646ed8c7b1b92021407481438332050a096c0911baa06040da8dd90106007c328870f0c9219f40628c7b008a01e41e88dda818b)) (q (ReplayFast.packedGroup 6 0x265200dc37307061dda000c01b0e8a01fc436800103de01ec3928747000d01ee000807b0666018404180810aee21742b985b30b7a069c3a286b30fca144c15e407d8c161fe203dc00100f6069400085d9105d01ee400807b01221d1418c800104ea1ba4041807d10ba4364311884d07860e0440e4091800209d43a280af10ba15dc00085130d661a8405880910f7902c603e808104a102be00082750e8a1a8403e808110a61f2c2c1851304a1024669487b880f720043a2807b00ff15fc391871b0002292c79387aa80f71d1442e886d0e461acc000807b010602042bb869d0ae621942de87e50f6a40043e782b320aa08f4016c45f20c9006e00081ef000f01042f9400190e2006c426861f00021df4420849100fe020c03e882f088e122c381867b02d6040c003401b80021df4122807f010601f44208801034605a4223882e800f1a4423a8f5107de0f8c2628b9305c10006438824500020bbc016801b01223ddc0034091803605d401680af060e024419840af86560554016801b06d602bc3c08053155902be1fb8007870201ec1708153000e21b4407885d0aee1c6c2678545208d024603e808105fa320a016c09f0037213440e807f010601f4420882f07861bfc244400182b202bc03f8083010212ac30f8001063a18cc668802d04c202c46a4816d19aa35bc239801b09920eb406283d117ed00b630f8633005a0244369402d88e6187c262807d010602c4170831d19a2097c63a825b1912090430f830719260b840ca807d010612ac0ac815d18fa31ac12584c9035600b411380e3173505762558159010601f410d81ab18d502c630f86330123107c893839480030914000401b8c3e39b412585b680030b7c123815d016210dc23e861f0956056426290f7003605b41e883ad083e0004057808300fa31ac0488b9a803711f421b90f70c3605e426890410036187c262819505ba0502123c31719a105761bb80b18fca11cc18b8cd107e2187c03e8081048e09247e980e910ca02c43fa881902ba1a7c05940b18102123c402881f106a0e4c2ee85950a7602c2124c85d0c3e1d6440e807d01020f143518715091e201439f879e848f09243e48759048d09267e982478f86123c3e3424590e2090e23d81c8847f137c2f58010802713fc009423986ba3802118c6db04f5086601a87772025084e19582ee83f31ec41c08c98809301243d441f38a522caa0f4c4af1b7507961e08fe883c308fc69541dd83b214dc10c41d79dfe07ca0e4c2ff03921884304900906ae3dea0e9c58115ca073e1c08ace839318847758815194a0d441a683191f1100a60148ef0831308541d3411185321ac2021c217003d010602181ef0082084c0e48429039a0e040c481108393010c0f78b290c9a2c920a2c4350d21010602181451f8a01020a2c467028a063e3cd817387021a5a0a2c37706f61d5a088c1311459022617c8144808707bc0e9848f0222010c57a85d91ada022480789568087044402181cf0133137c0b98098822304441bb8381039104460e7804308c2075c296831706820b3c08981110ece063c21481e702ed075e1bd81d3091e2c320e9c1d303de38cc6b68089201e25920e9c4610086073c0e9852d06820b3c224844b166e10a40f4817683a70ddc1c08ae508ce2c5a0e7c1d3039e17640eb916911ed075e2488b3d0bb245a20e7c1d3039e075c2488e3322d1075e0e988a3201e21f20e9c1d303ae235c46c848f0702130a0ebc49709222bbc1c08b1683a7119c0e987a506f6205a0e9c38110c5073e46d84911631072657284671649010e02183771cad05fe0bf8928836b089c6d541b1908e3022014c02f00521f720d6c29d0c4e15fc2568fa88353174c7bf41a78ff617ba01bc29d006d06960f785ee834313341b381d90a6e434a01fc5770a7a00fa0cfc57f0a8a36520cec12d1cc1066e38981d9214d06162f28edc8307155c76e417f9242068c43c4161891e05820a1c2b9028500c601882f682fb13542cd4177809e0722050c6610341012e02580a082cf0f4c15b416587a621620b0c57b132505762c19032828f124c857414389ba1112028c0110a5a11d418b838102220722002c32900a2001409ac517033e0a9a098c5d10c5104b61ba8610822f045c0bb411d8af642fa08cc5dd0a82326a085c57f10250426084858703be0a6c12985d502160b040b081671cc5042e35c86b30c2a1b140b283228213077c2c385d50d461a9c3528ee10d920b0415e83230b76058c30a40fb8a7a383a07cc5810ad503de66e85ff19d903b618b8cd105dd03a62ab842a81b315fc2e9862c81a339446938c17192a393c0988e588163134c2bd843d0a0102ae70f8ded1a5e35fc72783051841029e4c1890f11fa077c49540a58d1225dc4f581d11489024e17382ea8117395472483b3182902268b48a4a80df3ec4541406b98220884708405f9d2e304202cc57f1b2901060f780a6807f165414e86bc8023016402f803f0082004480e806b0afe01bc2d9873309c901be2bf8ec680d70a6c14c891080bf0164008857f007e010402f806f00d61fdc2bf8f2703ae263a035c57f00d501be0f6803f008200442bf805900be41c44c2829d07ea093c445898d0922091a035c29d13a2261202fc9d111f50166344801183da0a9426380111ab6337c01f804100b2159c00884c703aa) (ReplayFast.packedGroup 6 0x2a04052909482c3060c13a800502c211a454088f10bb61254412416182c209d45a1418382c22cbc13a85eb093e15e432984390ace39da0b0c62304ea05841428b0c82c309d454085db03de17bc3a286e916aa058402c417384ea291207cc0f9000905a68ab85cd08f6187c18b8e6b02bb092c18541518a7600120a6c1d9029904662c389a08213125c0f78168820f077c105402d823600b2041c31521b1019e2ca8b54804b1bc45a6400580ce2b9c0128083000a06740028a17020e187c041855915ca11cc0e48a91048e40c4465810913750096012810708ba0012012c06715ce001417d894f142e04645728a9103b20544298857f053a009487c4151800a06140834119800a041c2f28182820f285c08381191521041e00280ef020d04660338ae7020e001408c855708f6020208cc119129e2b940a6c57f053a00942a390f88233020c00281cd1cc20462083ca1714ba0abc56f8559031e041c69f848d00b1041e50b818f020e046608c8ae4820f29741578adf020e020c00285591cc2073469f8493039d041e5738067942e2bac2bb810714ba019c2ac90450e3e08ec4a7410795d6019c27b8005142e17544a787370a7a15dc03e87310b560a740778a9080cf019c00281c900b20014246815c80cf019c02c848f09222b3c59788ca80cf2a4450b894f0a7a26ec041800501da2bac3d2806707da1b62041ca1701062a4430d810715ca185c86c89bb032a05340838ae50b162b3c2ea8d291dc21f3402c414d8c36041c572861721b226ec14d858b159e2bac2ea85750ab229744a781d102a20acc0cf85bf00b2123c74a830d0a9605342214107820e26ec0418a9102e63e0a0cfc2970c3615d43ce82bd063e1adc126830882e7151c4a741078b1e1564567894f0c4e02de247805881072bac083894f033e14f40b980b70b1a020a0b9c58b010502de4db817314b228447d786b70d4a00140e48acb016e232423982ee833f041c002853105fe43b2083c19f0b16186c30b90d9129e00140e485750ab2285c4dd8acf0baa0a64083815c833f253c0b98ae5142e43ac52e417381de00120aec47315bd001657685d10ab207bc00281a702ba1c9c1028745000e2a120aecaed000a074c2ac82b5000e06a43a24005942e2bb4002819f15c900160d28aed02e6285c0f78aeb000a018454882c3000e1d143a5874f129e1acc34a86cd053a452c768806302b900160d5800514b906961c087a482e7069457281b702e62bb40d68381070a003c13b81e702d906b60d28ae5035a05ca0dbc1a515ca05cc17781ad87021e8a0d5c513212905ce0d28ae515da17442ac81a70356296c003874502e61c9a0d5c1ef0ab205cc10241a783de17442ac857700fa08043a285db000e29720d2c34915d9067e807894e832b07444a7418d847a079c3b6418189fe38ba0bace6f1cf612146ac41698b0205a20b6c37500c905ae28985ec80a307bc0208e72804f0e041bd85e7085207340b58241031a009c00387fb02da0144177416d8e9618e42c181690f4a20a414c856a82d713542f382b30b9e05ac330811b08bd05ae2f38429039a009c3fd818d070205ac0288f5d02d901462f5805082db15a40b4416b8702009c21481cd0ff605ac1778d8882d73d740b4411b83ce046a013c37b0702009c5168a171446281c48f84670b0244d2013c16b0082009a0b5c16b000a1382013c7fb004d05ae51e838110ae001c3a6870d0cbe286c259406d800e1d142e887270c1a01b2003c7fb000d05a609885b10b763cf2000c0011b1505662788dac825302e425a411f9f0226c414e890c823307644a741118c4e076484f40c588be1194229400b99ce002a05bc1d1022102b610983e480b325a402c8adb06f62cdc51a806d14ee0abc0ec854707ae2cf2036c06d167e016456d80ad08e22aba056ca35016e2ce40568b37099a25a42a3857f12960a7439940b780b22b6c0368343167d01b651a806d0aa225a2036c06d166e02b602c837b15b501b608f812912d1016602c8969018a2cfc2aa85f30e8a1c4c0368b37146a07647268b3c80db25a40628b3f0aaa01642f987450d6601b405681cd1a5228d2056c0c508522cfa036c0c5167e05a40568969146a07340b48b3914ee0564557829d000225a40628b3f0aaa01642f9874b0d2a08bc0fe823300da175c3a186ef0e3e20f465d8ccb0c6e16f42df8181064e1afc58d80b70232104c773416994ee13dc0628b3f02d205642144169955e28d44b4829d018a2cfc2aa80590be61d3c366874b0d2a1d14359914b1da205760c08513045e06dc145832706aa08320acd05506520c4a062c47b02b225a40e48aaf053a031430f80e9166e28d40ec819e818b25a40e48aaf02b2154c14e8059075a2ccc1c788e502ba28d40b48e2b1c4a155c2fd8439166e18cc062416982b22ccc4b4855303922abc02c8f591f2a3ffc2528b851ce239cc0d68557166d05767058fff1c75056658d8b3904062cf202cc059167e119c58d405988c225a40ac8b370a9a07245578059146905664b4846103922abc0ac8a771636118c599861f01d22ce401f8b3c82b3384c59984631635016614e81d900b1031651a833313ba077c2a2893700b101fe2c181a300fd02c61b2836d0a5d02be25a80e31c7d024611886a88107151c57240818bca442a03fd0c919ed01ee51088a9011e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d403e406180a2182c02c838100c2022424780270baa1d6c38080b102963a34091c44700f902c60308059070201440588089091e182c01385d50c2a1b34048809d1da20c7c3b08ee12242048c6fe804081630164416849f105a01441c0814302aa07941bd8439039202241ee8e6907d2079c01982110161079e21083e683cb20b40b6c38102f601742ce837b03c9055682a802d0d81050e4168381062e171c560814302f601742ce85e91a32046c0aa837103c9050e18b85c715820e140a1816c83cb10e427b856502a239e20e5c1cb1c6d07761bb858f1cb603741c085710c6618841bb858f1cb6037418e82b9047a06fc7ed8193066235e4227905282d70c7411e82311a663f6a03dc173032e01ea083c3df02d63f1c083416b800e05ac04e817b020a0774013410782f6001c0828027020e00da082c42702063be40828fa083af30dc3468bc6839738f42428d50807700842e58375070a0dec2f184d5004214c401d880c80af14c40e781d70bc63b743f8853103ae073c2f181e7077a015c2e48f4d0a49015e0f381cf03ae07941e683bd06de015c29885e3004202043e884db0e123dd401d81c70395079e7a781e50a62075c0e785e31d523b74010847b010200a4384868b02561474227814083cb14c40eb81cf0bc63b741be8383087101ee2a5807a83af075c1bd812d0139075e0038547013907561698140811f0224036808f006d074e2e98ee4839f073c1bd81d316a214f44bb41d38a8e14cc4be41cf82a204b44be41c980ea126c03e4071875a01c203bc3ad00ed034e1d680d2818f0eb40634005876200120dbc3b3000906b61d7800483570e4c00241a988c60012096c5530009046e08d812c834b10545cc40938126085a0cec35d03c900ee01d82ea8097012c3dd419b86ee00141c0865a832f0164248806c831b151400241858d56075419c838a8307075c00240b580a202d402c40c5862a163423a8381018a1f640c64007800e2d5a03dc00700f505f600381f282f7001c5ad4177800e0e420b9c0070f810176003805c82d7001c5884161800e43a2098c0071f0d043e00387b08213001c43940d3800e11b2063c00708dd02860038a2a813b001c4c04091800e2b0a044c007162901f60038b2a80eb001c5a5406d800e23e2033c00713a5018e003892e80c3001c0fc4051800e2d72020c007150d00de00389f0804f001c526402580ce009200bc29d14a100465ce8ead0121003e14c829d1355001e003800f0021001e0088089000d0046008837b00a1003e003801700220bbc82a83290702343412a800e800f17ac00b80110c4a020c08f89ef000e018200bc037002d001e003874b0c7218ba00bc011001e073400b80591f8a009c030882d118e01042c08063219627f2031c58100c501065338b130bb6435a013c01100b2003c0e68017000e1d143918027008201b45259107148d01b602c85811f8a123c031c1ef0261010600387450e462c4c587806301660a7411a9055153d00de1c080118022010404e8b250bb20c845aa40118022005c04e8b55105a01b40b08a8101a61d1437d8377013a00dc586406d813a20b45a18059091a2d542bb806c806f060c59240118bd6004401b8061000e1d14359809d148a414c087858f0206014c16081cd02fa1d7411e8fff0f0100de03080070e9618e404e81ef002e2c3401b8aba802f01d400b84ab05de07bc2e8832d12fe2434444857d10b61eb43a285db000e24c203ac97f00fa0144003874b0c7205dc016800500ea25f203ec97f03de005c2e88377008217cc3a28959092601f200bc09d12ee0e0400b80070e8e174402c87cd12b1005e03080a1002e25bc274816a802f0284030891f02d6031c1bb8109002d031e00281730a9e031a050c06101420f7c0bbc09d12ed05ae0bb8160821307340bd816b021221e20bdc91502d62492050c09d147a02844b540c7839a425449840a182d624a204ec2b5013a001c3a287130ff63a0c52581d912fd027604e85850ff601042ef409d856a065c58982b50ff6001c3a280c70336027426f87fd02f5027615a8185018e001c3a287130ff6184c4e881cd033a069418a858f04f602747e5875d0c260dcc2718f6b0996028447981a7892201620d2c19d018e0ad43fd861313a2073480781850cc2001c3a786cd0e8a1c4c14880dd06e60e0c2718f6b099606940508978834b0acc18a866120aa3b3c3708193063e3a1c19b87871579037606e819f847a01961b98064833b0ad40cbc0070e8a1fec43541958b1e0fec67f84e6831f42c44284185847e09d400387450e261fec164417786ee0b2a04cc4750a5a02640bb40eb81d607b45ec40eb973a04e409981ed18e2331c68080eb1ab5060e02c8579090d01961c1806482fb0c547b0412d8b1a0c5415981e7047a419c82a8832805b1984159802c81d703ac37640af8aae05f45a387f30259029e2a58a1f014d022e6b18d3d090a357a028c1730116011c0b081ef00f2038c057813d09e20142057c4f1015d04de1cc84171d3d022e0b08381008206140b0817309e2060c03081ef087213cc00285f30e961b7c1db8e73071204dc1a5833f0d0a34dc713808b0e0e30bc1828df2830b05840b984f1030607bc21c8e3e830701840b0817309e6065a0b9c42902c30584030410588ea188c082416184ea17ac0b081730ca6) (ReplayFast.packedGroup 6 0x112c7ee83870092013c0bc8141004e417c5e6840281df001c30f8e8f005903a601980dc81cf00fc45540dd8eee08f437040d9812207b40528377023e0a940118c711a022f64067803900e2190437a80d3018e115c2558da31802369a05bcdc117c200146db40b1812207b4052811f054a368a04cc47b000d01fe00d809900fe0bbc444409f803625bc2468099123e027c1bb837b1eba25dc05281d2813f001c23d895f003625bc24d849f091a0264486891f0352390c17e8931055e04644bb87f11ce101fe0488099121a247c2ea8941003625bc02c860d00fd02664bf8577065a257c48f85d5003625bc04c8959028e1c04870805881330244003895f123e175400d896f12820ddc0ee81a9097a222204ac09103da029408f82a516dd008e04881ed014a047c1528da48037001c04a8977004625640b4801a812b0dec003861f00ca03a44be815112be17740d5897f0182134c06c406588e6001a011c0070902001c48f8e131262187c1bb8145070212d44bb802303c20a1448640238a62015c01b401b9112125c04e80570c9a25fa004ca3d00ca430404a80fd168606340048b07003602dc0f1401b812a2d0c0118a3c8013213c1b98383001207340ef80dd13c500260488ab5109e13ac86287190d8a0c5c00d8783001204744f1809f02d5025604a83811c95025604890c1156a28f42ea8381160e026c4b740658122001c55a8a3d16420254058896f053a01942ab8b451dfe06ac3f88007012238bc70c85fb01060a92032c09112de04b455a85d5070201946c48b0717120262058c091156a28f44758b4312de1b2435b8111229607640b182c0812b02c404a896e816325bc31c829d01f20e045834095825a0a7431c80fd0b5d00fe0488a07000e00fc04a847b145a247c020812d147a187c0748a450ba615fc0d38c6318fd0256003809106f6211451e8a07123e0254522407b80f611e201fc091140e28b40588a4506f600fc51e8495034606a425c87110d9a452c48f403f800e0244523803f140d02c60038091148e281c05881a3147a00fe70989fd123e00fc52540b58b2a292a058c4cd0a6602d451e8091000e187c2bf8a0709c602c438c84970d9a288c1918285132d02d629984950163193452540a19cca39f40028c3a813b0b7c0034041853a010204dc12d0133160463f40958afe151c0fa40918486001a01dc03b000d023e22c8b26811b0a9408f8da88117001c6d08cc70dce31c46cf8bd9012a04bc2834089821631fc4b5407d83521412036c5c30b8e3aba032c37b0871018e09c818280c327f4523891f0ade288a028c08b03d2399c6df84851a8500de00386010bc6060a016c0070c3e39b47988116800f001c0168036808306a41c7403780c201640468041006e183403e8089091e110c18f8051016a30940364051888e186c028830d02961462020c38101320102030c007012101761188048804f17340c98e87061d001e02c806100ba0144013810507be001c26782090139017601b809b00ba03fc0138131032e183403081050ada018a030c061004e02c402c816100a21754032819702fa0e04003810f099e066c0918e9a811b1754013407b86fa1d9a033c49f1c790176073805d020e05b202ec0e706f605ec2b2815100f6167402e8dc31dfe05ec0a88565013a39940d580a103a2019a03dc17b02a215940738efd074e0e04077809d011a06ac03d80a0811b04146728e351e9204e409a85b880f73bf41d380e70aca05ec0a88381013a03bc08281cd006e05cc14c82c10d6e1a94129808d0fda023c03d40ef82f605442b2843902ee397a073c17b000e009c2bf8061028503663bd872e818b1d442c785e30c3a05c42fd85f9018a1f740e38ebf077e05944188f59194903162c7861d0bf217ec22780c502ce0522062c44f0aae163c2ad8011029101ce0b8807303823d82059c137087101d60738b2680c301842f383291a3203bc04d82b305f20bc2030c0ef013641541948d1905f2429409382ed024a055a016c02d00c201060b0800701b21c5402884cf004e252c04e402d804e01442bb816100c201b404881090b1a065c2ea90450082185439082b3023600b422f817b016608d419d80c500e9010603080270baa065c036807d00a2058439d80410dd60e040448059088e0f74186815f07e503660cb80d88083287c0204063943e018a0cdc2af008106565d48cf1036e33820aac02f057206f40dd819302ad023e0478b6882a70b341dc8034816b009c0a980b503a202720a9c0b50b06054c401806482a701640aa8153091e02220aac3810131054e02c860d016a0c5c01380910baa35f430a80410566047614d86cd0d4e047204cc09900c9050e02081a10139045e08b84c4823b170473f4099800e018404c4117849612a205ac061006d026e416806585de018602880b5105a024404d805900fa111c0328061000e133c05a882d060e0c7c0a9814b0032174c18b830d0112163c04f837f03360bd41488d5d0329019602c8123016a20b404d8059029600640308007062e045c1848fdb055a0acc0be806500a218342e984cf0df21bf408e4117816a20b404d8059029600640308007046a0144267819f022e1ca4380811d9d1a022204dc0b501360b3a08bc11d0111026e2e680b5105a006418b8ecf047a045c04d8766816b2cbc058c08900ea)) (q (ReplayFast.packedGroup 6 0x2e8a07bcef3000d03d676a800681e33ad400340ef8c12001a073c601000d035e2fd800681ab187c00340cf8bee001a063c5f5000d02d62f28006815f178c003409f88ee001a04dc0911561025e04882aa811f155c00340858ab6001a03bc091054901ce2ae800680e317fc003406f8c0e001a026c605000d00f60488abe804b17f40034015800e406417b90b1037e18742fa8014804302440038021004a01a4001801109060f6c029835d007a185c30c85f5054a0ddc1bd8113021a113c7ba8152807b001c0488f951d7500e604885e080430244003803d004a00e403480030022389c6e68021044a0034241812f07b6345c20e805306ba09ac70a8ce71d761ddc2fa8053021a113c28e8fbe807b00940018039007a0034026406785fa001a026c0070122085c10885e3005e070c2af86170c3201cc152403d80d2389c006803d000e02442f18e27004200442af86170c3217f41ed805306ba146c07a80350372070c03984d9014a368a01ec1f710ea0134115807e804b001c01c8011004a0bf4003855b002217ec0338d6901223734152803d04ce098c30e403d81223734152824101aa3e54026803d00e218ec7a2806f1b8e06cc11b85a3051237d2037c25b04ae1872033c0070ab6085a030c44f195d013610b8d92804b00e403f8025000e08742ad855d0a620034026857f0b5e0b94398404d85c627e2021c091054a07b46d1402580fe087401c842d0a620c6c00385310b5a156c2ae8024807300e4110807e8073035c001837b0072406476d81ed035e06ec1208dc704fa010c7c980768087001c1bd80111db640640df82f7216208b46f985f7002900e6001807f045a089c6de8d93000e156c00885f7089e0baa006c00705fa0042001c00700862dac1bd8059000633c429c849f19de00345928547013d003624d807f0a8e2d0a001c007008611dc2298ced00220f0467082fd0006116422a8cad1df633ba001c0070122010c1bb847708a617142e485cd06fa156c01c800300220bf40268cd907a62ea42fd8ced01a61bd43208505001a09b4664404d810a422c10b804d107500e665f8007008611dc1e98ba9019e00e41e08ce108a633b400880710c821bd406380d3095e11646778cad05fa3bea021c0070022010c67885ff0bf603dc0308ce1000a2ea45ce8eab026632fc00180bd017e32b422c84530d22071422584a102ae33bc65b84af01e1018677f8091008633c40308ba916d6145466780591fbe3e5466c8221013d018675580bf1fbd010e030804319b202447ca8fde80c314c40088ce1032a06b409e8cec80871f7c2d38cf280170244005403181222a92009c011043e087409c8c2e8023001c00880310aba156c0098dad00fe010c720806103b20092030c0070086390400880310ab602d45234043800e0044018855b0b3900c671f807f0122004c6d682290456382433f8c088027001c008827f000e00440188e3f0aba2524009804303220b740338007012200442418e3b006238fc2ae82f700c2115471783cb07563e548508e09154e01fa030cb2700c2382404886ca80c3001c0488011006238fc2ae82f71aa642847ca8e41003e0eac0c04043800e00440188e3f0aba010c43a801f1a420bdc2418e3b00de38f47f68e2f08b20182037c01f1a42115c030c59d164e39040a7806e8087001c00885e5090604047f081f103720bca018c007002214c409f8091002200c4009905f10ea348400f80431c12354c7ac8e41066213ec3728a828087001c00885a71c82120c2128e3b1c5e13f40474013800e0044241827f002638fc040804310ea007c0308e09044601fa030c0070122004424180130086181c2e382a504aa3b3a021c0070022120c00980811c7e09fc6d6807f043e010a009c007002215740098dad014a004c008807f00c2007c1e981b080c3001c0098011090609fc030807d0c3218142f2821680c3001c0098dad00221574241827f0c2e163c302859d0bca390401281d900b20184525407d812220ca009c0070022157485882f7129207b402a82188023001c23d80070122004c2f1862b0c0a185c30c8097173a00442d480070122004c31580970bc6181430b8619002236b41dd8e3b054a1aac03e8e08802300440f64097800e004c2f186050c563ad471d8c09000a38bc01480591fbe067475e81cb0192055c08986771559004e77f8e3b1c5e00146048b9d1c7606b40028c09191e12d40488e3f201238245be8b7f222a158c720815909e2004c00f90a502ca047a027c07f012e002421c849f009d025e048800903522a945168af50baa124c7e2809a809f024403f8b85170639c402c849b091a2a9404d8af4804f001c23980270ac501060038473004f0e040164019800e016403f85e3004e3b74004849f091a0064073847b008206a424d812d1cf5010604885d5154a053404d905b1649006600380910bc63b7400c804103ba11ec00380af02263f74108877280830244003807f023e0a948ab85cb014a07b40968da8804f026404880070aae009c05281ed023e0a94011804101622f6400283a31b3d01067548da2804f0244003807f0aae016418a80ef00121234020818f004e17ec0898097096a0522020c0e70c4e024455d8b25008223c2013c007062a155c29890dd004e040c08980e703d6287c5404027862a3a3c22985cd0892) (ReplayFast.packedGroup 6 0x1e00384390021001e00384b5001702e400087dc800f001c008800b1b6210e41c081cf0ac638d40028c0e800f02bc0268617000e02cc0084007815e013430c861701e2050c005800700221a2c753807f08720ffc13d8015180e06d47024015800a30345fd845502a5001e17b8055070e001c0f6400b8016050c00680111d5201fc52486751119003e0708ead173a053a005c00b001b04dc008400b801601fc705800f002a006c0068a4901c638ea00dd0a500360484651401ba142223200ac07f004600541a2888d1c8a21d403980b5009a185c00d40158016008c852807f1c16003c09082711062011400a80ee8047382c03f801f149218c411180471c8a00567598e3a801b292432a86308017167400a8e310176391c0068e450016006c30b804d016a085a00dc023214a006c02685c50b8e024c370400b80e606ac005401b8c32008c850807c802b391c0068e45005202d402686170c32006c1d483ab002a01cc17b807d004500a6723800d1c8a085c00a801b882e38ea00ac3a9075601cc1e582f7107e0302006c53100de02d4006859d1c8e13e427d8e31003e08541d5400d828a382c2d3859d1c8d002e2ca8b2880030164000800b01c60e0408e804e801702fc00080e3023a02f4250860d0066036c0708069003a3f741f6800b0aea185c30d858f07f2003422981790b8a3a1c02681ed0eea0c7c00a803f02b617540b0401583da0e2c02880eb02122252006c00b0c2e0004227800d027201b4026400d8016185c000813901dd002e05f80330002038c7ee80db07d61012000c0330056007401480dd017a000407682130c2e045a000c01d00560004014803301ba005405e800d0702006a000c00b0ac60002009c0330056007406e80ed0426004c2c840298002002c2b1811902360074015802f09ae02fc01980bd020a016425483eb00420bbc743838100ce10e40e5402181aa131200dc439015100560058001005600742b18077023604640744001802a2d1c03b800b017e168c01983a5019a02f400d818301be10e406a84c5030610e409180b501f2015c09380a1042e069402d80ab01a200142088bd3177e2fbc22c800080370e0400ac00b1fba060c00980e501be0ff400a861904620204019801d00561ddc05e802f02160bbc0ab4015801600cc7ee818307ee02f405f8013094e0164015805701ca00743bb83a5005e03f406581190256055c18881d702ea00140554013886a0472006c0d5022d002e005820f006602fc015802f003a12fc80581008017002c05e844f03a9002e015802f003a12fc05780bf00663bd42d081008007027403f8003002204ec0058139001a00dc29880cf003628f42ea8053004215d400984ef089e00a4018815f0b1e147411c82ad0226005415f86b70e2e1d8c580808901350086001801b0022002c09c813b001a00dc010808f206200c635580c5008500860058011000604e409d8021002a014c00d8a3d001a00dc067856302260e04276837510d20ab402c82730d6a206c3bb402180163bfa00dc0210016004400181390276003401b8011019e000c0058139089e006c0188bdf1ac207a40028feb1b6500c6001844f00160044067807f00ce04e40188061000a089c01d8e190a2a0622030cbff043644445f640318006113c00581a90062044c00880cf00fe04bc03381390522444401d8bb917a22fb40d188af1146433c1638fe28077001410e8d691bce12bc0ce8df0804300440058003027204ec0068037019e01fc0338c2b089e006c6dc821d222237ba00dc4f11ee900565b18b85000a2e02009c00b0022000c09c8617040e00da006c00d0016000c008802501ae031c0088067027204540868063025a30bc73980051cbe0d747ef8fd9089e030c32c851c801b002c008802501ae000c09c812f00c600340c6803b12ed003600880d7004a30bc6c28d371ce600140308e5f1fd639da005c003002204e40108003001600545dc400b813e008461580130006006c005800d1ef230c403a8c2d00c22f4203ac075010a0d3c04b8698801b000c008809f001a0f6a005c01b013e30ac0088bed17a2019c0898151058e3054030800b1859018622b84af12b5004e010800300c2027c048811d002501d62118fbe802700545dc801317a1005609780108027027c6158bed0022034c0098fbf084630b402c807508ae12bc0ff806714d5004e5f6837b0022021407b80130c2e186400a8bde81a730ac60d83db08b202140698b270de607fc0ed87348123000c09c801080c300440018139000600841bd80111db62f7c0488bff045230bc006c0cf010a00340304149a03609c2048c37b00223b6c03382171bee03dc30b861900ee052413c40178122005a062c091134d0236048808c800f0314003416381223d820b0c0910309057e048818e801f0244007415982d2001a076c0ed000d0206040800682a702442824151812205fa08fc091023d053e04885a482970244263414981223d7a0a3c0910db905160488f94828718ac003413f8a06001a09ec09102e104de0488ffe826b024467341338a72001a098c369000d049e16c8006824b024433f41239dba001a08ece6d000d04660488a248223455c003410fa01a001a085c0912201042604890f4820f02446e741059af2001a080c187000d03fe048830281fb43f400340f98122))) (q (q (ReplayFast.packedGroup 5 0x1c30b8619027a01ec00e800d06ee006c00482312076028c08885cd047a14d43b4400f800e185c30c813d00f600cc00e8005026a0372006c007000a00347df80c3026a0e7c1be800301ba01ea006c6190c2e003409e8002801b000c00383a1000a006c00c800909b6003c2d08526800f001430c801b0032185c0048003027a001c26d8025001e202a003c0230c2e1864001813d003600240c18007001a2e7402e40258c2e18640028003027a006c00c800909b6003c29540238c2e1864001813d01aa04dc21c802307fe08c2011c0990fb9001e0318006803f04e4003401b81ae001a00cc0c7000d0056038800680130094003400580ce001a001c007002a000c0058067000a13bc09880270006002200bc09900590016052800b1e66047c00a8003013201dc6d28d9f000a010c7548bd8802b000c0058eff011e3d3c058400380160f3c0018015018a0dec3558042802b026408e83cf0017001c04c800b06f6005406a81590266012c097813901b100560058003018a0dec355814700ae010a005c007013200240998123008204e405781ed1dfe073c05280b680130024001c01500ee000c005837b03da270c00b8103003e006c01f887711162214453801907162db42a381fa803f002c1bd80948037001c2558067014e041c580814d0d35006601f88a0802f000c005837b002a12ac00b80c903160f9c00c809900b207b40a08191033202940284019800612ac00a800b002e062c04c837b03da01dc1e9849f014a3d1c25881e90b11005e003809908a6112c2e685c500ce0b4c0ab814107a6039c30c810a8017000c2558099009d000e00380150956026403383770016005c043905f0fba007401780790282040c001868b02ad005e003800b06ee00542558077070207b40b784b5002e040c00180571e9e016475883e30c1a1234052808d01163b140a5400b86ee02640054017800e026402c860d08a60e041bb8067002e186408780190ac5005e003809907060ddc1b980670eea046407f87da802b12ac17740078132001a008c3150215003e30c86171bee3c040b1400d828a003a003c00d002202bc0788085009a0354003401180fe005401e8017053a382c011800500223aa45fd4017802e0054523803d00fe01cc0a68b50802f005401e8a4700fe03d4003814d06f62d4200ac017002a085c85080b5027e01bc08f8d9b014a01cc003401780fe007c0ff801b00de02d400b80fa8037006c01483d9002100a603f801f03fe001c09f8a71002e06ac011ceff1c09006e2ce807f0576006c01183c70021008e6d880108037007c035805f09fe44b200ad0a5042e428405a88310099) (ReplayFast.packedGroup 3 0xc1a9400d8012027c1b780070002039c05a84530fb20034001c0c3019204d40568f6d0002027c00380e7016a03242e38002801b003404f80070002039c2e380b506ee062c001c01100050036004809f06de001c00080e7016a114c3ec837706f6021c0798035031610fc0ab8119002500260008007021d001604c80e6800300141e981290001001600a8009000a00341bb800302be0c5403d801d005e03a411e8bcd0efe0554002811900720522006c00700060a1400b80150006001c142804e8013001c04180028003026400f8049000212d2003c003000e00341bb801b01aa00240078019213204941ed4019801e)) (q (ReplayFast.packedGroup 1 0x171c003802100160c540ae40038012000c04c801f08a5000e0018001000e02640058037050a10e2001c0090002001c04f80e70fb2114c05a836f001a) (ReplayFast.packedGroup 0 0x70002000c05780048007000400180650246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26677 : (runProg 6 (evenMask 217) (s26677,get4 s26677 0) p26677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4467 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,(R (R Z5343 u90 90) u107 107),Z928,Z928⟩,⟨Z1966,Z6836,Z1966,Z1966⟩,⟨(R Z3118 u122 122),(R Z7668 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2287 76),Z6967,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3471⟩,⟨⟨Z436,(R Z5062 u84 84),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z5732,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2634,Z7204,Z2634,Z2634⟩,Z3739⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6635 u40 40),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7474 u40 40) u80 80),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4594 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z5371 u90 90),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6867,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),Z7717,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z294,(R Z4941 u90 90),Z294,Z294⟩,⟨Z1222,(R Z5618 u107 107),Z1222,Z1222⟩,⟨(R (R Z2449 u107 107) u109 109),Z7031,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3528⟩,⟨⟨(R Z518 u12 12),(R Z5089 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1559,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1559,Z1559⟩,⟨Z2658,(R (R Z7252 u28 28) u40 40),Z2658,Z2658⟩,Z3801⟩,⟨⟨Z773,Z5220,Z773,Z773⟩,⟨Z1797,Z6731,Z1797,Z1797⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z7516,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5404 u90 90) u117 117),Z1076,Z1076⟩,⟨(R Z2081 u120 120),(R Z6886 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3355,(R (R Z7762 u28 28) u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z324 71),(R Z4987 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5648 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2501 u110 110),(R Z7079 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3611⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1634,(R Z5839 u117 117),Z1634,Z1634⟩,⟨Z2676,Z7309,Z2676,Z2676⟩,Z3854⟩,⟨⟨(R u65 Z849 65),Z5261,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1847 98),Z6767,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2948 57),Z7562,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4704,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,Z5457,Z1112,Z1112⟩,⟨Z2242,Z6918,Z2242,Z2242⟩,⟨Z3418,Z7827,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z366 71),(R Z5030 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R Z5694 u117 117),Z1379,Z1379⟩,⟨Z2567,(R Z7153 u40 40),Z2567,Z2567⟩,Z3661⟩,⟨⟨Z663,(R (R Z5165 u84 84) u109 109),Z663,Z663⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6001,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7406 u40 40) u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3879⟩,⟨⟨Z885,(R Z5294 u117 117),Z885,Z885⟩,⟨Z1897,Z6804,Z1897,Z1897⟩,⟨(R u57 Z3034 57),(R Z7595 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5352 u90 90),Z941,Z941⟩,⟨(R u7 Z1990 7),(R (R Z6843 u28 28) u40 40),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3123 u122 122),(R (R Z7692 u28 28) u40 40),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5587,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2318,Z6986,Z2318,Z2318⟩,Z3498⟩,⟨⟨(R Z461 u12 12),(R (R Z5069 u84 84) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5739 u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2643,Z7216,Z2643,Z2643⟩,Z3759⟩,⟨⟨(R u7 Z720 7),(R Z5197 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z6683 u40 40),Z1765,Z1765⟩,⟨(R u62 Z2792 62),(R Z7483 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4614 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R (R Z5384 u90 90) u107 107),Z983,Z983⟩,⟨Z2024,Z6872,Z2024,Z2024⟩,⟨Z3318,Z7727,Z3318,Z3318⟩⟩,⟨⟨Z298,(R Z4950 u90 90),Z298,Z298⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5626 u109 109),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7042,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3545⟩,⟨⟨Z531,(R Z5095 u84 84),Z531,Z531⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2662,Z7272,Z2662,Z2662⟩,Z3808⟩,⟨⟨(R Z780 u12 12),Z5241,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1816 u107 107),(R Z6743 u40 40),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z7520,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4668,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1088,(R (R Z5413 u90 90) u117 117),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6890,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3373,(R Z7777 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),Z4997,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5656,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7090 u40 40),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3617⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5132 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1643,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1643,Z1643⟩,⟨Z2680,Z7337,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u65 Z856 65),(R (R Z5267 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,Z6778,Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R Z7578 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4231⟩⟩,⟨⟨⟨Z141,(R Z4716 u117 117),Z141,Z141⟩,⟨Z1116,(R (R Z5473 u107 107) u109 109),Z1116,Z1116⟩,⟨Z2259,(R Z6939 u80 80),Z2259,Z2259⟩,⟨Z3427,(R Z7834 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z387,(R Z5038 u117 117),Z387,Z387⟩,⟨Z1386,(R Z5703 u117 117),Z1386,Z1386⟩,⟨(R Z2585 u34 34),Z7160,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3672⟩,⟨⟨(R Z676 u30 30),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1701 65),Z6095,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2725,(R (R Z7418 u40 40) u80 80),Z2725,Z2725⟩,(R Z4058 u90 90)⟩,⟨⟨Z909,Z5301,Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),Z6811,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7614,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4524 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5358 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R Z6847 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),(R Z7696 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z268,(R Z4928 u107 107),Z268,Z268⟩,⟨Z1182,(R (R Z5597 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u62 Z2358 62),(R Z6997 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3505⟩,⟨⟨(R u76 Z477 76),(R (R Z5075 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5748 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2647,Z7223,Z2647,Z2647⟩,Z3764⟩,⟨⟨(R u71 Z742 71),(R Z5202 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z6717,Z1771,Z1771⟩,⟨(R (R Z2821 u117 117) u120 120),Z7494,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z995 u28 28),(R (R Z5391 u90 90) u109 109),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2067,(R Z6877 u40 40),Z2067,Z2067⟩,⟨Z3324,(R Z7750 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z314 7),Z4959,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1245 57),Z5632,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2467,Z7050,Z2467,Z2467⟩,Z3563⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5821 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2666,(R Z7278 u40 40),Z2666,Z2666⟩,Z3827⟩,⟨⟨(R u1 Z814 1),(R (R Z5246 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6748,Z1827,Z1827⟩,⟨(R u57 Z2938 57),(R Z7529 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R (R Z5442 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z6895,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z3384,Z7785,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z336 7),Z5006,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5674 u107 107),Z1369,Z1369⟩,⟨(R u57 Z2515 57),Z7104,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨(R Z625 u29 29),(R (R Z5140 u84 84) u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1655 u80 80),(R (R Z5856 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2684 56),(R (R Z7357 u28 28) u40 40),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3866⟩,⟨⟨Z875,(R (R Z5281 u107 107) u117 117),Z875,Z875⟩,⟨(R u98 Z1857 98),(R (R Z6788 u40 40) u80 80),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7586,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4731 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1123,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1123,Z1123⟩,⟨(R u106 Z2279 106),Z6948,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3443,(R Z7843 u40 40),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5046 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5718 u107 107),Z1390,Z1390⟩,⟨(R u98 Z2602 98),(R Z7165 u40 40),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3722⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5178 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u98 Z1741 98),Z6407,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2741,(R Z7437 u80 80),Z2741,Z2741⟩,Z4099⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5312 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),Z6817,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7624 u40 40),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4539 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u87 87),(R (R Z5364 u90 90) u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7713 u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z288,(R Z4933 u117 117),Z288,Z288⟩,⟨(R u56 Z1195 56),Z5602,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2401,Z7020,Z2401,Z2401⟩,Z3519⟩,⟨⟨Z493,(R (R Z5081 u84 84) u90 90),Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2652,Z7244,Z2652,Z2652⟩,Z3783⟩,⟨⟨(R u71 Z749 71),Z5210,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z6724,Z1789,Z1789⟩,⟨Z2838,Z7501,Z2838,Z2838⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4642 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R Z5399 u90 90) u117 117),Z1046,Z1046⟩,⟨(R Z2077 u120 120),Z6882,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3335,(R Z7755 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z318 71),Z4980,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5641,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7065,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3570⟩,⟨⟨(R u76 Z586 76),(R Z5120 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z7287,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3832⟩,⟨⟨(R u65 Z840 65),(R Z5254 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1843 u40 40),(R Z6759 u40 40),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2943 57),(R Z7557 u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5449,Z1105,Z1105⟩,⟨Z2198,Z6899,Z2198,Z2198⟩,⟨Z3390,Z7792,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R Z5023 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R (R Z5683 u109 109) u117 117),Z1374,Z1374⟩,⟨(R u121 Z2542 121),(R Z7123 u40 40),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3649⟩,⟨⟨Z652,(R (R (R Z5147 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨Z1659,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2695,Z7393,Z2695,Z2695⟩,Z3875⟩,⟨⟨Z879,(R (R Z5288 u109 109) u117 117),Z879,Z879⟩,⟨Z1863,Z6795,Z1863,Z1863⟩,⟨(R u57 Z3021 57),(R Z7591 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4906 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,Z5488,Z1127,Z1127⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6955,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3451,(R Z7848 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5056 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R Z5726 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2619,Z7170,Z2619,Z2619⟩,Z3733⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5183 u84 84) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u98 Z1750 98),(R Z6515 u40 40),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u62 Z2777 62),(R Z7454 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4116⟩,⟨⟨Z919,(R Z5321 u90 90),Z919,Z919⟩,⟨(R u98 Z1956 98),Z6826,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z3114,Z7628,Z3114,Z3114⟩,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4478 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z935,(R Z5346 u90 90),Z935,Z935⟩,⟨(R u98 Z1969 98),Z6837,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z3119 u122 122),Z7669,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2288 76),(R Z6972 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3472⟩,⟨⟨Z440,(R (R Z5064 u84 84) u107 107),Z440,Z440⟩,⟨(R u93 Z1476 93),(R Z5734 u117 117),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2635,Z7208,Z2635,Z2635⟩,Z3741⟩,⟨⟨(R u7 Z714 7),(R Z5193 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6673 u40 40),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7479 u40 40) u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4598 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R (R (R Z5372 u63 63) u90 90) u127 127),Z977,Z977⟩,⟨(R u71 Z2021 71),Z6868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R Z7718 u40 40),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z295,(R (R Z4943 u90 90) u107 107),Z295,Z295⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5619 u107 107),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z7038 u80 80),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3530⟩,⟨⟨Z519,(R Z5090 u84 84),Z519,Z519⟩,⟨(R Z1574 u29 29),(R (R Z5803 u107 107) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2659,(R Z7253 u28 28),Z2659,Z2659⟩,Z3803⟩,⟨⟨Z774,(R (R Z5221 u63 63) u127 127),Z774,Z774⟩,⟨(R Z1813 u107 107),(R Z6733 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7517 u40 40),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4658 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨(R Z2082 u120 120),Z6887,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3357,(R Z7763 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z326 71),Z4991,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5652 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z7080 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3613⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5127 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1637,(R (R Z5842 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u56 Z2677 56),Z7316,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3858⟩,⟨⟨(R u65 Z851 65),Z5262,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1848 98),Z6768,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2955 121),Z7566,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5458,Z1113,Z1113⟩,⟨Z2247,Z6925,Z2247,Z2247⟩,⟨Z3422,Z7828,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5032 u109 109) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,Z5696,Z1381,Z1381⟩,⟨(R Z2581 u34 34),Z7155,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3663⟩,⟨⟨Z665,(R (R Z5167 u84 84) u109 109),Z665,Z665⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6011 u40 40),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7408 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩,⟨⟨Z887,(R (R Z5297 u63 63) u127 127),Z887,Z887⟩,⟨(R Z1919 u109 109),Z6806,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3046 121),(R Z7596 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4508,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5354 u90 90) u107 107),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z6844 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4921 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5589 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2320,Z6988,Z2320,Z2320⟩,Z3500⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5071 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5741,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2644,(R Z7217 u28 28),Z2644,Z2644⟩,Z3760⟩,⟨⟨(R u7 Z722 7),(R (R Z5199 u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,Z6713,Z1767,Z1767⟩,⟨(R u126 Z2815 126),(R Z7484 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4129 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4616 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R (R Z5388 u90 90) u107 107),Z986,Z986⟩,⟨Z2057,(R Z6874 u40 40),Z2057,Z2057⟩,⟨Z3319,Z7728,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5628 u109 109) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2454,Z7046,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R Z545 u107 107),(R Z5096 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1582 93),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2663,(R Z7273 u40 40),Z2663,Z2663⟩,Z3818⟩,⟨⟨Z782,Z5242,Z782,Z782⟩,⟨(R Z1817 u107 107),Z6745,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7524 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4670 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1089,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1089,Z1089⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6891 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3375,Z7778,Z3375,Z3375⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5001 u63 63) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1364 u28 28),Z5658,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,Z7096,Z2507,Z2507⟩,Z3618⟩,⟨⟨Z599,(R Z5133 u84 84),Z599,Z599⟩,⟨Z1650,(R (R Z5852 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2681,Z7346,Z2681,Z2681⟩,Z3862⟩,⟨⟨Z859,(R (R Z5277 u107 107) u109 109),Z859,Z859⟩,⟨Z1854,(R Z6780 u80 80),Z1854,Z1854⟩,⟨(R u121 Z2962 121),Z7581,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z157,(R (R (R Z4718 u63 63) u117 117) u127 127),Z157,Z157⟩,⟨Z1118,(R Z5474 u107 107),Z1118,Z1118⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6940 u80 80),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3428,(R Z7835 u40 40),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5041 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1387,Z1387⟩,⟨(R Z2586 u34 34),Z7161,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3675⟩,⟨⟨(R Z677 u30 30),(R Z5172 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1703 65),(R Z6151 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R Z7419 u80 80),Z2732,Z2732⟩,Z4062⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5302 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6812,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3071,Z7615,Z3071,Z3071⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5359 u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1997 7),Z6849,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),Z7698,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z269,(R Z4929 u109 109),Z269,Z269⟩,⟨Z1187,(R Z5599 u107 107),Z1187,Z1187⟩,⟨(R u62 Z2362 62),Z7003,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3509⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z5076 u84 84) u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2648,Z7241,Z2648,Z2648⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R (R Z5204 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,Z6718,Z1773,Z1773⟩,⟨Z2825,(R Z7496 u40 40),Z2825,Z2825⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4628 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u28 28),(R (R Z5395 u90 90) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2069,Z6878,Z2069,Z2069⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z315 7),Z4960,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5634 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2475 u40 40) u64 64),Z7051,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3564⟩,⟨⟨(R u76 Z580 76),(R Z5115 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1606,(R (R (R Z5822 u63 63) u109 109) u127 127),Z1606,Z1606⟩,⟨(R u56 Z2667 56),(R Z7283 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3828⟩,⟨⟨(R u1 Z817 1),Z5247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨(R u57 Z2939 57),(R Z7547 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4679 u117 117),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1102 u30 30),Z5443,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6896 u40 40),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3385,(R Z7787 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z337 7),(R Z5008 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5676 u107 107) u117 117),Z1370,Z1370⟩,⟨(R u57 Z2518 57),Z7105,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R u93 Z628 93),(R Z5141 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1656 u80 80),(R Z5858 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2685 56),(R Z7378 u40 40),(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3868⟩,⟨⟨Z876,(R Z5283 u107 107),Z876,Z876⟩,⟨(R u98 Z1860 98),(R Z6791 u80 80),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7587,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4732 u63 63) u127 127),Z164,Z164⟩,⟨Z1124,(R Z5481 u109 109),Z1124,Z1124⟩,⟨(R u106 Z2280 106),(R Z6949 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3445,(R Z7844 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),(R Z5047 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5721 u107 107) u117 117),Z1391,Z1391⟩,⟨(R u98 Z2605 98),(R Z7166 u40 40),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3725⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5179 u84 84) u117 117),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z6431 u40 40),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2744,(R (R Z7439 u40 40) u80 80),Z2744,Z2744⟩,Z4100⟩,⟨⟨(R Z915 u90 90),(R Z5315 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1949 u34 34),Z6818,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7625 u40 40),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4540 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5365 u90 90) u109 109),Z971,Z971⟩,⟨(R u71 Z2013 71),(R Z6864 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),Z7714,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z290,(R (R Z4936 u63 63) u127 127),Z290,Z290⟩,⟨(R u56 Z1197 56),(R Z5604 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2402,Z7023,Z2402,Z2402⟩,Z3521⟩,⟨⟨Z512,(R (R Z5082 u84 84) u90 90),Z512,Z512⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2655,Z7245,Z2655,Z2655⟩,Z3784⟩,⟨⟨(R u71 Z751 71),Z5215,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z6725,Z1790,Z1790⟩,⟨(R Z2851 u63 63),(R Z7512 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4644 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),(R Z5401 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2078,Z6883,Z2078,Z2078⟩,⟨Z3351,(R (R Z7759 u28 28) u40 40),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4982 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5642 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2485,Z7066,Z2485,Z2485⟩,Z3572⟩,⟨⟨(R u76 Z588 76),(R Z5121 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5833 u109 109) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2672 56),Z7288,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R (R Z5257 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1844 u34 34) u40 40),Z6760,(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨(R u57 Z2944 57),(R Z7558 u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4194⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4690 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R Z5450 u117 117),Z1106,Z1106⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,⟨Z3412,(R Z7823 u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5025 u107 107) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1375,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1375,Z1375⟩,⟨(R u121 Z2547 121),Z7126,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3651⟩,⟨⟨Z653,(R (R Z5158 u84 84) u107 107),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5868 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2700,(R Z7400 u80 80),Z2700,Z2700⟩,Z3876⟩,⟨⟨Z880,(R Z5290 u109 109),Z880,Z880⟩,⟨Z1869,(R Z6796 u28 28),Z1869,Z1869⟩,⟨(R u57 Z3022 57),(R (R Z7592 u28 28) u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4910 u84 84),Z194,Z194⟩,⟨Z1128,(R Z5490 u117 117),Z1128,Z1128⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6961 u28 28),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3458,Z7849,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5057 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5728 u109 109) u117 117),Z1427,Z1427⟩,⟨Z2620,(R Z7195 u80 80),Z2620,Z2620⟩,Z3735⟩,⟨⟨Z705,(R Z5185 u84 84),Z705,Z705⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6527,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u62 Z2780 62),(R (R Z7469 u40 40) u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z922,(R Z5325 u90 90),Z922,Z922⟩,⟨(R u98 Z1957 98),(R Z6829 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3115,Z7636,Z3115,Z3115⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4483 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R Z5350 u90 90),Z938,Z938⟩,⟨(R Z1974 u110 110),Z6838,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3120 u122 122),(R Z7690 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4917 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3489⟩,⟨⟨Z446,(R Z5066 u84 84),Z446,Z446⟩,⟨(R u93 Z1481 93),Z5736,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2640,(R Z7210 u40 40),Z2640,Z2640⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R Z5195 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6675 u40 40),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u62 Z2789 62),(R (R Z7481 u40 40) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4600 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R (R (R Z5382 u90 90) u107 107) u109 109),Z980,Z980⟩,⟨(R u71 Z2022 71),(R Z6869 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7723 u40 40),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z296,(R Z4945 u90 90),Z296,Z296⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7039,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R u76 Z522 76),(R Z5091 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1578 u63 63),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2660,(R Z7254 u28 28),Z2660,Z2660⟩,Z3805⟩,⟨⟨Z778,(R Z5238 u107 107),Z778,Z778⟩,⟨Z1814,Z6735,Z1814,Z1814⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7518,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4660 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,⟨Z3359,(R Z7764 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z327 71),(R Z4994 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1355,(R Z5654 u107 107),Z1355,Z1355⟩,⟨(R (R Z2503 u80 80) u110 110),Z7082,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3615⟩,⟨⟨(R u76 Z596 76),(R (R Z5129 u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1639,(R (R Z5846 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u56 Z2678 56),(R Z7322 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5264 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,Z6772,Z1849,Z1849⟩,⟨(R u121 Z2956 121),(R Z7568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5460 u117 117),Z1114,Z1114⟩,⟨Z2248,Z6926,Z2248,Z2248⟩,⟨Z3424,Z7832,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R (R Z5697 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2582,Z7156,Z2582,Z2582⟩,Z3665⟩,⟨⟨Z667,(R (R (R Z5168 u84 84) u109 109) u117 117),Z667,Z667⟩,⟨(R u65 Z1698 65),Z6029,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7413 u28 28) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3939 u107 107)⟩,⟨⟨Z888,Z5298,Z888,Z888⟩,⟨(R Z1920 u117 117),Z6807,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3048 121),Z7601,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4510 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,(R (R Z5355 u90 90) u109 109),Z943,Z943⟩,⟨(R u7 Z1993 7),(R Z6845 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z247,Z4922,Z247,Z247⟩,⟨(R u7 Z1148 7),Z5591,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),Z6990,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3501⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5742 u63 63) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2645,Z7220,Z2645,Z2645⟩,Z3762⟩,⟨⟨(R u7 Z723 7),(R (R Z5200 u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z6714,Z1768,Z1768⟩,⟨(R u126 Z2816 126),Z7490,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z989,Z989⟩,⟨Z2058,(R Z6875 u40 40),Z2058,Z2058⟩,⟨Z3321,(R (R Z7736 u28 28) u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z306 7),Z4955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R Z5630 u109 109),Z1235,Z1235⟩,⟨Z2458,(R Z7048 u40 40),Z2458,Z2458⟩,Z3548⟩,⟨⟨(R u76 Z574 76),(R (R Z5098 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1585,(R Z5817 u109 109),Z1585,Z1585⟩,⟨Z2664,Z7274,Z2664,Z2664⟩,Z3823⟩,⟨⟨(R Z783 u12 12),(R Z5243 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,Z6746,Z1818,Z1818⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z7526 u28 28) u40 40),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4671 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6892,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3378,Z7779,Z3378,Z3378⟩⟩,⟨⟨Z334,(R Z5003 u107 107),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5659 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R Z620 u29 29),(R Z5136 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1653 u80 80),(R Z5853 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2682,Z7349,Z2682,Z2682⟩,Z3863⟩,⟨⟨Z864,(R Z5278 u107 107),Z864,Z864⟩,⟨(R u98 Z1855 98),(R Z6782 u80 80),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2963 121),(R Z7583 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4248⟩⟩,⟨⟨⟨Z160,(R (R (R Z4719 u63 63) u117 117) u127 127),Z160,Z160⟩,⟨Z1119,(R Z5475 u107 107),Z1119,Z1119⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6941 u40 40) u80 80),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3430,Z7837,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),(R Z5043 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5707 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u98 Z2589 98),(R Z7163 u40 40),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3677⟩,⟨⟨Z683,(R (R Z5174 u84 84) u117 117),Z683,Z683⟩,⟨(R u65 Z1704 65),Z6357,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z7427 u80 80),Z2735,Z2735⟩,(R Z4092 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5308 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1924,(R Z6813 u40 40),Z1924,Z1924⟩,⟨(R Z3092 u64 64),Z7616,(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5361 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6851 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7700 u40 40),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z270,Z4930,Z270,Z270⟩,⟨(R u56 Z1191 56),(R Z5600 u109 109),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u62 Z2364 62),Z7007,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3512⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5077 u84 84) u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5752 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2649,Z7242,Z2649,Z2649⟩,Z3778⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨(R u56 Z2826 56),Z7497,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4635 u109 109) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1023,Z1023⟩,⟨Z2071,Z6879,Z2071,Z2071⟩,⟨Z3328,(R Z7752 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4965 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7054,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3566⟩,⟨⟨(R u76 Z581 76),(R (R Z5118 u84 84) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1614,(R (R Z5824 u109 109) u117 117),Z1614,Z1614⟩,⟨Z2669,(R Z7284 u40 40),Z2669,Z2669⟩,Z3829⟩,⟨⟨(R u1 Z823 1),(R Z5249 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6757,Z1838,Z1838⟩,⟨(R u57 Z2941 57),Z7548,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4680 u117 117),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1103,(R Z5445 u107 107),Z1103,Z1103⟩,⟨Z2194,Z6897,Z2194,Z2194⟩,⟨Z3386,(R Z7789 u40 40),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5011 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z7112,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u93 Z631 93),(R Z5142 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1657 u80 80),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2686,(R Z7389 u40 40),Z2686,Z2686⟩,Z3873⟩,⟨⟨Z877,(R (R (R Z5284 u63 63) u107 107) u127 127),Z877,Z877⟩,⟨Z1861,Z6793,Z1861,Z1861⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4904 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1125,(R (R Z5484 u109 109) u117 117),Z1125,Z1125⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6953,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3446,(R Z7845 u40 40),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5050 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R Z2608 u122 122),Z7167,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3729⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5181 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z6475 u40 40),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z2772,(R Z7440 u80 80),Z2772,Z2772⟩,Z4102⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5316 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1950 u34 34) u40 40),Z6822,(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨Z3104,(R Z7626 u40 40),Z3104,Z3104⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4551 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5366 u90 90),Z973,Z973⟩,⟨(R u71 Z2016 71),Z6865,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7715,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z292,(R Z4937 u90 90),Z292,Z292⟩,⟨(R u56 Z1200 56),Z5606,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2425 u63 63),(R Z7028 u40 40),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3524⟩,⟨⟨(R Z514 u12 12),(R (R Z5086 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5796 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2656,Z7246,Z2656,Z2656⟩,Z3786⟩,⟨⟨Z761,Z5216,Z761,Z761⟩,⟨Z1791,(R Z6726 u40 40),Z1791,Z1791⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7513,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4645 u63 63) u109 109) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1054 93),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2079 u120 120),Z6884,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3352,(R (R Z7760 u28 28) u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R Z4983 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5643 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2488,(R Z7068 u80 80),Z2488,Z2488⟩,Z3609⟩,⟨⟨(R u76 Z592 76),(R (R Z5123 u84 84) u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2673 56),(R Z7293 u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R Z5259 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1845 98),Z6761,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2946 57),(R Z7559 u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R Z5453 u63 63) u127 127),Z1107,Z1107⟩,⟨Z2210,(R Z6912 u40 40),Z2210,Z2210⟩,⟨Z3413,(R Z7824 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R Z5689 u117 117),Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R (R Z7132 u28 28) u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3653⟩,⟨⟨Z654,(R (R Z5159 u84 84) u107 107),Z654,Z654⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2706,(R Z7404 u80 80),Z2706,Z2706⟩,Z3877⟩,⟨⟨Z881,(R (R (R Z5291 u63 63) u109 109) u127 127),Z881,Z881⟩,⟨Z1879,Z6799,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z7593 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2285,Z6965,Z2285,Z2285⟩,⟨Z3469,Z7851,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),(R Z5058 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R Z5730 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2623,(R (R Z7197 u40 40) u80 80),Z2623,Z2623⟩,Z3737⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z6549 u28 28) u40 40),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u62 Z2781 62),(R Z7470 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z924,(R (R (R Z5326 u63 63) u90 90) u127 127),Z924,Z924⟩,⟨(R u98 Z1962 98),Z6832,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3116,Z7639,Z3116,Z3116⟩,Z4464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4498 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R (R (R Z5351 u63 63) u90 90) u127 127),Z940,Z940⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨(R Z3121 u122 122),(R Z7691 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2316,Z6985,Z2316,Z2316⟩,Z3495⟩,⟨⟨Z457,(R Z5067 u84 84),Z457,Z457⟩,⟨(R u93 Z1487 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2642,Z7211,Z2642,Z2642⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z5196 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1761 98),(R Z6677 u40 40),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u62 Z2790 62),(R (R Z7482 u40 40) u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4602 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5383 u90 90) u107 107),Z982,Z982⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z7725 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z297,(R Z4946 u90 90),Z297,Z297⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5625 u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7040,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3534⟩,⟨⟨(R u76 Z525 76),(R (R Z5093 u84 84) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2661,Z7263,Z2661,Z2661⟩,Z3806⟩,⟨⟨(R Z779 u12 12),Z5240,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1815 u107 107),Z6742,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2885 56),Z7519,(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6889,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),Z4995,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5655 u109 109),Z1358,Z1358⟩,⟨(R (R Z2504 u80 80) u110 110),Z7084,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3616⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5131 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1641,(R Z5848 u117 117),Z1641,Z1641⟩,⟨(R u56 Z2679 56),Z7328,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3860⟩,⟨⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,Z6777,Z1850,Z1850⟩,⟨(R u121 Z2957 121),(R Z7573 u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4223 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4708 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R Z5463 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2250,(R Z6932 u80 80),Z2250,Z2250⟩,⟨Z3425,(R Z7833 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R Z386 u80 80),Z5036,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1385,(R (R Z5701 u63 63) u127 127),Z1385,Z1385⟩,⟨(R Z2584 u34 34),(R Z7158 u40 40),(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3666⟩,⟨⟨Z670,(R (R Z5170 u84 84) u109 109),Z670,Z670⟩,⟨(R u65 Z1700 65),Z6031,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7416 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4050 u84 84)⟩,⟨⟨Z897,(R Z5299 u117 117),Z897,Z897⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6808 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z3059 121),(R Z7613 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4511 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R Z5356 u90 90),Z958,Z958⟩,⟨(R u7 Z1995 7),(R Z6846 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R Z7695 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z267,Z4926,Z267,Z267⟩,⟨(R u7 Z1149 7),Z5592,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2356 62),(R (R Z6996 u28 28) u40 40),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3503⟩,⟨⟨(R u106 Z473 106),(R (R Z5073 u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5746 u63 63) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2646,(R Z7222 u40 40),Z2646,Z2646⟩,Z3763⟩,⟨⟨(R u7 Z725 7),(R Z5201 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z6716 u80 80),Z1770,Z1770⟩,⟨(R u126 Z2818 126),(R Z7491 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),(R (R Z5390 u90 90) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2061,(R Z6876 u40 40),Z2061,Z2061⟩,⟨Z3322,(R (R Z7749 u28 28) u40 40),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z308 7),(R Z4957 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2461,Z7049,Z2461,Z2461⟩,Z3550⟩,⟨⟨(R u76 Z575 76),(R Z5100 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1591 93),(R (R Z5819 u109 109) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2665,Z7276,Z2665,Z2665⟩,Z3826⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨Z1826,Z6747,Z1826,Z1826⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z7527 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4672 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1100 u30 30),(R Z5439 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6894,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3382,Z7780,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1368,(R (R Z5662 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u57 Z2512 57),(R Z7102 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨Z621,(R (R (R Z5137 u63 63) u84 84) u127 127),Z621,Z621⟩,⟨Z1654,Z5855,Z1654,Z1654⟩,⟨(R u56 Z2683 56),Z7351,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3864⟩,⟨⟨Z866,(R Z5279 u107 107),Z866,Z866⟩,⟨(R u98 Z1856 98),(R Z6786 u80 80),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7584,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4730 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,(R (R Z5477 u107 107) u117 117),Z1121,Z1121⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6942 u80 80),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3441,Z7838,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5717 u107 107) u109 109),Z1389,Z1389⟩,⟨(R u98 Z2598 98),(R Z7164 u40 40),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3716⟩,⟨⟨Z695,(R (R (R Z5177 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R u106 (R u98 Z1740 98) 106),Z6359,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨Z2740,(R Z7428 u80 80),Z2740,Z2740⟩,Z4098⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1945 u34 34) u40 40),Z6816,(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7623 u40 40),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2010 71),Z6854,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),Z7703,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z287,Z4931,Z287,Z287⟩,⟨Z1193,Z5601,Z1193,Z1193⟩,⟨(R u62 Z2368 62),(R Z7017 u40 40),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3517⟩,⟨⟨(R u106 Z484 106),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5790 u107 107) u109 109),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2651,(R Z7243 u40 40),Z2651,Z2651⟩,Z3780⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨(R u56 Z2831 56),Z7499,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4636 u109 109) u117 117),Z35,Z35⟩,⟨(R Z1044 u29 29),(R Z5397 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2074,Z6881,Z2074,Z2074⟩,⟨Z3333,(R (R Z7754 u28 28) u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z317 7),Z4979,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R Z5639 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7063 u40 40),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3568⟩,⟨⟨(R u76 Z582 76),(R (R Z5119 u84 84) u109 109),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z7285 u40 40),Z2670,Z2670⟩,Z3830⟩,⟨⟨(R u1 Z825 1),Z5253,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1839 u34 34) u40 40),Z6758,(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨(R u57 Z2942 57),Z7550,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,Z4686,Z88,Z88⟩,⟨Z1104,Z5447,Z1104,Z1104⟩,⟨Z2196,Z6898,Z2196,Z2196⟩,⟨Z3388,Z7791,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5021 u107 107) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R Z5680 u109 109),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z7122,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3647⟩,⟨⟨(R Z647 u109 109),(R (R Z5144 u84 84) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1658 u80 80),(R (R Z5862 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2694,Z7392,Z2694,Z2694⟩,Z3874⟩,⟨⟨Z878,(R Z5285 u109 109),Z878,Z878⟩,⟨Z1862,Z6794,Z1862,Z1862⟩,⟨(R u57 Z3020 57),(R Z7590 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4905 u84 84) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1126,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1126,Z1126⟩,⟨(R u106 Z2282 106),(R Z6954 u40 40),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3447,(R Z7846 u40 40),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5725 u109 109),Z1393,Z1393⟩,⟨Z2613,Z7168,Z2613,Z2613⟩,Z3730⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6495 u28 28),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z7446 u28 28) u80 80),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z4104⟩,⟨⟨Z917,(R Z5320 u90 90),Z917,Z917⟩,⟨(R u98 Z1951 98),Z6823,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3106,Z7627,Z3106,Z3106⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4591 u107 107) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R (R Z5369 u90 90) u117 117),Z974,Z974⟩,⟨(R u71 Z2018 71),Z6866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),Z7716,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z293,(R Z4940 u90 90),Z293,Z293⟩,⟨Z1203,(R (R Z5607 u63 63) u127 127),Z1203,Z1203⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z7029 u40 40),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3527⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R (R Z5798 u107 107) u117 117),Z1553,Z1553⟩,⟨Z2657,Z7247,Z2657,Z2657⟩,Z3789⟩,⟨⟨Z762,(R Z5218 u117 117),Z762,Z762⟩,⟨Z1792,Z6728,Z1792,Z1792⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7515,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4159 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5403 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2080 u120 120),Z6885,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3353,(R (R Z7761 u28 28) u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z322 71),Z4985,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5646 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2497,(R (R Z7077 u40 40) u80 80),Z2497,Z2497⟩,Z3610⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5125 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1633,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1633,Z1633⟩,⟨Z2675,(R Z7300 u80 80),Z2675,Z2675⟩,Z3837⟩,⟨⟨(R u65 Z847 65),(R Z5260 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1846 98),Z6762,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2947 57),Z7561,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4202⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R Z5456 u109 109),Z1109,Z1109⟩,⟨Z2213,Z6913,Z2213,Z2213⟩,⟨Z3415,(R Z7825 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z364 71),(R Z5029 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1377,(R (R Z5692 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2560,Z7143,Z2560,Z2560⟩,Z3656⟩,⟨⟨Z657,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z657,Z657⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5977,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2713 u120 120),(R Z7405 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3878⟩,⟨⟨Z882,Z5292,Z882,Z882⟩,⟨Z1893,(R Z6801 u40 40),Z1893,Z1893⟩,⟨(R u57 Z3033 57),(R Z7594 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4913 u84 84) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2286 76),(R Z6966 u40 40),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3470⟩,⟨⟨(R u65 Z431 65),(R Z5060 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2632,(R Z7198 u80 80),Z2632,Z2632⟩,Z3738⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1754 98),(R (R Z6551 u28 28) u40 40),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7472 u80 80),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4122 u84 84)⟩,⟨⟨Z926,(R Z5340 u90 90),Z926,Z926⟩,⟨(R u98 Z1963 98),(R Z6834 u40 40),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3117,Z7641,Z3117,Z3117⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26677 ok26677)
