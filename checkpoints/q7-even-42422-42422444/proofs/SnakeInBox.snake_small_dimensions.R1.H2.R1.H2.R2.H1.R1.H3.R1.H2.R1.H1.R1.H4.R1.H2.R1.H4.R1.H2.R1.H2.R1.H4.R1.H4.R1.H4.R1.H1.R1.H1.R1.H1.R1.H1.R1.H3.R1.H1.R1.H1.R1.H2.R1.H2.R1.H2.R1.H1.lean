import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116557561364504) (lf 7453250294686092181516) (lf 57349)) (node (lf 26940786663433) (lf 85769021128732) (lf 1071978764487688286) (lf 26940786663433)) (node (lf 12249124504285601103884) (lf 864791192469504054) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007219) (lf 1130511268676403222) (lf 2007219) (lf 2007219))) (node (node (lf 79791760605869319544422404) (lf 15435874315) (lf 7305649325995941199894) (lf 79791760605869319544422404)) (node (lf 12819226795) (lf 109958276907048) (lf 12819226795) (lf 12819226795)) (node (lf 5973286937) (lf 126450951569466) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 1130534359763107882) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 123154631475296) (lf 828759099465662500) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 7822320301741961707564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14966964382) (lf 123152416637004) (lf 14966964382) (lf 14966964382)) (node (lf 3309867) (lf 1130534363252768862) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 109959619084312) (lf 999892582744703018) (lf 4228112407)) (node (lf 125908377182403) (lf 116561655005256) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 134702523547656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 7969759126551875895304) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597573) (lf 94560953106439) (lf 8191327223218675843084) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 900814488306286632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714439) (lf 1008906378532306998) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 1130514567479771162) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 1035927978913873974) (lf 7453277321781414592534) (lf 1155085)) (node (lf 11879702701) (lf 116556688949288) (lf 11879702701) (lf 11879702701)) (node (lf 123159866671304) (lf 8265096213702441074752) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178761) (lf 134703329247300) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 85769020735512) (lf 8191264186018032074788) (lf 3691192343)) (node (lf 106115691372703) (lf 1035922479141044268) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 1008922873220038740) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 7010429355525432049672) (lf 3522875) (lf 3522875))) (node (node (lf 12886196380) (lf 8456585240) (lf 882809992917844030) (lf 12886196380)) (node (lf 927851487757353094) (lf 14227816532) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030211084331) (lf 1130485979237498892) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 8191210127429340741640) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 123154362794024) (lf 6494001592850987663380) (lf 4630585349)) (node (lf 97318390292645) (lf 15033172008) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 954868679756480570) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 1130534359360454692) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385055) (lf 9329164346) (lf 8781541974282720559126) (lf 385055)) (node (lf 11437512784544503578662) (lf 136347898544168) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 8265096218100487585864) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 1130522266477199422) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 475160) (lf 999900283486847014) (lf 1269787)) (node (lf 12953575601) (lf 1116987274044571692) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 8486529217773582450784) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 7969669054559328321544) (lf 3260743) (lf 3260743))) (node (node (lf 15235080355) (lf 105563585773596) (lf 111063023288394) (lf 15235080355)) (node (lf 99135754527523827993837576) (lf 136354475212896) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315497005) (lf 1130514566540247052) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 999873891047030792) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 12214951990) (lf 7969876226739257507860) (lf 73735)) (node (lf 1433647) (lf 126450682773544) (lf 1433647) (lf 1433647)) (node (lf 6376022087) (lf 123151745384506) (lf 6376022087) (lf 6376022087)) (node (lf 893021) (lf 137999850209318) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 123154631229530) (lf 8191210137324945391642) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 819749696221659180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338139) (lf 9150620998433449492552) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 1130525565549002822) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069837) (lf 100064014286872) (lf 792726999885283370) (lf 51129237069837)) (node (lf 13624729795) (lf 15301640250) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 137999045009434) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8191093033839028895752) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642884) (lf 900805692213379100) (lf 999906876395864132) (lf 125355869642884)) (node (lf 50032947060803) (lf 100061598400566) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040960177) (lf 134702523645972) (lf 16040960177) (lf 16040960177)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548869) (lf 9329164312) (lf 7969786150348663422988) (lf 548869)) (node (lf 57727649128485) (lf 8265096193911231774748) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 9150485880549023481910) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1130525562327777302) (lf 2023603) (lf 2023603))) (node (node (lf 109960357789828) (lf 16644104312) (lf 6494001593950499291158) (lf 109960357789828)) (node (lf 16040583343) (lf 123151745384488) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 8456585274) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 1103489672657010736) (lf 3162371) (lf 3162371))) (node (node (lf 83418980732527781374738436) (lf 125353654730852) (lf 7969786163542802956324) (lf 83418980732527781374738436)) (node (lf 105565801250972) (lf 9150485875051465343020) (lf 105565801250972) (lf 105565801250972)) (node (lf 1585320401457348696) (lf 125351439925324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 6051162634893771505672) (lf 3522861) (lf 3522861))) (node (node (lf 1302679) (lf 1117009263874179096) (lf 101166881767472) (lf 1302679)) (node (lf 125908377182341) (lf 126457259802696) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 1103489669972656136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539297) (lf 7305703361494888349704) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597575) (lf 327687) (lf 6124994653782087483412) (lf 1597575)) (node (lf 94569476931722) (lf 1026915279751708712) (lf 94569476931722) (lf 94569476931722)) (node (lf 1843407) (lf 100064014581814) (lf 1843407) (lf 1843407)) (node (lf 991351) (lf 1130534358689366042) (lf 991351) (lf 991351))) (node (node (lf 81000833945388945089052676) (lf 9328754746) (lf 909828289865531414) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454554312) (lf 1026926276613275712) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293449) (lf 134704671424600) (lf 3293449) (lf 3293449))) (node (node (lf 86871553228934) (lf 100059182333976) (lf 828755801064947750) (lf 86871553228934)) (node (lf 105565935485086) (lf 8412724198492798189612) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 1117009264277127252) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 8191020976244990836744) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 85767007567900) (lf 999903583229689918) (lf 1335331)) (node (lf 1035941177349128326) (lf 14227947604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1130493675819008012) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 8191237149027105013768) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 747678908983590932) (lf 9463472261)) (node (lf 130303739125901) (lf 16643981352) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 1035933474257109050) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 134702523793446) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 8781559988681230073878) (lf 1302667)) (node (lf 101717107957911) (lf 109962706092076) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869853) (lf 9150539933640156676168) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 138001460822078) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 14227767320) (lf 7969876236634862157862) (lf 50031738740763)) (node (lf 12953526449) (lf 116560447045686) (lf 12953526449) (lf 12953526449)) (node (lf 1099004218327990436) (lf 1117015861346893920) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490121) (lf 828747002958528520) (lf 3490121) (lf 3490121))) (node (node (lf 1351717) (lf 10469720092) (lf 1071975470918910040) (lf 1351717)) (node (lf 110514274869385) (lf 136354743648356) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 134699570495500) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 6124985642184786214924) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 12886040640) (lf 909808495569223700) (lf 1122439)) (node (lf 7449485359) (lf 105558217064488) (lf 7449485359) (lf 7449485359)) (node (lf 7986733079) (lf 136347495530554) (lf 7986733079) (lf 7986733079)) (node (lf 2056381) (lf 1130500274902138922) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 7114276875) (lf 972862188887408666) (lf 1812127763)) (node (lf 12886417590) (lf 94564040261676) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701903) (lf 116554273030220) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 1130522267282505802) (lf 3211559) (lf 3211559))) (node (node (lf 14832345243) (lf 7114014744) (lf 972878685991010346) (lf 14832345243)) (node (lf 15235375299) (lf 1032250) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 138002266234954) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 828753600028393480) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952419553286) (lf 864776898818342940) (lf 8781560015069509140550) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 100062672142390) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 1130514567077117972) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 7453160222693544607756) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 972878683977744396) (lf 286739)) (node (lf 10920940892388331929608) (lf 1008892086894460956) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1695947) (lf 1026920777310109750) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 1130493676758532122) (lf 1859795) (lf 1859795))) (node (node (lf 106507) (lf 1032203) (lf 747680008495218710) (lf 106507)) (node (lf 26941055115281) (lf 136347495530536) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769417) (lf 8412616123096857378880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1103500667773452336) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 126452897923174) (lf 909828290805055524) (lf 85771907383428)) (node (lf 69823350956087) (lf 1008900880974053420) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321433) (lf 136347495776332) (lf 15101321433) (lf 15101321433)) (node (lf 3309873) (lf 7305541231908302716936) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 8456454168) (lf 7969876242132420296752) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 14227767372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500738601) (lf 1130514566271811592) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457381) (lf 855785093397463048) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 100064618266664) (lf 7453160227091591118868) (lf 1335443)) (node (lf 26941055131661) (lf 94566456066088) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1008906380545622070) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 134702523777060) (lf 8523800631) (lf 8523800631))) (node (node (lf 85771370446980) (lf 123154631229498) (lf 7969849206241004863510) (lf 85771370446980)) (node (lf 1499191) (lf 1035953265466703912) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 954873077803089992) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 16443179112) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 6040125464) (lf 7969786164642314584102) (lf 13745439023113)) (node (lf 175926223028272) (lf 1026915280154820652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1117015860944044122) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 6124994647185017716744) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 85770363011100) (lf 972885284000301124) (lf 3422904355)) (node (lf 40136939708425) (lf 15301640282) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 1103478675124649996) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 8191246156226359771144) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 94561892663303) (lf 792714905257377812) (lf 10000375941)) (node (lf 103915460010125) (lf 100060658843688) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 109956263641146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905573990584) (lf 1130511269750145062) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433735) (lf 125351037075467) (lf 999881587628425238) (lf 1433735)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 109959619231816) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1103500669115629636) (lf 3424537) (lf 3424537))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 891803992664358950) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 12214681654) (lf 5033730115) (lf 5033730115)) (node (lf 57731273482279) (lf 1117018059967381604) (lf 57731273482279) (lf 57731273482279)) (node (lf 3260747) (lf 693629116385280008) (lf 3260747) (lf 3260747))) (node (node (lf 10773348923200854310916) (lf 10469851164) (lf 7453376422963449479230) (lf 10773348923200854310916)) (node (lf 14564270277) (lf 15436071014) (lf 14564270277) (lf 14564270277)) (node (lf 13503516619794991923246) (lf 1130485979774369812) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375485) (lf 7010429357724455305228) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 6272586621870053474326) (lf 1122313)) (node (lf 4228243495) (lf 1035933474257109032) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 125351037190202) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 1130511270018580522) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 9060728922) (lf 7010510435711887654948) (lf 10403094675)) (node (lf 136352328261814) (lf 94566456180780) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451359) (lf 116556688949324) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 1130534361910591562) (lf 3326247) (lf 3326247))) (node (node (lf 14832345237) (lf 105558217064472) (lf 7453376411968333201450) (lf 14832345237)) (node (lf 46734412161093) (lf 12885639232) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941351) (lf 1130484879457419272) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 7969741112153366380552) (lf 3391835) (lf 3391835))) (node (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 8781650087062056714310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 864791189114060854) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 1130493676490096662) (lf 974899) (lf 974899)) (node (lf 9328459800) (lf 6272586616372495335436) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1106053) (lf 954848892238331932) (lf 7969885229540465754124) (lf 1106053)) (node (lf 58827831894059) (lf 1116978477951549468) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 8412670160794827784246) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 138001058578458) (lf 991349) (lf 991349))) (node (node (lf 1155211) (lf 954863185889493046) (lf 7453250300183650320406) (lf 1155211)) (node (lf 11215841098488869093392) (lf 1026937269984591912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 1008911876090331200) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 138000521297968) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 8456585227) (lf 882795693897973796) (lf 954848892909928580)) (node (lf 96114251527134608856825886) (lf 94566456328236) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305049) (lf 1026937269984641108) (lf 15101305049) (lf 15101305049)) (node (lf 3359035) (lf 6051198663690790535176) (lf 3359035) (lf 3359035))) (node (node (lf 12953313437) (lf 1035953265466703896) (lf 8781541988576371720240) (lf 12953313437)) (node (lf 6912811079) (lf 15435874380) (lf 6912811079) (lf 6912811079)) (node (lf 108807751456828358694338600) (lf 137997836943368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424615) (lf 1071957875511640072) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 9328607272) (lf 6272631656766815633428) (lf 1089541)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 116562394103954) (lf 100064014712886) (lf 116562394103954) (lf 116562394103954)) (node (lf 16712130791) (lf 1103492970386636836) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 9060565050) (lf 7453376400973216923670) (lf 385041)) (node (lf 34638307581975) (lf 1117019159478976552) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1035937872303718472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 1130511271360757822) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853262868) (lf 11543085080) (lf 882806693175001126) (lf 1261056275853262868)) (node (lf 106115691421873) (lf 9150620983040286703660) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280644) (lf 126450951569498) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 7010438362724686807048) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 774704903854850076) (lf 999907981276201030) (lf 12013838499)) (node (lf 57730333745221) (lf 1032282) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742797) (lf 1103486371706159116) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 909801898499457032) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 972878684514615316) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 105557411708968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 109958276907066) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 1103500667102363686) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 9329164364) (lf 828755800259641370) (lf 1695919)) (node (lf 105015642742935) (lf 136350985551916) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 8486529204579442917448) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 1130534361507938372) (lf 3244315) (lf 3244315))) (node (node (lf 85772310036618) (lf 100059450884120) (lf 999890383721447462) (lf 85772310036618)) (node (lf 13356277955) (lf 622650) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1117019159881777254) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 828752500516749320) (lf 3440973) (lf 3440973))) (node (node (lf 125355869642914) (lf 7379517370382741323804) (lf 891820485338775620) (lf 125355869642914)) (node (lf 972888033719779464) (lf 864791188308705334) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 1130494775867523092) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 7969660049559096819724) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134926082057) (lf 1138778) (lf 8191048005539336503318) (lf 40134926082057)) (node (lf 11879702695) (lf 109957203165224) (lf 11879702695) (lf 11879702695)) (node (lf 6510288969) (lf 8456454202) (lf 6510288969) (lf 6510288969)) (node (lf 69826975227999) (lf 1130522265135022122) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013723795) (lf 123152416636939) (lf 6494019616045590200356) (lf 12013723795)) (node (lf 32439015923739) (lf 8265006130714777223212) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 136347495645260) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 1130534362850115672) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 954873077803057176) (lf 7969903260431649685546) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 12885770304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 1130494775062216712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 6494019600652427411464) (lf 3277151) (lf 3277151))) (node (node (lf 8486322024707295297670) (lf 85767947386908) (lf 8781623067663315697738) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 8412580088802280210486) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 1130500273559961622) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 100064618266648) (lf 7969732107153134878732) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 90117) (lf 123154362794008) (lf 7969759128750899150860) (lf 90117)) (node (lf 57727649128487) (lf 1116978477548535836) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 900819986133090358) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130512368188047382) (lf 2056439) (lf 2056439))) (node (node (lf 79791760605869320014209030) (lf 15436177510) (lf 7453223278585886048278) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 1117002666804314152) (lf 16040452267) (lf 16040452267)) (node (lf 8120901657) (lf 1117019159478976570) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902529086) (lf 138001058758704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 125351439925259) (lf 7010555471708161441828) (lf 1220629)) (node (lf 12953559213) (lf 900814489514475564) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1117015860944044108) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 138004682096744) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 7114162200) (lf 855785096081817648) (lf 6375596055)) (node (lf 125908377215173) (lf 13422510152) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 138001058430984) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 8191120055436793167880) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138823) (lf 94567060045864) (lf 972854492306014220) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 94563100622888) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 1026920777310224438) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 1130522264061280282) (lf 2007253) (lf 2007253))) (node (node (lf 24740957921293) (lf 1035927979182309430) (lf 7969786155846221561878) (lf 24740957921293)) (node (lf 12953460911) (lf 126450683035688) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 1008911876090445888) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 134703463465030) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 85770362912792) (lf 909817291662245924) (lf 84022336846697872777953286)) (node (lf 864796144030826654) (lf 94565114265644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 8486529211176512684116) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 7231790284410349322248) (lf 3211583) (lf 3211583))) (node (node (lf 15033680028) (lf 136347898544152) (lf 891817192172601406) (lf 15033680028)) (node (lf 8486430125394151096454) (lf 123159530176596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1103466580496564236) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 8781505937789120135176) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 125353654517800) (lf 828753600833699860) (lf 1409392645)) (node (lf 97318390292621) (lf 15301640232) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237843) (lf 105559156588602) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988264583272) (lf 1130496976098770982) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 1026926277485690944) (lf 7969903249436533407766) (lf 647199)) (node (lf 11437512784544503578646) (lf 100067101294636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 8412670170690432434248) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 1103503967247908926) (lf 3195157) (lf 3195157))) (node (node (lf 50029859676187) (lf 12885426200) (lf 101166210678822) (lf 50029859676187)) (node (lf 106115557171377) (lf 105565330604086) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497435301) (lf 1026943868799320160) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 8191029983444245594120) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 109961632350236) (lf 1071967774337515594) (lf 12013887651)) (node (lf 12101532535098123517960) (lf 15033417824) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941733) (lf 999876090942701580) (lf 1941733) (lf 1941733)) (node (lf 3424633) (lf 5534689831825006821388) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 475147) (lf 7969885233938512265236) (lf 188423)) (node (lf 3288719403) (lf 7114014760) (lf 3288719403) (lf 3288719403)) (node (lf 6376022039) (lf 125351037075514) (lf 6376022039) (lf 6376022039)) (node (lf 1711434936395595868) (lf 1103512761730449446) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1204243) (lf 125351037190155) (lf 882790196339834906) (lf 1204243)) (node (lf 9076653869361651826838) (lf 819749698637578284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 1035937873914544200) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 134703462809670) (lf 3195173) (lf 3195173))) (node (node (lf 10478164980977407000588) (lf 105557411708952) (lf 855785095679164458) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 15435874362) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 138000118751274) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424597) (lf 738665112659066888) (lf 3424597) (lf 3424597))) (node (node (lf 56628540153895) (lf 7379562406379015110684) (lf 7969903275824812474438) (lf 56628540153895)) (node (lf 58829979623499) (lf 1008906378532044854) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958065) (lf 138001058529300) (lf 1958065) (lf 1958065)) (node (lf 3408255) (lf 6272568601973985820684) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286727) (lf 85771235426332) (lf 792710507210866700) (lf 286727)) (node (lf 57727112224777) (lf 954848890023739420) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 900819989488533558) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 134700241584150) (lf 2056419) (lf 2056419))) (node (node (lf 13422895238) (lf 16643981323) (lf 828753600967917590) (lf 13422895238)) (node (lf 8781505959783715651750) (lf 125351037075496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865737) (lf 136347898544186) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 1103490772168654896) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 126452897759334) (lf 792723701350400036) (lf 10182981046450943836164)) (node (lf 1564735) (lf 900814491930394668) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 125352782102604) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178801) (lf 6272523563778688778248) (lf 3178801) (lf 3178801))) (node (node (lf 1564831) (lf 116556688949272) (lf 1071957878195994672) (lf 1564831)) (node (lf 1026937276696404162) (lf 13422641224) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500754985) (lf 1130511267736879112) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375461) (lf 7969786148149640167432) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 1105960) (lf 6493929535256949604372) (lf 1204363)) (node (lf 95668988559498) (lf 1035922479140667432) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843401) (lf 8412724203990356328502) (lf 1843401) (lf 1843401)) (node (lf 8121147447) (lf 1130494776941264932) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 116557561364538) (lf 972878684648833046) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 1035951066443415592) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189259) (lf 1035933475868033088) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326217) (lf 138003206307928) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 3892641816) (lf 7453250308979743342630) (lf 100065692762246)) (node (lf 864796144030826654) (lf 1008900881645305900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1026943867054456922) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 666607518621007880) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1008892084880736284) (lf 104465953521726) (lf 2617548835)) (node (lf 1646665) (lf 136353669906516) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 1130494775330652172) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162479) (lf 882780300735184904) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 6494019607249497178132) (lf 10000343173)) (node (lf 103915728511141) (lf 1032232) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510599237829) (lf 105560230330426) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437720) (lf 138001058676774) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433739) (lf 116557561364556) (lf 8191327228716233981974) (lf 1433739)) (node (lf 105015777091751) (lf 11543347244) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 954873080621727816) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 1130534361105285182) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 737304) (lf 7453376409769309945894) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 12214550582) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074083391570215076) (lf 1035953265735155812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 7010456377123196321800) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969251) (lf 123155772080156) (lf 122058139566174) (lf 55528088969251)) (node (lf 14564270279) (lf 15301853284) (lf 14564270279) (lf 14564270279)) (node (lf 69826438324327) (lf 1103512759985618956) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 6272559594774731063308) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 13422878792) (lf 972858890352525332) (lf 1237127)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315781190) (lf 1008922871206674490) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2007277) (lf 138001058709546) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 9329000538) (lf 6272640672762163413028) (lf 3422773267)) (node (lf 136352328261814) (lf 1026915279751823404) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087631) (lf 1008922871206674508) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 1130525565817438282) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 136347495383064) (lf 999900283755282474) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 109964048269376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 138003608412254) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7010510420318724866056) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952352403462) (lf 900805692481929244) (lf 8191327255104513048646) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1116992771199549494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 1130525562193559572) (lf 1007735) (lf 1007735)) (node (lf 3539327) (lf 7969669056758351577100) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 101164465848332) (lf 548883)) (node (lf 10920940892388331913224) (lf 1035913683316555804) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1695943) (lf 1116992771199696950) (lf 1695943) (lf 1695943)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 221195) (lf 1138814) (lf 6494019608349008805910) (lf 221195)) (node (lf 35737416605713) (lf 8456339496) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 900825487046672448) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293443) (lf 1103503966308384816) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 126452293746699) (lf 972878685588357156) (lf 954848892909928580)) (node (lf 69823350956063) (lf 1026915279751970860) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321433) (lf 8456585292) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 7969624018563054534664) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1026943867054456856) (lf 7453376415266868084784) (lf 12819095703)) (node (lf 1026937276495052932) (lf 737356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139051561) (lf 1103500665089097736) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506533) (lf 972878683709308936) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 100064886702120) (lf 7969669061156398088212) (lf 1597587)) (node (lf 59926672416811) (lf 12214255656) (lf 59926672416811) (lf 59926672416811)) (node (lf 745555) (lf 1026920779055136822) (lf 745555) (lf 745555)) (node (lf 974951) (lf 138001058660388) (lf 974951) (lf 974951))) (node (node (lf 94567463469188) (lf 125351036928007) (lf 8191210135125922136086) (lf 94567463469188)) (node (lf 34638307680295) (lf 125351439925288) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 109957203198024) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 16845832296) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346069) (lf 125351036780568) (lf 8191147093527231856678) (lf 48929945346069)) (node (lf 175926223028272) (lf 9150611975841031946284) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 123153758814298) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506497) (lf 6272568599774962565128) (lf 3506497) (lf 3506497))) (node (node (lf 6644129827) (lf 94568469331996) (lf 107764488405060) (lf 6644129827)) (node (lf 57730333745223) (lf 15435874394) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 1130500272888872972) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 891787499989942280) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 94567328596012) (lf 855785094202769428) (lf 11074117765)) (node (lf 130303739076749) (lf 954863182198259752) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 954873077803057210) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 1103490771497566246) (lf 2056315) (lf 2056315))) (node (node (lf 1695879) (lf 9329000524) (lf 6272631660065350516762) (lf 1695879)) (node (lf 135802102669463) (lf 125355869110316) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 8486511190180933402696) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1103503967650562116) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 868376) (lf 8781559997477323096102) (lf 87421711769747)) (node (lf 5033746499) (lf 12214845494) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 125352782151780) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293515) (lf 6125057697579801018376) (lf 3293515) (lf 3293515))) (node (node (lf 125905692565667) (lf 136349911810076) (lf 972881980096708670) (lf 125905692565667)) (node (lf 13490495625) (lf 16643981418) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538449985582) (lf 1130488178797658132) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391869) (lf 7231790286609372577804) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541666230281) (lf 14228217940) (lf 828747003898052630) (lf 22541666230281)) (node (lf 7449468967) (lf 105561572507688) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 126450683035706) (lf 5973385289) (lf 5973385289)) (node (lf 1941693) (lf 1103490771766001706) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 8456454155) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 16644571321) (lf 7379562415175108132908) (lf 16644571321) (lf 16644571321)) (node (lf 8523604047) (lf 123151745499212) (lf 8523604047) (lf 8523604047)) (node (lf 3408169) (lf 1103503968992739416) (lf 3408169) (lf 3408169))) (node (node (lf 12684861581) (lf 105560230330392) (lf 7969885246033140170794) (lf 12684861581)) (node (lf 55530505183301) (lf 123158187999296) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 1130485978969063432) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 8191102041038283653128) (lf 3440987) (lf 3440987))) (node (node (lf 1035923583015338118) (lf 8486403079600620503068) (lf 1071965570348154950) (lf 1035923583015338118)) (node (lf 13826089098) (lf 7822284278442500816950) (lf 13826089098) (lf 13826089098)) (node (lf 1007715) (lf 1130494776001740822) (lf 1007715) (lf 1007715)) (node (lf 94567328481304) (lf 6493947545257412608012) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1138821) (lf 85771235835932) (lf 8781541968785162420236) (lf 1138821)) (node (lf 58827831861283) (lf 11543085096) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 8486457137089800208438) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 1130507970409906202) (lf 958565) (lf 958565))) (node (node (lf 1269899) (lf 100064886997046) (lf 7969759134248457289750) (lf 1269899)) (node (lf 11215908654132681342992) (lf 1035944469373550632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 1035933474257207360) (lf 136903762026697) (lf 136903762026697)) (node (lf 3514795) (lf 1130534360165761072) (lf 3514795) (lf 3514795))) (node (node (lf 116558702747780) (lf 9329164394) (lf 7969885242734605287460) (lf 116558702747780)) (node (lf 96114251527134608588390430) (lf 8265096202707324796972) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843421) (lf 8412724220483030745172) (lf 1843421) (lf 1843421)) (node (lf 3391803) (lf 6124985639985762959368) (lf 3391803) (lf 3391803))) (node (node (lf 15100797085) (lf 125352782102552) (lf 7969903263730184568880) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 868428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1130534357481406472) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 7305766411889671651336) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 105562444922920) (lf 6493992585651732906004) (lf 872488965)) (node (lf 59926672416805) (lf 622632) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 1116992771602710582) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1130514568150859812) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 9329000506) (lf 7969885235038023893014) (lf 647185)) (node (lf 65425170161703) (lf 126452293746728) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961242) (lf 109958276939848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 1130512370872401982) (lf 3244303) (lf 3244303))) (node (node (lf 10330573011789929414664) (lf 900814488306286616) (lf 891813892429758502) (lf 10330573011789929414664)) (node (lf 12953575613) (lf 1035922480751755308) (lf 12953575613) (lf 12953575613)) (node (lf 107598678076773038304280612) (lf 126452293746778) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 7231799291609604079624) (lf 3162439) (lf 3162439))) (node (node (lf 15235063971) (lf 8486276978811053899804) (lf 1071965575314260038) (lf 15235063971)) (node (lf 48933166948361) (lf 125359358771296) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 1130507969470382092) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 8191327221019652587528) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221798021) (lf 94567328989228) (lf 999900282278887444) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 109955995090984) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376071239) (lf 1117002666804314170) (lf 6376071239) (lf 6376071239)) (node (lf 1007675) (lf 1130522264866586662) (lf 1007675) (lf 1007675))) (node (node (lf 927837191354269830) (lf 116557561413716) (lf 7969786158045244817434) (lf 927837191354269830)) (node (lf 7010591510958326464662) (lf 11543756844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1026930673317609544) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1103492972668338246) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 864791188308672536) (lf 8781650069469870669862) (lf 86871821664394)) (node (lf 13624713411) (lf 14227767354) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 136347898544234) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 7010501413119470108680) (lf 3457357) (lf 3457357))) (node (node (lf 1026915284114751620) (lf 819740899189112860) (lf 909834883848290372) (lf 1026915284114751620)) (node (lf 1663051) (lf 900819985864540214) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1130496974890811412) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 8191020978444014092300) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 6125057705276382412822) (lf 79790579942186610048679940)) (node (lf 12819243183) (lf 1008916274136809512) (lf 12819243183) (lf 12819243183)) (node (lf 8120967257) (lf 1026943867054456890) (lf 8120967257) (lf 8120967257)) (node (lf 69826975227967) (lf 1130525563669954602) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14161207443) (lf 1117015860944044043) (lf 7010528450110397169700) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 8486367059599694495788) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15034212510) (lf 8456454220) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 122053643272286) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1008916274136809496) (lf 909820590197129258) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 136352327729216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 1130496974085505032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 828755799051681800) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 1008892084881031196) (lf 999910174930747466) (lf 26940786663461)) (node (lf 42336231399437) (lf 8486367065097252634678) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 134702523662358) (lf 2023669) (lf 2023669)) (node (lf 9328607256) (lf 738667311682322444) (lf 9328607256) (lf 9328607256)))))) (node (node (node (node (node (lf 155653) (lf 126452897726488) (lf 8191120057635816423436) (lf 155653)) (node (lf 57727112241161) (lf 85770363306012) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 900819987072614454) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 1130514567211335702) (lf 2023651) (lf 2023651))) (node (node (lf 9195012228) (lf 1106026) (lf 7969732112650693017622) (lf 9195012228)) (node (lf 12819226791) (lf 109959619084328) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 126452293746746) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902398014) (lf 1103486374122078256) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46731190542357) (lf 1117018061242564708) (lf 7305703376888051138596) (lf 46731190542357)) (node (lf 12953559197) (lf 8486403088396713525292) (lf 12953559197) (lf 12953559197)) (node (lf 53332690051161) (lf 123153758814284) (lf 53332690051161) (lf 53332690051161)) (node (lf 3391789) (lf 5460866824533992112136) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 1008922871206674456) (lf 891813893100847152) (lf 6375858207)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 855758703843328008) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 828759097586614280) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204359) (lf 94560953106443) (lf 5682272796012252938260) (lf 1204359)) (node (lf 783720904639398026) (lf 94564040146984) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190345) (lf 1035927976699183158) (lf 15101190345) (lf 15101190345)) (node (lf 8523817079) (lf 1130525562596212762) (lf 8523817079) (lf 8523817079))) (node (node (lf 42334217805837) (lf 100064887128118) (lf 855785094336987158) (lf 42334217805837)) (node (lf 12953460909) (lf 7114276904) (lf 12953460909) (lf 12953460909)) (node (lf 136354006204616) (lf 105560230543424) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 134703731900490) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 94560953106456) (lf 8191327236412815376420) (lf 100615985488019)) (node (lf 105565935550638) (lf 1116987273641672748) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 1035944470984310868) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7305577260705321746440) (lf 3244351) (lf 3244351))) (node (node (lf 15033958558) (lf 10469310492) (lf 909831590682116158) (lf 15033958558)) (node (lf 1035937878814244998) (lf 125358553464916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 1130488178260787212) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 7305793433487435923464) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 7969741118750436147220) (lf 2483134469)) (node (lf 103915460059301) (lf 15435874344) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530437) (lf 1008911876090232890) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 1103478676869480486) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647215) (lf 1035933476740448320) (lf 8191264178321450680342) (lf 647215)) (node (lf 11437512780695877238806) (lf 11543199788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 8486457146985404858440) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 1130525565012131902) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 13422362648) (lf 1071957877524906022) (lf 50029725442067)) (node (lf 12953559225) (lf 109963377180726) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066820260036) (lf 1035951068054077536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342663) (lf 675614717875765256) (lf 3342663) (lf 3342663))) (node (node (lf 15235113123) (lf 10469605404) (lf 999917876880851032) (lf 15235113123)) (node (lf 13490512069) (lf 126459138850916) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 1103503963892465676) (lf 1941677) (lf 1941677)) (node (lf 3449251) (lf 5682263784414951669772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 1138746) (lf 8191246162823429537812) (lf 319495)) (node (lf 3288719399) (lf 8456192040) (lf 3288719399) (lf 3288719399)) (node (lf 7986733127) (lf 126450682921018) (lf 7986733127) (lf 7986733127)) (node (lf 2056429) (lf 1130534359494672422) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 126452897726554) (lf 7453376403172240179226) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 900814488306401324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1117002666804592712) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 1103512763877933126) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 6040272920) (lf 891813892698193962) (lf 10537361557)) (node (lf 15235342531) (lf 868410) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 138000521404464) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473749) (lf 6272640657369000624136) (lf 3473749) (lf 3473749))) (node (node (lf 88858040197222780681601030) (lf 8486367050803601473564) (lf 8191264204709729747014) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1026920777309962294) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941681) (lf 1130507970007253012) (lf 1941681) (lf 1941681)) (node (lf 3441023) (lf 6493929530858903093260) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 855785093665898508) (lf 286731)) (node (lf 57727649128457) (lf 85770363420700) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 954863182198439990) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 137998776467478) (lf 2056403) (lf 2056403))) (node (node (lf 13422895236) (lf 16644137080) (lf 7969741119849947774998) (lf 13422895236)) (node (lf 1450033) (lf 126450682921000) (lf 1450033) (lf 1450033)) (node (lf 48933972287513) (lf 900825483691229248) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 1130512369932877872) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 126453166194790) (lf 855785095276511268) (lf 117108525670547)) (node (lf 35738356244535) (lf 954857684640301100) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556802136) (lf 126450951569484) (lf 193520556802136) (lf 193520556802136)) (node (lf 3211569) (lf 6493884492663606050824) (lf 3211569) (lf 3211569))) (node (node (lf 1826975) (lf 7114276888) (lf 7969849220534656024624) (lf 1826975)) (node (lf 954873085387358340) (lf 136352864600136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273269289) (lf 1103490769484300296) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391845) (lf 8191147077034557440008) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 327691) (lf 828744804740546580) (lf 1335435)) (node (lf 1417261) (lf 94565113888808) (lf 1417261) (lf 1417261)) (node (lf 15034073288) (lf 8486511180285328752694) (lf 15034073288) (lf 15034073288)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 9060433978) (lf 999900282413105174) (lf 95118293049477)) (node (lf 12282388627) (lf 1117015860944044072) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189211) (lf 105561572851776) (lf 52233044189211) (lf 52233044189211)) (node (lf 3178765) (lf 134705074077790) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 109955994943512) (lf 828759099599880230) (lf 100066162565254)) (node (lf 105015575691422) (lf 9150593961442522431532) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 1035951066443415642) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 5682272789415183171592) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 1035913683047612444) (lf 1071961177267748926) (lf 2885984291)) (node (lf 48933166964805) (lf 14228111444) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609034) (lf 1103475376589717516) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3244399) (lf 7453376393276635529224) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 9329164328) (lf 7969759133148945661972) (lf 11074084997)) (node (lf 97318390243469) (lf 100059450884136) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 1116998268757737530) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708437688) (lf 1130507971215212582) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695883) (lf 9328869452) (lf 972859989864153110) (lf 1695883)) (node (lf 105015777091735) (lf 116559775957036) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 1008916274136957000) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 1103490773510832196) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 15033171992) (lf 7969885243834116915238) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 9150621013826612281444) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 7305604282303086018568) (lf 3195211) (lf 3195211))) (node (node (lf 55528357437477) (lf 125354795368476) (lf 1071978769453793374) (lf 55528357437477)) (node (lf 13490512009) (lf 15435907174) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 1130534357749841932) (lf 61030076833871) (lf 61030076833871)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 13422911560) (lf 999880488116797460) (lf 1368199)) (node (lf 4228243499) (lf 105559156588584) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315781142) (lf 1117009263874179130) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2007261) (lf 1130507971483648042) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 136348770959450) (lf 6494001601647080685604) (lf 5570256915)) (node (lf 136352328261814) (lf 1035922479140782124) (lf 136352328261814) (lf 136352328261814)) (node (lf 8523604059) (lf 1035944469373550668) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 138002266128458) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 8456192024) (lf 101166479114282) (lf 10537312397)) (node (lf 1613893) (lf 12885524544) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 138004682154094) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7305658325498614562824) (lf 3424599) (lf 3424599))) (node (node (lf 127005875298467) (lf 7822320292945868685340) (lf 972886378143219782) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 100064014319670) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130534358286712852) (lf 974947) (lf 974947)) (node (lf 85771235328024) (lf 8191029985643268849676) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548899) (lf 85771235573788) (lf 1071957875780075532) (lf 548899)) (node (lf 1400875) (lf 1035913684658733084) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 100064014467126) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 352267) (lf 100064886734902) (lf 828755799991205910) (lf 352267)) (node (lf 35737416572945) (lf 116554273030184) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426767385) (lf 954868679756578880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 1130525564072607792) (lf 3318163) (lf 3318163))) (node (node (lf 116558702747794) (lf 126453166358630) (lf 101166076461092) (lf 116558702747794)) (node (lf 69823216705591) (lf 94565114150956) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 136347898544204) (lf 1843423) (lf 1843423)) (node (lf 3424567) (lf 8190984947447971807240) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 123152416636952) (lf 7969885249331675054128) (lf 14966579351)) (node (lf 1026937276696404100) (lf 15033172044) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500509225) (lf 1130522262853320712) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539301) (lf 999900281473581064) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 3892641799) (lf 693635713455046676) (lf 1597603)) (node (lf 24741897609229) (lf 475176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1035927976967716918) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1130507971080994852) (lf 7986798647) (lf 7986798647))) (node (node (lf 94568470126730) (lf 125353654517818) (lf 7453367393773962166294) (lf 94568470126730)) (node (lf 34638307680279) (lf 1117018059967332392) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 1008916274136842312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 138004682702958) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346057) (lf 126450682626072) (lf 792724800862027814) (lf 48929945346057)) (node (lf 21475369022) (lf 1026915281496997932) (lf 21475369022) (lf 21475369022)) (node (lf 59930430971941) (lf 125351439925338) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522881) (lf 6493929528659879837704) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 774704901707366428) (lf 909835988728627270) (lf 11208532131)) (node (lf 48933166964745) (lf 868442) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 134702523580428) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 8781541966586139164680) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 954857688331354156) (lf 882806691967041556) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1008906378532012072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 109957203165242) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 1130512369261789222) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 136348770959436) (lf 6493992588950267789338) (lf 1433759)) (node (lf 105015642841255) (lf 126455380754476) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 9150593976835685220424) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 1130525565414785092) (lf 3522841) (lf 3522841))) (node (node (lf 711654513434574986) (lf 16643981336) (lf 8191327237512327004198) (lf 711654513434574986)) (node (lf 5570650179) (lf 12885426234) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 1117019159479009382) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 6272631650169745866760) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 10470015004) (lf 7453376426261984362564) (lf 125905692565637)) (node (lf 119310502109321) (lf 1032298) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 1103472078591655956) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 1106010) (lf 7010456384819777716246) (lf 40133852274697)) (node (lf 7449600047) (lf 109956263641128) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 7114276922) (lf 8120901717) (lf 8120901717)) (node (lf 1810621) (lf 1130512369530224682) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 9329164378) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 34638576115739) (lf 864785691555921964) (lf 34638576115739) (lf 34638576115739)) (node (lf 105785658228184424664121374) (lf 126450683035724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424553) (lf 1130525566756962392) (lf 3424553) (lf 3424553))) (node (node (lf 14832345229) (lf 105561572507672) (lf 891806191687614506) (lf 14832345229)) (node (lf 55531042054213) (lf 125357211287616) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1130488177992351752) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473755) (lf 747672311913824264) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981061849222) (lf 900805695837372444) (lf 8191327257303536304202) (lf 1035927981061849222)) (node (lf 13624688778) (lf 864791190053584950) (lf 13624688778) (lf 13624688778)) (node (lf 1007699) (lf 1130496975025029142) (lf 1007699) (lf 1007699)) (node (lf 1105944) (lf 828747003226963980) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1204357) (lf 85771235967004) (lf 7969903243938975268876) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 94561892663336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 9150539923744552026166) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 1130511268944838682) (lf 958549) (lf 958549))) (node (node (lf 1400971) (lf 1008906381149601846) (lf 8191120063133374562326) (lf 1400971)) (node (lf 11215908654132681310224) (lf 116555346772008) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930377) (lf 105561572606016) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 134702926594110) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 10469212184) (lf 8781541981979301953572) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 954857686116761644) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843417) (lf 8486511196778003169364) (lf 1843417) (lf 1843417)) (node (lf 3440955) (lf 6493920521460625080328) (lf 3440955) (lf 3440955))) (node (node (lf 15101075615) (lf 126452293746712) (lf 8191327243009885143088) (lf 15101075615)) (node (lf 127007083520195) (lf 16643981388) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757233557544) (lf 1103463281961631756) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3309929) (lf 7453340364479616499720) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 109960491499560) (lf 7305649324896429572116) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 14227767336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48933972254741) (lf 900825483422728250) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1103500666968145956) (lf 16577781943) (lf 16577781943))) (node (node (lf 253963) (lf 136348770959418) (lf 8191246163922941165590) (lf 253963)) (node (lf 65425170161687) (lf 136347495776296) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357895706) (lf 109959619117128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 1130514569895690302) (lf 3260687) (lf 3260687))) (node (node (lf 1261056275853262856) (lf 1035922479140667416) (lf 909828290939273254) (lf 1261056275853262856)) (node (lf 106115691389105) (lf 1116987273641803820) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 8456585306) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 7305586267904576503816) (lf 3211591) (lf 3211591))) (node (node (lf 11476983971) (lf 100066027552796) (lf 972888582535184458) (lf 11476983971)) (node (lf 57729259970569) (lf 126458870415456) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693645) (lf 1103490769752735756) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 972852293282758664) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7231862348606289805445) (lf 94567329153068) (lf 7969849205141493235732) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 116553870164008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376071191) (lf 109959619084346) (lf 6376071191) (lf 6376071191)) (node (lf 1007725) (lf 1130525563401519142) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 1008922874092453972) (lf 972878684917268506) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 7379517379178834346028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160135106716) (lf 9150611991234194735176) (lf 123160135106716) (lf 123160135106716)) (node (lf 3293467) (lf 1130514570432561222) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 100060658843672) (lf 7453277332776530870314) (lf 1286173)) (node (lf 14161584323) (lf 737338) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 137997837049864) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 7305649318299359805448) (lf 3490125) (lf 3490125))) (node (node (lf 125355399856260) (lf 7822239228152575868956) (lf 8191327254005001420868) (lf 125355399856260)) (node (lf 50033081294923) (lf 100060658876470) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 1103478675661520916) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539325) (lf 666609717644263436) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 15033524320) (lf 6272631657866327261206) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 1026930672914726952) (lf 16040468655) (lf 16040468655)) (node (lf 6510288921) (lf 1117015860944044090) (lf 6510288921) (lf 6510288921)) (node (lf 69826975096895) (lf 134701583761450) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 123154363039840) (lf 7969759141945038684196) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 864785693569187884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269275294) (lf 1026943867054456908) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 134705073422430) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 1035937872303685656) (lf 8191327239711350259754) (lf 4228112411)) (node (lf 117111478853827) (lf 12885934144) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108012517094375590) (lf 1103478674856214536) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342687) (lf 7010528434717234380808) (lf 3342687) (lf 3342687))) (node (node (lf 22542605918217) (lf 1026906483658948636) (lf 999917871512141912) (lf 22542605918217)) (node (lf 12249124504285601153092) (lf 864791191127326774) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2056437) (lf 138001058545686) (lf 2056437) (lf 2056437)) (node (lf 109960223064088) (lf 828753600296828940) (lf 109960223064088) (lf 109960223064088)))))) (node (node (node (node (node (lf 286725) (lf 126453166161944) (lf 765688909446594572) (lf 286725)) (node (lf 26940786647049) (lf 954848888949997596) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8265042165009354391606) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1130522263792844822) (lf 2023635) (lf 2023635))) (node (node (lf 109960357789828) (lf 1138794) (lf 738672809240461334) (lf 109960357789828)) (node (lf 16040452263) (lf 116553870311464) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 136347495776314) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544365527102) (lf 1130507971886301232) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182728842672787832836) (lf 125352782102539) (lf 7453277329477995986980) (lf 10182728842672787832836)) (node (lf 12684992669) (lf 900814490588217388) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348696) (lf 1035953265466703948) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 5534653800828964536328) (lf 3457325) (lf 3457325))) (node (node (lf 1302683) (lf 1035944469373550616) (lf 972878686393663536) (lf 1302683)) (node (lf 125907571875973) (lf 125357748158536) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 1130507969201946632) (lf 57731273498665) (lf 57731273498665)) (node (lf 3514795) (lf 7010555456314998652936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 94567328481320) (lf 6051207677487115059220) (lf 1335431)) (node (lf 95669055742090) (lf 1008900880973791272) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695945) (lf 1116992771199811638) (lf 1695945) (lf 1695945)) (node (lf 8121147495) (lf 137999044902938) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 109960491499578) (lf 891813891356016662) (lf 80999653353768227677749252)) (node (lf 105564995961004) (lf 8456454184) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354476007624) (lf 105561572720704) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260681) (lf 138002266783818) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 327704) (lf 972867686445547556) (lf 819742003734659206)) (node (lf 105565935550622) (lf 94566456442924) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 116556689129556) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7969660047360073564168) (lf 3277119) (lf 3277119))) (node (node (lf 15033958556) (lf 900805692213231644) (lf 972881985465417790) (lf 15033958556)) (node (lf 1035941177416278150) (lf 126458065109076) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076801067) (lf 738667312957390860) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 7969876220142187741192) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 8191102047635353419796) (lf 4630683653)) (node (lf 95119232770189) (lf 868392) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1026926274868150330) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988130267224) (lf 1130500274633703462) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 81605370723245044590002182) (lf 1008916276754251848) (lf 909809595080851478) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869901) (lf 954873079279550536) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 134702925938750) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 622616) (lf 7969849215037097885734) (lf 50031738724379)) (node (lf 12953559217) (lf 12214435894) (lf 12953559217) (lf 12953559217)) (node (lf 1099008066820260004) (lf 123153758896224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457353) (lf 8781325793804024987656) (lf 3457353) (lf 3457353))) (node (node (lf 8338730055520019054755) (lf 116558702215196) (lf 118759604682840) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 15301689444) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 1130525561656688652) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 6051198665889813790732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 12885426187) (lf 891794097059708948) (lf 581639)) (node (lf 4228259887) (lf 900825483422728232) (lf 4228259887) (lf 4228259887)) (node (lf 6375923735) (lf 7114162234) (lf 6375923735) (lf 6375923735)) (node (lf 2056413) (lf 1103478677137915946) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 126453166162010) (lf 8191327230915257237530) (lf 1812111379)) (node (lf 136902151184567) (lf 94563100737580) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523620447) (lf 1117002667207360584) (lf 8523620447) (lf 8523620447)) (node (lf 3162407) (lf 1130534361642156102) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 126450682773528) (lf 909828291207708714) (lf 10537361549)) (node (lf 14161633475) (lf 16643981370) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 138001460928574) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 6494001586253917896712) (lf 3490133) (lf 3490133))) (node (node (lf 88859811084653856798556166) (lf 864776897476165660) (lf 909835983359918150) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1035927976698921014) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973843120) (lf 1130512368053829652) (lf 15973843120) (lf 15973843120)) (node (lf 3473791) (lf 7305586270103599759372) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 891813890684928012) (lf 548875)) (node (lf 10920940888539839889416) (lf 8412724189696705167388) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449862223) (lf 1008906378532192310) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371))) (node (node (lf 1138699) (lf 1106046) (lf 8191102048734865047574) (lf 1138699)) (node (lf 35737416605737) (lf 7114162216) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865689) (lf 900825484630753344) (lf 66526426865689) (lf 66526426865689)) (node (lf 3219847) (lf 1130514568956166192) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 1117019160754192486) (lf 891813892295540772) (lf 117108525670533)) (node (lf 69823350956091) (lf 94564040409132) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 126452293746764) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 7010393326728413020168) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 136347495645208) (lf 7305793455477668479024) (lf 10671579287)) (node (lf 1026930679425286276) (lf 13422805064) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1130512367248523272) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424613) (lf 792708308187611144) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 1138728) (lf 7010438369321756573716) (lf 1597579)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 9150593966940080570422) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 1130500274499485732) (lf 1040503) (lf 1040503))) (node (node (lf 774704907278172292) (lf 9328869434) (lf 1071957876451164182) (lf 774704907278172292)) (node (lf 100067571941522) (lf 123153758814248) (lf 100067571941522) (lf 100067571941522)) (node (lf 51133398212635) (lf 1116998269160849472) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 138003608961118) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 5100601368) (lf 7305703377987562766374) (lf 819742003734659206)) (node (lf 1581121) (lf 1008900882987483180) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 123152416637018) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 6051207670890045292552) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 85769020833820) (lf 909834889216999492) (lf 2886000675)) (node (lf 57729259987013) (lf 15033172058) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261609002) (lf 1130496974353940492) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3285391) (lf 7969885227341442498568) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 7969786154746709934100) (lf 13221568645)) (node (lf 130304007577741) (lf 864791188308672552) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 105561572507706) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 1103489671985922086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 123154631229516) (lf 8781623039076013375510) (lf 1302663)) (node (lf 101717107859607) (lf 11543461932) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321693) (lf 1035937872303833160) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 1130514570298343492) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 15301640216) (lf 8191246172719034187814) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1035953267077333092) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 8191047997842755108872) (lf 3244363) (lf 3244363))) (node (node (lf 10773096719422698307588) (lf 126454307012636) (lf 130854232637544) (lf 10773096719422698307588)) (node (lf 119310502125705) (lf 136354877866086) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324303) (lf 1103464382010146836) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 1138764) (lf 6125012669280108625942) (lf 1630343)) (node (lf 7449468971) (lf 1026926274868150312) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 123151745499194) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 1103489672254357546) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 8456454151) (lf 828753601907441700) (lf 10134659219)) (node (lf 16644513974) (lf 94565114003500) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451407) (lf 116555346772044) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 1103512764146368586) (lf 3309863) (lf 3309863))) (node (node (lf 12684861589) (lf 900825483422728216) (lf 7453340383171314171946) (lf 12684861589)) (node (lf 55531042021443) (lf 116561118134336) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941383) (lf 1130480481410842632) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 7453232278088559411208) (lf 3359067) (lf 3359067))) (node (node (lf 127005875364007) (lf 900805693421453340) (lf 999907975907491910) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 7379562420672666271798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1130488178931875862) (lf 974931) (lf 974931)) (node (lf 9060024344) (lf 6051225687487578062860) (lf 9060024344) (lf 9060024344))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235721244) (lf 7453376395475658784780) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 85770363551772) (lf 58827831877675) (lf 58827831877675)) (node (lf 1958095) (lf 8265096208204882935862) (lf 1958095) (lf 1958095)) (node (lf 9224480056518695862450) (lf 1130500273828397082) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 614411) (lf 100064886882358) (lf 7305676347593705472022) (lf 614411)) (node (lf 91880723694654925561987088) (lf 1008922871206674472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622493385) (lf 105559156686912) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 134701986414640) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 136348770959466) (lf 1071957877390688292) (lf 116558232961156)) (node (lf 96111964126363120197550110) (lf 1116987273641558060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305049) (lf 1008922871206723668) (lf 15101305049) (lf 15101305049)) (node (lf 3522871) (lf 5534689829625983565832) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1117015860944044056) (lf 891809490222497840) (lf 14966841503)) (node (lf 1630279) (lf 15301640268) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1130525561388253192) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359079) (lf 101164197412872) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 9060171816) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 12885426216) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 1035927978309894198) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 1130512369127571492) (lf 974903) (lf 974903))) (node (node (lf 253969) (lf 126453166161978) (lf 7969876227838769135638) (lf 253969)) (node (lf 30239992635415) (lf 125352782102568) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1026930672914759752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 1103489673596534846) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 7113867288) (lf 855785095410728998) (lf 48929945329673)) (node (lf 21475369008) (lf 1035922479409578028) (lf 21475369008) (lf 21475369008)) (node (lf 57731139018789) (lf 125352782102618) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 828744803935240200) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 774704902915325980) (lf 972886383511928902) (lf 11476967587)) (node (lf 57729259986953) (lf 16643981402) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 138001058463756) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 8191264170624869285896) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 94567328858156) (lf 891813891221798932) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 100064014286888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 1035937872303685690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 1130514568285077542) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 8456339467) (lf 828753601236353050) (lf 1695903)) (node (lf 100617327796375) (lf 11543593004) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 1008916276150272072) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 134703328591940) (lf 3195163) (lf 3195163))) (node (node (lf 86871888846986) (lf 1032216) (lf 972868785957175334) (lf 86871888846986)) (node (lf 6644392003) (lf 13422362682) (lf 6644392003) (lf 6644392003)) (node (lf 65427989127207) (lf 126452293779558) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375437) (lf 6493992579054663139336) (lf 3375437) (lf 3375437))) (node (node (lf 94569074278532) (lf 7084369465202851627036) (lf 7969885260326791331908) (lf 94569074278532)) (node (lf 14564270217) (lf 16644030584) (lf 14564270217) (lf 14564270217)) (node (lf 110621361574202983892762670) (lf 1130493676355878932) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441021) (lf 7453151215494289850380) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40134926016521) (lf 737291) (lf 7969687076654419230742) (lf 40134926016521)) (node (lf 11879702699) (lf 954873077803057192) (lf 11879702699) (lf 11879702699)) (node (lf 5973385241) (lf 136347495645242) (lf 5973385241) (lf 5973385241)) (node (lf 1126034063100707004) (lf 1130514568553513002) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 747687705076613156) (lf 10403111059)) (node (lf 34638576050203) (lf 864785692495446060) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212558) (lf 7114276940) (lf 15034212558) (lf 15034212558)) (node (lf 3457321) (lf 134704670769240) (lf 3457321) (lf 3457321))) (node (node (lf 8117414155484147122316) (lf 109956263641112) (lf 8781541985277836836906) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 126456722931776) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 1130493675550572552) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490139) (lf 8781397851398063046664) (lf 3490139) (lf 3490139))) (node (node (lf 1035927981531652230) (lf 954848888547278876) (lf 972888577166475338) (lf 1035927981531652230)) (node (lf 113263322349706) (lf 8265006136212335362102) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 1103478675795738646) (lf 811091) (lf 811091)) (node (lf 1138712) (lf 6493992581253686394892) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 1335429) (lf 85771236130844) (lf 8191264172823892541452) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 864785690750451752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 954863185017077814) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 1130512368456482842) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 1026920777309929483) (lf 7305703369191469744150) (lf 1663115)) (node (lf 106114751783085) (lf 1117009263874179112) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 954868680159297600) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 138001461477438) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 900805692213133336) (lf 7969903257133114802212) (lf 30238650343447)) (node (lf 106115691372719) (lf 9150539918246993887276) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 828743704423596040) (lf 3473723) (lf 3473723))) (node (node (lf 15101075613) (lf 136347495776280) (lf 972874283515314224) (lf 15101075613)) (node (lf 127007486173379) (lf 1032268) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030211084363) (lf 1130484879725854732) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342697) (lf 7969849198544423469064) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 9328869416) (lf 7969732111551181389844) (lf 2483101701)) (node (lf 11068532859376786243596) (lf 737320) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632900) (lf 105558217064506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 253959) (lf 9060728890) (lf 891795196571336726) (lf 253959)) (node (lf 65424633159703) (lf 8456585256) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584816600607743361050) (lf 954873078205808712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 1103500668712976446) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853246472) (lf 12214255640) (lf 972878685722574886) (lf 1261056275853246472)) (node (lf 12953575609) (lf 94566456573996) (lf 12953575609) (lf 12953575609)) (node (lf 107598678076773038304034852) (lf 136347898544218) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227975) (lf 7453160220494521352200) (lf 3227975) (lf 3227975))) (node (node (lf 12013854883) (lf 10469457948) (lf 999910180299456586) (lf 12013854883)) (node (lf 57730333745161) (lf 15033253984) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 1103492968776024076) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 8781623031379431981064) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 12214255627) (lf 7305793440084505690132) (lf 1105927)) (node (lf 8707709976289488437388) (lf 6040272936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973270551) (lf 6040420410) (lf 5973270551) (lf 5973270551)) (node (lf 1007709) (lf 134701315325990) (lf 1007709) (lf 1007709))) (node (node (lf 3288473613) (lf 116557561544788) (lf 999900282681540634) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 819749695282135084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1026930674659786824) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 1103500669249847366) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 1008906378532012056) (lf 7969786166841337839658) (lf 15944730714125)) (node (lf 15235326147) (lf 15033172026) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 137998105485324) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375445) (lf 7969732104954111623176) (lf 3375445) (lf 3375445))) (node (node (lf 1026915284114751620) (lf 819740902544556060) (lf 972885278631592004) (lf 1026915284114751620)) (node (lf 58829174317131) (lf 954863182198292534) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958125) (lf 1130500273425743892) (lf 1958125) (lf 1958125)) (node (lf 3359103) (lf 8781316788803793485836) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605864921497911300) (lf 15301959780) (lf 6493992586751244533782) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 1035937872303685672) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 125352782102586) (lf 8120901705) (lf 8120901705)) (node (lf 69826438225983) (lf 138000118644778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 123153758814219) (lf 765702103586127908) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 900814488574951468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123160269275294) (lf 1035951066443415628) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 138003608305758) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 1117002666804314136) (lf 972870984980430890) (lf 6375596059)) (node (lf 125907571876035) (lf 13422395464) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720617126) (lf 1130500272620437512) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 7305676339897124077576) (lf 3375457) (lf 3375457))) (node (node (lf 57727112241189) (lf 1035913683047907356) (lf 1071975465952804952) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 9150449851752004452406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 1130507970141470742) (lf 2007267) (lf 2007267)) (node (lf 9328754712) (lf 747674510937079820) (lf 9328754712) (lf 9328754712)))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9497992f51cd637f47418e1904de05ec98053038b962b52980c0930806026403192c301c24bec6c152ff9c2a05ec6fa52f59d064bd471952bd813205b495e52f5845e39aa979c285065a0b2c97a804925e54bf61ce8576a5f7012405952bf80f6031c95f86a0a5f30a1403682cb03e14bde3d786daa5eb0a14036832d05960214979ce3325e33a0c1038d82a5df085c53285cb14c14bb60de822aa5d70f141c752e9867a0b2c192468985620cbc96f40bd817a4b2c74d40bd8d1202f43348665051a095c14088211d694b9e1328065018e4b0c35d832f0d220c9437582b103c91a260c58688a5c7026405846878d0e1b9a970d2c32576072a96dc17b02451a2697182b125b602f41268e9b25c2366c0708061048e3a04131868906520684142816d1cca37b410092c9007a1b9c34586a100f63ad409882cd1c1d4b960b392b4a5c71a2419252e1a5b6014c91e52df852e496c0f252dd8f9a1b9a96dc0bd25b34b2c96a52d78f9e1b5a96ac6690cca4b4e12d825f013a0a0496752d184be4b3e0db822aa59b106c280473b8f9a1cea965c18b04f60d0419440bd817a3ad295ac09b02ad4926307860300d601b417092b4817b02f441048258d161a8403d482183160cfc19440bf83224a9a05ec0bf0196076474080bd04f63a6c1178e410462373402980af050a399406a82b1059a383c02981d700624a9c0b6882090471b343d786ec904338a4074817b00ca37b491e8d9b026200f410080e10d8f048c03d86c38d8e1a1e3e686a0864f1f3c36140bd90423ad419e8e9b031602f4193810b1c8207ec732868705960cb2410c18b06521a1e05e8327050a09ec7328e9b03f6042c72041d9813a076210dc09f2491086634a86ee817b28c451280bd032e13b478040bd945a287441381d91d02086410d832715a616dc2908821104620945128a31017a0c2c344832506520ac4142827b1cca3a6c0f286eb0d221aec34380c701be03846e68d9b258f012404246878ca64aec1f286870b5a1e8e3f186c58faa1e8a344c33f1d690dbe166812683c31bbc06386950d7d07661408226839748bc78040bd817a38a40bd8e0f020e3ad2085c1d9003e0782083c2cd017f0cfc19240bd82f202fc05e80b7064e2b4c04d815702b605940ae8167003a00c407180f71bda37347078043014e1ab435786b10d161a3c34886890e1a1b1496381db1c82072c083810b002e04cc098836f1df2366c1ea8ed8a58f05e406080b7258e0ca41978341052e3a6a962c09b25894b260d781e4a58f05e406580d9258e4ace2808f00864f0c9c95a92b2a58f060c0bf8e0f1c524b1607b815aa5870a5c960c0c70e164afe3e686b6a57b014405752bb8816101c95ccee724c63bc295ac0cf01a20cb2959c665256609ec2f352b3864e0c9419681971e024acc6cd92b51d6a0cf474d8201040e399495bd2b11c814ad651884ed14494ace5818084a56306d40f852a1889a045a581c6650c1617f4026804f0a950f4e9098640864f0c9c332860b0bfa151c2a283d307a248c45818b071de20f8c57f43d380b60f4c781860b0c060edc77384fb254215e21e9c3d31b354abe037835907494ab601092ab806a075a954c04f07a54a96341869f8fbe1a7c3e8c7d10cc50c9e19392a4a54f026c0ad52a59df2383c22e845f1e023b9c0cb92a3883e140290ac62524294a861658eb4864f0b3475a4325864e035419247178512177406b83288d3b1a7438b41c1837e070430b529f8c3e126c325529d8c4619da94dc4cf0a114a663129288a52f18cc1cc846aa52b18ec30f82e70c9d1a6e3c2869b0e660cd2949d24d006d4a463188684a51f1cb4389c7e10e254a36283928b8ec21f543c052898caa1a1234cc6990e61191630c8644a50f048416147bb8f7617e23b1c7c50ec54a167c88f7b05ee3d22369c69b0da51d7e3af876f8fc21dba941c61f0c954a0634c8715058549fe235927d8ebe1dae3f0876aa4f70a8c06d5279838a0a0c11252778c6e11f493ac12108d949ce1828676a4e31904937c50724db1f0c3e28782a4d718842a2867108a149a630e8473085e10fa933c01d00660e32932c0590729498e04f841906c20fda930c0ef0221497e088803103b90006003800104ca079c92ec29924b71b9c3e6870aa4b30c0c33b525781ae068a92ac06f0741494e3d786cca4a303340698036a49f198c3c787c50fad49360dc81bb0c2d492e03784190741492620d83f6a48f01a41eb8086a48b06240d052438846036a920c18d09f148fe0c481a2a47b01a404243d580d20f54043523ba45e48ca328c49d0ca148e630f8650a46f01a404452358a3619da919cd91096a365a918c09f06b60fc227dc41300de0f141ac83a289ef13ec06b84f6a45f0634916c5152457105427e522980d2104c1e683a287a701a41e9808687e310441f8522788260f341d052258cc60ccc3e987d50e5d488e31584930c894886263865907c616e425c86630ede487e3f087d0a43b0a0c113521b8c32190c29d92198f821e363ea878ca42f08f433187070f6a1f6225fc659098e0f8c25f52158c861a0c909c7bf24231f843ef520f8c3218a4241864482ab03fc0aa520d8c22181c2be8577050e07c2905c6190b2a124432352098c3218ac3225207886a10dc01b52058cb60aa418682faa407130c32c84e1086612e2320c6190c81) (ReplayFast.packedGroup 6 0x30e44b9939d0c1e180c656834905bd32b64b9939d0c1e180c656834905b925ce5238973195a384c1028e26995b4e741678e1892e7291c9f092cb12e601cc70d8061195a09e4153822d26de37bc0c080c9031a4bb47128e1525ea09b49f493eb88ce387a9f4c06d24c6388420380c70d721afc3e7877b0df61d343d8821f035200540f983ef0a9e15cc27685d71c5125ce4b98e1aa7cf01bc209835907414f9638086b58ef61ad29f1c24d054d4f862fe86030c960bcc70c53df813209349a953d9a596385a9e0ce1927b238449e092331ae94f6e9de8730a7834f049ce8b6517aa2de44a9830f0262386c1668dee92e726844b4830f12e54f669e0939d148e2d945ea8b791c320c3c70d82cb1c2607fc71353c1a73a291c70c82e717a64f649e08e26a7b34f6c9ec8d74a7bb06f413f822aa7b34f6491e53dba73a38645238953026237bc16783491c26080470b53d9820619a433385fd0c1a016c029845702ee254c5d4810513a14f5e38080170ef61a4a9eac27903e14f4e32193d18cc61f043ea87d28def1ed437b539da73a2d945a8831517a94f3e03580ef02554f3613c92b0a797081c708539da73a2d929e4c33d06494e769ce8b50a78f189432153c583164b2c05f92e50062007496a81d68ee31f543b8539d97aa194c9e19291273a1f8a9e1c4ed17694e763ea871b27394f062fe860b0cca16442a38bc6a77f17242f353bd8f8a1f0a9ddc6bf018d4ee670d92c51bfd4ede6fe93b5a58a38623b0c7d50ec14ec61158e6c97fb0cbc5fe93b119114ece03292c903ca4cd470a4cad9c26386c30786031bde0b9415c8bfd17d130e619e8e1897fb2ff4186831519592ff661c830f17f94ec61888be8a75f088c37e86fb0f7a1f3c375870d275b4b24188829ca75718bc2738684a7533af42048ecaa74b026c9d253a783220cb29d2c229044e00c406a92a6a7470ef4020807ea74308541a492e51b5236cc11a8e2ea73f061c97252c5831e4b120b5c09b01e205ac0ac539d85520c5417e47df8fc21f7c94c5377a6ee286a9ccce150b5238829bbc28d273236dc9bb8e4b03f608047198d832467013491e44f1a46635d20a4c14909e238929ccc28903164ddc9249399082e17729ccd22f27324c342ec80db2737006c91e5399944a28c42768eaea72f105c06d539584c6099472153939cf6119c73a53738816101c9b9539183260b34196538f840e38aa9c6c0f1017d0dbe035819306dd4dde9bb828910414e2e19f81a0a6fb16049319348a6ef0a349b14da9a6fa36a46d746919cee498c73a468b80ca09a406386bb0d221bac35b868b0e164dda973c09d0502089c115822d03524b9a9bbd37725914e260d7856103d54e1e3de86eaa70b37d46ed8d7b270704c4091538181c2037c6b7537f83f608046bb537d847208c471646a58f7a1a929bdc06b02594de66c892631b1d4d7e032820126bd041e0838db71be6062c410833f01b214040d28e5d08ba147472d537785620c94197829ca6eb102420693739cae498c72a537188ce140472e47198fc21c629b7c51d03494db607080df266235ba9b5c0d706594da604f83f2a6cf140473d40b3813202ca9b2c6fb263e0a629b1c6650bcd36a61178da8a6c3012c91b535f807a01ea9aec60f0c06062c41082e106594d6e72b85611db94d663e786aea5834b0414c535785624b2290fce131c4215849318e1e8f6f17e4331921f0f6d4d5634f8684a6a7014c057534d812e4d340328193254639ec0bf9353018e4b0c35d832f0d220c9437582b103d14d3603580e101be35ec9a68daea6a7064c9518e7b096a05fc04b8065258a08b434780c701c2037c6bd8daf268a0f349a1468f845a025c03286b90d761a3c34886d70e9a1bac0f481e70562004400a832d029a0fa4065815d014a02d46d753518dd24d3e3e786faa69b0124043c3cd010d4c4698886eaa697019499953499cae364499980e124b94d1e35b87cd0d594d1604c8049015d4d0e0358087268319a43338049009605da998c41126614c06204840d1db91a5e3a280c70d2e1b0234ac6e70dde1a2c34a86a10e864c0299fc6bb018d4cf606386b70d761a2c34886a10e7e4c06980807ea6771ef439f53398dde1dec3a1533780ca019c72a5335835208aa999c1af03cd4cc604c83f2a65f00c4115532d850208aa995c409081a4ca674792631d194c9e2d48353096a0fba98cc0950462037c00552f3a4c63b826dbd2f325aa076498c8db71cd54c8e207922f1cf54c7670f92631c4136de98e80bd25e64c6496a828503160ca419682d9264636da992c07b000a048a991cdfd046209bc04a806d264605ec03180df04620cbc1378095264a036c201930aa64b027c42d85a91d4d4c8e197806d1c324a9c95a801d0062057404281d71c66037c02292f12643029c14b86af263f1f3c386531da6323a0a98dc09f0822036a98cc28510414bce0c592f2a62f1ef4365531580da0212989c6cb26231ef435d530da61a360a979c28525e606d404c806d01b607cc987c60b0c06104c2bb530d841a3aca985c0c70d7e0a6c984c6950e214c1e9828e25030637ba982c17b02fe3822980c0090735002e134829725861c2c005806300ce1a2c6fa8e030df2498c10f85a91c094bd604980951c294bce142809925da01b405e86690cca095c0c58329065a0cbc16582d901b6)) (q (ReplayFast.packedGroup 6 0x32940c68f01012609c492d8e7b05ee293292dc17901ae0354064822b044e00d411683f7258610247754ca580c209c415c87b901c229b44eb8093030e05e406a80c90bf2329433f840f283938cea0d80c6994b4b84a02822d044d29b606b80d50bba153c15f81e893af09c40c3817901aa032461893b30dce1bac3e687bd0e161c9418d867f1c52178c70b80e105391ee60c382051c4e07f410082b9031a508c349c0d50bf20bdca03869306922fd4600814709c6275c0cd8bf68d2739ac9f48e328bf351545f04331989e5174a0b818728ba386c627811d0c1e180c17280d5031a516c05894611d3e0cc42fc8ecb01ae03542ee860b0c061a4c2be45f9830e386c04993b1023a05e406a806104e6103c2fc940d0f72079c377877b0d7e031ca1680dd1d7a36ec25a8243194a277e2d48e6c8f73158475d8693a4c63af425a8a6c8bf309cc03080e128290cc60c38e1b01264ec40bc80d5019201840cc8349281a038413283311d96103c961822d044e39b498c822f1b764d4c71a433184ca035c06a85dd0a9e079c15fd25b053902c608e818701aa277c0c680b126ba386a058c9df189e047406a80b1040a4d7476440b181aa04744ef945b189e183c301945d05ca5184058826504e6517ca0642b787460eac03f40b1a8c20afc15b93b101d2018419881e70dde1deca168ebd080e12d4058433181ae03542a785dd1d96155476440b19ace024c0bc80610ca61afc34986dd018e0534070815d01620cc400b872f06aa0d5c3ea87b90bf151869d8817900c251840f286ef0ef61b3c9e3813508ce3b0475d92631d7a12d461484e70a3a3082a30c26504e63a1ca2fc5e31d95517608e80d526b9516e9ae8ec493bf313c08e860f0c060c2c15c82e513be0634a1194588d6b024c13880d50192018417b81471cf608ac1138243035208b46e381e501ba00ec05386b50ddd516652b9457861e2932a11c2051dfd30c60c68e2493bf2ff415c942313be13b40c384671c3e498c71083e31829277ea119455061e051c4ef819b09c230c2a2ac4ed17d9313e08e818701aa183c3018e1326ba06341728e4d1cba313c65384b51cae498c2338e54994f508c186831118f1313e0c68e5d26e6035408e935d1c9a183c30182e5030e384c049817901ae03240308c4f1c8608ac1138035045a0fdc72b84b517ea0a9472380e104ce4c2a5facbf5194e0c546214c4f831a397406a811d26ba39340c38e1305ee515462784ed1885515606a811d26ba3934136818d1cba4dcc0cc94551c8e0d247255455830e384c049817901920184070930b28a708b4118822f28a336ac9a98e2aa89f0804a26c2051d31512e02b8110a8930bdc18b54478d4a1c3a058c0c9007200ec0588dbaa763035406481a9035e4ec2a22ce8127d23902a21c5dd1d35510606b80c907e550fe13682631d0d50f606b80d5080a10247708f01287715cc2ee54398b523baa0b5c03b007a36ac0b58dd8a86f018402083bd00f950d61f98edca86709d47405431a7da4ac4716542f9d7a50b693184671d754ac606a80cf25614ade15880d5019e4ada700c0d701aa033c064806124c60fdc7018035069a0d6c0fc8e010a9e50ae1d8839aa853153c0f954278cfe1752363c061264a1dec37781e50022001c363532580c21aa43679324a84b103c95d5311a62207a2a11cc29061e2f82a10c3f31dd5507e33f831aa83b031c18d941b8d7a50663d78726a82f08147645415818e1adc3e6870b0539504e197822d054d50461218da0a81f101c2058e0524c6380aa06ce87057237e2a05c27b274d4c5e074817b012a0bdc15c814b278e4c5c36c54098d7e0874380c77b0e01501e7178e69259f02749675405a80a38a29f4c1b727d104ae035812aa80b0bdc740540387ee3a3a9fcc17d01264fe29fdc06b01de4feaa00c1b704b54ffe13b8e42a7fb01ac9fdc18902511d163958744848702641218226a4c305b493053f9862e052c394877b0db94d1e9a380c6a7ef014c12393f5836e075a9f9c6b9018d4fc61a482f2a7df39a417b8e86a7db02749ee53e9813a090411452f9836a4be29f0c63f05dd378e0988de2a79b1a9435853c781d2048a9e0c2f704394e86261843309c212ea987c4e11a854bc603693cca5b3064413d83288d0b061c953802500624b1404d860f0c064b2c97882e482af025410e40bfa73a25cc0ab8685017e4b1404d86690c1e180c3328187254e4b9401292d905ca4f7412d92f184f2036c37a81f29baf18649e346f58bb24c3a342c15712e6026c0c392a725ca00c438d415792e64b1434286f51be2026c0c3815702ca375c09889528deb25cc9ce86f503ae02fe962860f0c0600c40da80bf05c94bb614783368deb026c00e818702b51a6634c86f48d0b1a145ea47c3861e0cca342ca4704161a1430c93c70f861f143988207039225cc962809b273a01c40c392ed254e4b94018871b274a4bc419b8b7927420d2473452f192e6026c0e4818725ca4a9c018871b15ad1a16523820712e64b149ce80710d0a4bb238dc6690cca097c12e827704551a169ce865317aa2f4c5b293c305ce2de419b830f0e5e1cd43ea87370e361fac17e85f10d094bb6307860305be4b2c9784dd38faa1c6a4b9d3c11ba625cc6568d7492e7291c4b98e17041a389a4b9d3c11ba625cc656c069009602124b9cd7512e6) (ReplayFast.packedGroup 6 0x2c49f692f5256205e403092e9018e1ae43e786fb05ee504410e822d281d504670680b1072e035406781a90c16180c2bb81f2a81f3834a2093b305ee061c05893ed25ea4ac40bc806125d2031c35e87af0e4e0e5c00580d5019e182c301857703ee0a9c158832f062d503603080c70d7a1ebc39386bb0f7a1cfc35c87cf0df60ec41a7839b0a9e07cc0fb81a905620874a098316a80738246f58dc701d2057c0a553eb98f212d49e5c4671c094ece05893ed030e4ec605f9353a73238a299ec5a907dd4c8e0c4818d263337d4980c4671cf54ba61369432a5771aec3de873f069a00d403083b128520e6a95bc2b103e14ac6706840d081606347804e0d8bc6002a6afc3f71ced0c660c6818b1d8906ce9748eae8017002c0d9818b1d0d06ce058800b01ae035406481b326563a6ca1d8e8d080a0fcc74741b381624fb40058e6904da061c70b82f71aca4bd40bc80d701aa018432980c70d721f3c36b86fb0e9a0c6474692631d1e0f9ca1d8e9b0b52322463a822304420fac33d84af096e06c60d981b108d317043db43e784da0bdc009801502a20f9c1114319830e02c49f692f5001639a4136817900c2031c35d87bd0e7e035c0648e99076e0c641cd834d06a6500a18cc0d701aa153c2a99442846700d40f8400b830e02c49f692f502f2035c06a800b0bba153c2b9823304ce06240c6831908d2293477f84671c19293610683b7057911a60c380b127da4bd4133817900c2031c35c87cf0dae035c70f8ee11cea380c17b80e902a212d49b48edc8633035c06483191dc2101ca1a431981ae0324205840528410af6030933c8467063400580b101ae03542ee85730312062c6ff8ebb08ce3b12005c18701624fb497a817900c2194c6db8df1260208cc05893ed1b6e37c4234800b0812357a005c18d016236dc9f68df1046611a40c392f502f2018406386b70d7a1f343d7870b0e4e002c33f8c311cf60bdc18b82b125620af471f400b830e02c49f692f51b6e37c40bc8061018e1af43d78727031208cc18c800b1bea0bdc6f7400b830e02c49f692f51b6e37c40bc8061018e1af43d7872704660c6c15883190d6e1f3438586a1031211a43348665001650c4958803f040e095c14b807b1b5204c495e8dda8017061c05893ed25ea05e417b80bf042e4ac49e5800a88d3061c05893ed25ea05e40308e81280a063478092bb018e1adc35e87cd0f5e1c2c3938317256e0af6103822f052d08ce05893ed1b6e37c40c392f502f2018498c82331c5250140c4818d1c1e3c0407492bb018e1ae43e786d702a212d4778926308ce3b9a119c061030e02c46db93ed1be24c6497a8179046611a42d085a90b4e357c06386bb0f7a1cfc52682bd186238840c4926327d637ba526cd5f0cfe172c0c680d701920184775926307ee3b841a6835b1499357e2079352857b0bdc63c818701624fb497a817900c2194c06386b90d761af43e787bd0f5e1b5c39f8727063a0ac46af8189057a03a40a584c908660ad2700c22f15e10af60588e011c090ad615e82b50f6d357e06b80c907e635a2234d2f502f2194c70a8d63264606240c680c71bea39ec35c86bd0f9e1ebc36b877908c6119c34844638cfe03a425a85a50b3e05440a684f505ea133c23484630f6d08ce97a8973046606240c68df51cf619fc2338d3d096a1a42119c17901920bdc644867b0cfe08cc6af86fb0f9e1ae40639353881a0634536531da4c63baa6afc221051e298a119cc750ca6102425784b7018e1ae43e786d70df6088c1108011036606c411682310466052c3db815d016a357a98cd3ed25ea05e43299301831a386c6b38ecb1cda3b140c48c211bfe031c07486b90f9e1b5c37d874d285e16a425a83ef06aa05341f68d3d002a05441ab84d50cf2087c17c92f384661eda970d3011dce101477841959d8a06546ff525b8d6e031a716d3311d7937c6a1f82671cd902c60c480b0994b4bd470a81af03c1313e203840b26393086203840b1d7a30069318eba97b32f6413982751c992f6673282711d9529b69798eea949b50ac76a47b9896a3a3a15bc6a1056d1ad62bc83a689e739b473b867f096a34ea15dc2bb05661eda198c5a918e902c60c680b1030e05e406a80c900c237bc6f98e0901260cc4a0784f31bea08ac01a81b71be207f435a8e0f04e61ee40f080e101ba50446fc47b981ae033c2a785610752380a35ac0b1030e37bc0c68e090192035c06a84f31bea08ac6f981b71be207f4a078331012605e403085dd0a9e275c0f082710d6907860f081e689e702c40c68e09281e37cc19881871bde024c0bc80d701aa018413587b91c1e17742a784f303ce1bbc3bd86bf018e275e07085e31bf11ee6058818d1c12061c6f780d52882381425a85a91a7a19fc35ad35d1bfd13ce1028e0c8663035406481a9035e08ac6fa40b18c1e180c08e8c4f01620cc418582b905ca1ee44eb8a4d09e603740c682b90d6a0ae413880d701aa032403085f905ee1a4c0f481e50a9e06a40d585dd0456501c7168e811b5e19fc9ef819918011a4e0bc86eb0f7a1c9418d84e709da2fd40ce8c2089e70ae43dc89d7012609c40bc8061031a1ad434981ab03ca1bbc375877b0f7a1afc39280c709e60c6a35aceaf1d2a0d245fa86b517b1293662780b106620ae408e860f0c060c2c17287b913ae09c403080e114da))) (q (q (ReplayFast.packedGroup 6 0x8ac72b8031035206dc1398e3b018e07f435d87bd0dd607941588127065a50ac15c8ebc844302e41108d5f012601847758ecf04c209f4143828905063a5472e8ec51cf603840d7820102fa4ac47708ed507ca4ebc6444ed580c2031c0f086b70a9e1f3427d86a11daa4e8c77f52b1880a07842ac8efe9d9f105c1108eeb1abe024c00585e31d2a4ecc77f820d1cf63b3c982806b1072036a767c263041a03842ee854f00c21be4770943b1cba06bc99981e10dd60f943de86fd04451be6070840514990afe10082bf2591154619e8eae8443024c0bf822104c209f414382890aa24ac47438e4d264e3b222a8c22101b2032c25684b3096a05fc6af809307e615422abc0e101ba36ca2a8c283050e09f413080610ca635a473b8e8f1cae03840d782010bb63bb49938edd09f63b3c02083bd00fe1a843e686e70df24ccc0f2821d0aae154415992f2a64f03842058559149902c605880c68e2308040f04221896a05fc049800b00c2088420b85dd0bc6153c9d993691d7a39dc7478eed06520384131820d065e0a7438787110f7a1dec37586bf2666031c72b840b28763b7241bd2cb1d1d088625a8d5f0016105c2ee854f276608849b487b98016105c2f193b31d1e3bb410687b9106e036a3dcce8f0cd219949934221896a05fc04986910f72088473f840b01ba099c52653b3813a08ac0139318a64f02646e0825b0462214a98cc09d01b53ba607181289abf357c98c80d105123ba47625319a6323b144108eaea6330bdc7748e7b004e008c1154ef98052036a6afc0b91abd368611793769abf357c25a8ebd051220847534d5f896a0bdc6d08027004600a406880d30456357a77ad2cb1d293ba600582f71cf63b0604e8283272d368625a800b05ee3684706809d050637fc76e8e2d8826036a6ffc09d050608ac01a841d07ed368617b84b5072e105c4eb93691ced275e20b860b0c0602749ee828308c715f42ee40b9813e10741f940b18d761a9403f400b830e002c07080dd0162385c6d293310bc64eca058c00b01c202c406b80d50316063405c936908c625a44eb8da11d8a3bac78082f7066136864eb846301ae4da40c58da118ea31e46ff867f283537fe2318da118f2035406b80b10016038405c89690312383c22e84e71df214746374da193ae062c0c482f71bfe368422e8ec09b43062c06b80b913ae0bdc6d08eba93af035406b80b10016038405c896908c606340c5818927da033c7368e751bea39ec740867f08ba39e41e58cd107420d6473883bd1cfd25a6a1d85e31d19118e00580dd01ae4da40c6818913ae118c775896908ba3ba24b4c0b901ae4da42318da11db9118e05c818d0162002c07080dd08c650a49f68e0d03164ac417b818913ae12d42d48ee11c5a3bd409a89689c5b035c6d0c3cb08d3147421640b9831a062c0c4800b01ba02c49f6846901724c646d082f718ea31e499185a90cfe06547168e08a6473c042338e0e9b434c9c76240b988d206340c4818b0016037407080b127da1ee44eb8da105ee38b40ca84b501723a52716c4672662371a0cacef11dd619fc9f540b981624fb400580dd031a1ee40c58da105ee06244eb80e908d202e40c392f501aa0d4c25a8f011b8e16a40ca8e3f27be06649f14da19d8a36ec25a8e2c93af50ac9988da08f7339ec6d784b5266239da234c18d0312002c07089d70bc6119c74a44638bc636cc74a93310f7108862f18e68832b018401f81ad27ae088a005c0b1030e035c06a81950016387c931943b2765002e0ca800b030e02c49f692f502f2035c06a8061044206240c5818d2842504406386b90d7a1f3c3d786d70df61d343bc942f2876118c0a694232645118ea1792630ca6118ca16940f01d2054417b82f91ace3b1475e85a9267a0fb469e801506aa0d5c26a867908d2087aa16ce0f285a3b2a231c6531ac639b43488df51cf63a0433f84631a7950be7018e751d7650b607482f702a1508e0a6814f01d20bdc6ff43df87be317aa07cdff1c0a0f9c99e46c1879610b21f5c67f287108ce36080c684430654005818701624fb497a817901ae035406780c900c206240c5818d25625084706941105ee031c35c86bd0f9e1ebc36b86fb0e9a1c9ca11823324c650a4a15822101d2052a110c2f70ca613240d88eeb1ad212cc33f8c89281e0c720d8c4c905ee194c2d484b5096e0f9c644822104460fac6b5867b036150ae70484b51c0950a678084b5257108ce9f68e0d05ee3b9c77084b50cfe3b7418e83f7056208caa11c0b101aa035c0ca818d019250ec77084b528695086a10826d04de3aeca1d8ecaa8434fb47368e7528764ba21eec3e507ba319aa0ec69108123a0295dd2e9257550462f194251dc250f498e52b19d763b1493184b51d79383634884b51cf506560c380b127da4bd40bc80611c1a4ac40ca8e291c2a504413780c6a83716a475e532381d237d20cac1952646062c18cc319264f119c6ff52bb9cda09bc7654195a6464ac4706818701624fb497a817900c204740c981951cda3b2c13780c70d721f3c3a692bb264e3af295dc18701624fb497a92b102f201849918e0d1d9639b413780c701ae035406780c907ee4aec1ad8eb8a82719fc18e5411a5623834058818701ae035406780c927660fdc95d835b1c39503e2d085a705694c8e05893ed26463834a2093b3030e) (ReplayFast.packedGroup 6 0x393404980610822104c20b8ebd1d762f6425983530ac2031c35d87bd0e7e0e6c1db8ec887d7051400583eb0806140435a4d6988064da497046b58806178ca128f01081a102498e941087d722e41f5455d854a089a1f5c145001635a42f183eb1cba399433f8c7911e223d406d82f727fd0fae0be809300c235a42f18bd9018e1af43d78779028a15741cb926325721ad417b8c7507d631e235ac06f00164cd4037817d0bc60514005860b0c0619fc47a84f501b609dca1883ab0d6950c60a2860319a20f2c73c928308f634fa95cc17d0126018406386b90f9e1d3437d86d7028a157c95c82f7035e0f9c1f488af029e0874052815d045a02d46e6455d97b20514005860b0c061604a08855d0ac223946398d3b05ee508e33f9335a63239ea2aec6b90f9e1bec36b817d028a024c3298f011ada157c17b81af18ea31e40a78151043a31cc33e80e701da03ac11685bb0aba1edc6f68161257a37326b4c41717b235a420993ea9ad305143058603072e160499a8e5d1cca19fc6b48d3aa66b05f40498061018e1aec3de86eb01b203340a294230ac231cc69d82f7062a19fc73d933503d5508e0be809300c2031c35c87cf0e9a1bec36b81450016194c7808d6d0abe10440ca82f728430f9c63a941b98f2053c0a883e90b4616ac33e84d501da03ac3db54119dc23b9c33f8c7911e20bdc73a931984ee4c62a07c061018e1adc3e686a100fe001c0f053eb828a3b8472a8ee70cfe31e417b8e7527d238dc0fe8aa6a7af390c0a48daaa75f39942ac8f02a72336ec0a48e6ca54300cc1fa4145828a002c9508500a60b182c301826108c54bce04f83f6a493492406d52a1882a051277cc26904e6391a77ac5cb18c93b56036827901b53b3e74081491b99394630586031ca13b2e143943a9cb7396c2804e6b80c2153ca2781e09cb7107c2118ee69ca309f423143f3813e106c1f94e3f80161402715c09d0d721f3c34686b70f9a1a8404980610456007c01881a9036e38ac01f8207002e01fc07383b50762376472d92a11ca122e6005922c8d1701842b081fd03c1157e35d87bd0dd63a0404e93dd1cca0c2c5ec800b00c2511413b81fd035608ac0f2802700620ac415c81271c1d156e15c86c68aa30e5c20289d71ced0f8613382711c8d0ad614193b28487002c110c4230a0105166af8221056a3c04005860b0c063bac0a280e101ba3a546e392cb01323b140a48e7b0b520bdc45c824304f2036c2098ee10aee3bfc2a98c8084873c0472e82430aaa3bfa121c60b0c0615e4640423b9cba3c0430586031dc216040d9c5611901052613b8242828b088415a8f011dd610240a28ec5036239ec2d481491cba06cc6db414984420ad478081b11cf6024c0a0823b1d2a080455f868b0292298a11dc00b04f6154419441b18016018404e93dd0502076472e822b065a0ca41168273035206dc158832f1c7e07f40f286e70f9a1c2c14b8ef4828b088415a8f010812024c030817d04ea031c35c87cf0dae1bec3a6814527da39ec2d482f70362088c008814a828b088415a8f010812024c0be806104ea031c35c87cf0df639740a28e7b0b520bdc0d78222828b0ad472e82211e021024049817d00c209d406384af096e051474a8201013a09d406386bb0f7a1bac6b58653258208b411481a9036e07840f28e3f0abe156c159823b0f6d051604e86b90f9e1a3435b87cd0d5a0ad4049806104ee090c113822b1b8e08b40d4803b056e029c1f08145002d35a62a98e60856b357c15a4107820e392a45fc09f117d357e2089368917f10442d3cef907ed12ce05e8eca895b4e4c6fa93911cd50aee29881da856f00ec05542b5896a0884a12817f01263bc415b88bf1cee0ad475e828504f620dc97942b5896a22fc73b82b704c203441108ef11ad212b4259942502fe024c00580610ca60bdc33f8c890b42169c15d82791d1e038406386bd0f5e1c9c18e82b1056a3b3a15dc221096a3bc433f88bf1cee0bdc15b826101a250940bf80930016018472b81af0576031c6af82b105723b3e096942a9abf018418e87250f7a25b4375807303c90aee25a8e570cfe0bdc64485a70b4235a425684b302fe194c35e87af0e4e0aec18e48bf84425094049817f056e098403084b504ee3a3c07080cb27ba395c77882811d7a19fc35f85551dd91afe06386bf0ef61ec42ea42b7844212d477884ad096650940bf80930016018415b8e7704de3b3c45f8ebd106e031c35c86bb0d7a1f3c3de87af0df61bac3938d5f1da920de0708836917f39dc17b867f118222fc06d4ecf844212d477882b71cee09bca12817f0126018476780c701c23a3c9658ebd05ee19fc2098edd0dea3bb42a98c849d9f088425a8ef1056e39dc137800b0d761ef437581951d7a0cb419482b11d9e395c6afd2cb1b6d065635e87af0e4e104c76e80d31de209bc0bf82f70cfe0c740ca82b102590ade11084b51de250940bf8093260a357c15b530581c2037474782431b814bce72b8e8f256308043454ed584de002c72b8ed51d7a0cb419482b11d9d3b5672b81af04de35a40bf80930ca60bdc33f821d04460c742dd85a705750ade030809d27ba08ac72b8027006a06a40db82731c76031c0fe803f0d6e07843e6854f056e4d6a767c06125920804753833d1d1d357e06980cd044212d4778942502fe024c005806127ba)) (q (ReplayFast.packedGroup 6 0x1a3c0a2824305ee154472e820114bd1a3e076855126e6080412182f7028a297a33ec23115d1154600980ed001615447469329080e35b22afcca717e915460768013080a102c74783f31d29090e076800b048650940e5840d0812157c53642f9a6563a6a121c0ed0363002c0d882f90d22101c1218e7a85f3102c2a883f31cf506c620182b4820f0ad473440ed8026051417c80ed11ce02f46db867d0362041c256c06100e2182c3018a5f154e2a942e582170b524df455141b1802603b44738db70cfa02f417c81450126050400580610c16180c0d88d651c8608045538aa50b962a8c2c083970d224d3497f80c70d1e4b020d8c0ed0026239c6db867d017a024c0308415095a031c0bf81b0895b002c07680d9065a0ac4194832f05f2104c20a801311ce36dc33e84ad08ca275c72a446580c2080423248e781da0be40a2800b00e20a24196841711ce01b4165930d107e036a473c0ed0512002c17c88e704c62934194832f012601849178e611cba08340bf9414949b0be44738263001603b44b4c289065a0ac4194832f057f018415f48e7801603b4144832d082e35944b4943b05b21404473496985f2002c0768289082e359473f820d0bba153c05c8e77065a0ac4049814100c2182c3018e43245e15f49ca8357269a4c1a076ce2b01da024c17c801312d24fb46f882871dc23be420b85dd1d96153c75d8a4d1d913be6143806d028a002c17b88af272d3b8614393ed082e1774765854f1cea293473f496992d238ae00993629acf06a4114822d2581275e06c84111c560d4c72b496981da0be4009809300c225a44eb943f018e1adc3e686a11ace3aec7268201035e39ac27d8eb927463b226b3c09300c2031c35c87cf0df61b5c17c814505ee31e44578151029e00440ae821d045a08c411794511803018406386bb0f7a1bac35b87cd0e1608049d649d7882e002c4eb82b51cd9275e076841705f2024c005806104ce031c35b87cd0e16359c7218c0104020a7473f832f077e4dbc73c496992d2004ca1f82f9028a024c03080c70d721f3c36b86fb13ae393417b88af02a2053c008815d28a608724ebc6bb0f7a1bac35b87cd0e16018410092c926660ac42ac829d194e3b224b4c39705f2105c4eb93051cda05f460083b71cfd0be6009814500160be44b48e9b1b6e391c5908e8d26523a0e2098d651cd216a4a268aa49acb0a049d94b219b6e391c74d86690c16180c33283970ac2160469c8c73154607f46b282150b52085c7478b212662096a6b2ce690502501a4b4c2f90026024c0058061082e0a2474c93b3065a177473482b10a9e35944b48e47245e08141358e9502fe0d5a6b2c00b0512105c2ee832d0c16180c1cb857d05963a0a17cc01326c6004c743817d1aca4fb417c4d658026105c743817d1aca0514049800b00c2194c1f080c70d721f3c36b86fb0e9a3b8499482b51c7e39a49f794211d293b860098e8702fa0e5c4eb82f985f239a276cc2f705722f82083c201020d35b69518e949acf002c15a48ad8cfe158469d42f981260184009943f018e1ae43e786d7042a051400593ef115a054407180e905f130060498061018e1aec3de86eb0d721f3c36b86b70f9a1c2c35081451c8639b4100807f000a001c0a881e5061a0a724efce9508ce37e2473d3931be91ad674384611d3519f65ec8ef90179119606c80cd0456089c0d4822d25bd0be60948df880270514005828d05f201b49f682790026100c23289690cfa12cc06d88f50b9e23aa33ed425028a002c198855fa54635a2232c279072e22fc2f192e08027004c96580eda45e0faa009d2cb00260be413c93ed00da0a340a2800b08ca25a433e8c0101da157a33ec4b3117e277c06d455f9d0239b433f88f501b5119620a841701d606542328461066111962098eba88c30bdc33f8c78832b105c2098ee681d7104c73a4013a5960be413c93ed028a024c00580610026178c95d80c70d721f3c3a680eb11ce024c03082f927da09e400985e32576031c036814500161184076c2f7115e036a009c2f927da024c0308013082e4aec06386b90f9e1d3420b82f927da105435a401385f209e49f681450126002c03084172576031c35c87cf0e9a004c075ce6d096622fc33c8ebc8027024c03080c70d721f3c3a686fb0dae137c17c827900da0514005865308c20bdc63a8c79281a05440a7867f0cfa3b64009801101da03ac6b69231043a06542dd85ab25720fa2230c6bd0f5e1de435c87cf0e9a0be413c93ed028a024c00586530abe358c33f88bf18f234f427a846508c239dc17a85a50b3e0d4c1f484cd0f6d277e4ef8ebc98034fb40a2800b0a020cc67708e7b1e02498c17b83311dd5239e35c87cf0e9a0be49f6800b0a021ad60a280931e0239ec6af8eeb0cf30d4c99e43ed98f2139c63743eb82fa05fc76242f9a5960be20d8c1b11cf50d5e98880c686ab09ac96442f9828a002c1f582f90806178c9d488e718010be61f5800b05f248b476242f987d6359c72681450126002c030865302fe1ad42f18bd90966031c35c87cf0dae1bec3a688e71d7601bc9318ebd13be036c13b8e6d035e16a499e8c751a7a087c1f6801306aa0d5c17c86790b82053495cc4d50f6d277e04e89df11d5239e2598e4d0c16180c1cb85610b0223944738d3918e6036c13b8e6d0542085c59046b587d6) (q (ReplayFast.packedGroup 6 0xfb4159806d050e3b2c70f809b01b50ace20b88e7082e002c28082b2856b287c50e830f14610ace07584170566026c962800b0aae056c01280f107e20a0c1f08061056a391c721816b1be6376472e809502624dcc0638e610d6e083441242b581d6105c1f682b301364b14005855702b6009407883f1050600cc1f082b504020f7c2d183a9096238143638de88b47380c3638de6896306bc04a80610a9e39ac99984070dde38246f5877b057204c499242b581d63a3c7468097056a0ea21f8c00b01b50f7e6ed86c71be90ad673483df035e39aa159c3e10026002c7108e130a02004c00582b51c2a06bc05f85a30b56025c70b820101c23584030865301da389462781e1018e300435d87bd0dd64b0496482170c6a0acc63c84b109561eda1f6c41700160fc404d815b004a0fb414380da87db105c1f892c511ce03ac2ab809b0016056c07883e107da0a0c2318e8f1227395c7028de904021b1e15c81310d8d239e009800b0a0203b22abc00b25ca155a231c353080a025c1f0800b258a018406386b70d721aec3e687cf0f7a1a8434686eb028a118c39dd3711be5118e04d800b02b603c407192c500c206bc00b803d1bbe374410082b92591051604d800b02b603c49628e691bb637d40a28e4287e3105c07580131c2e3884133809707e20a1c2ee854f1c4e1be491780ec87e303ac0098e17001614040098e13012e099c0768e25264e389a1f6c3970c16180c231434da87e37c4734414582624d7a075c013017e002c2f180eb1c3612cc04d815b006605142d4819587e23af20a2c0eb028a09dc73640eb8bc6002c075819527da09e41f69369029106560758013001606541a6809f24c60fdc70f803302b50d360ca85e317b203ac005860f0c060d3496283ed05ca140413b92c5002602fc076868b0d9a1a445368e571c0a19fc15c8bed042e0a8457146cd8136002c0ad80f101c64b1400980bf00c2025c20485a91c86376c6fa81310572048c36687af0d7a031c06e92e51b5d1a2e00980ed0136002c0ad80f101c64b140308e811e02239c04a94250d9a1ebc35e868b018d0d36009800b1c3e05240379318832b03ac00585010c06178c30583970b022f64075801300160184076819507b6027c1fb8033069a0d6c9538e1d1c52389490f83b1081a19fc1cd89130e7e1ef435d80c701ba4cc46d241958c06178c0758013017e002c3078195258a0fb417282770aa21cec2d48911a7963baa39dd2c526451a2e06e873a832b180c30583970b02004c0058e291c2638940a4867f0ac2027413b891101b5052600993b081d7004c05f800b01b205249f6868b01d60652345c0d901a6178c9f6868b019a002c0ad803103e6182c30183970aed1a2e00980bf001638a445f93988293004c20a80d9019a02fc0058149032a1a2c0ad8031045603ae07585a9117e104c76e468b8826387a0a4c0d9001622fc00980ed0bc62f6406c80cd017e002c307860302924b140ad82e50062038c078822b11ca03742a8873b0b524b946e045518c06182c1cb85811cf61ad42a84149880603640668013017e38a47098e212732025c9f48149045638446d281a901ba1a2a472c403002602fc03088e5012a031c35d87bd0d96239c2d48e571c0a1ee46f448e780c2383c6f687b91cc9239620180d9019a018403881b11c8637d404b82b9018e4c4c9c248378302383c70288218b5237d23dcc2b927051cee9728dcc8d6b3a042b08e428aa33a047218df50cfe0ae461b44ad8ab2389a1f6c09b02b6009406d42f98e761a820a2c0130016386c736809b028906c6009800b1c4239dc0a2d32f02b503b60c081851c124b1471240779cee4fa471d40138016051400980e100ee03b42ab8099266220dc08380bd1b6e2c847238e831d19041e144841710424922076d2cb00ef004c0708145020e06c403b922f0d6a3a5203bc1b10016051408380ed04f222fc03b84b31d7a16a45528145002606c408380770966002c0768279117e3af42d48073131901de005814501da09e445f81b105ee31d44578ed5082a01dc230943880ef002c0a2810701da22bc76a84151e02297c009814500ee315421283ec81db06c40a2801301ba041c0768dbb096639349988ebd0b52505c55242439c9a12cc30586030b023aec2b08d3881db051407681b1828a004c07081070362155c9178e871d3639a404c8e9527ba19fc7238aa700260384a2641b1828a004c06e81071d9e48bc9c881b127da39ec33f899100e62a9a0d8c01301ba4f5c91781071d9e002c0a281b10486504403793350cfe23d406d8277154e081473f42438c16180c1cb85610b022394a118d3a83630514083860b0c06104c2c093eb0ac234ec0d8867f076e3bfa0d8c427199d041e20b85e3002603840058145020e3a1c076c2f714be004c0a2807312c9004e0a2800b002603b420180c5048606c405e8db705f210349ba8d65283a080425641b1848603b42018013028a002c038828906520cb419782b1036202e42a8806d059648bc06d83df261a20fa2a8c0c5245e0f7c15f93731cb90f7e74784071d29090e076814504860f7ca12855105ee31d463c85cf0395154607683df2752498c6b443df848603b420185511d960a1c05c83df1d76101475e43df8172051417b87b907be31d22a8c0ed0806002c2a88c210d1f14047624551a45e) (ReplayFast.packedGroup 6 0x12d47574013843a00440d781511cae12d472e400b81d6004c00593ed017a0fc497292d501724ddc9e28da88173004c07583f11b6e002c05e809b050a01b419680db08460b6405c8df903063a5205ec0eb0742004e075800b020e027c00992c502b600cc1fb80d926b9004e083809f01e202e405b80c101d6004c0058e131c2e02f470a828106520cb4115832f056200d423283f6817b03c40098e171c260804083926307b603ac05f860b0c06051405e8581243e4bbc515933125a9051605c80b7018203ac0058968820f03ac00581070136056c018932d020e026c005815b003a00c407880eb002602fc0a2846325ca4b549bb81d71b51051607592c505124d72083c0f1017202dc06080eb0026002c0308e131c2e0804083809d03b20a04115822d06520cb40d48688820f004c05c80b7018203ac005814912d2385205cc0eb020e05140b583f1017236da0a2c14501d505ae083809f001605ac0ad803307ee03640ca416b820e03c493180eb0026018430586031c26387c70b820104ca072c05e8581081a1584652884725cd041e0758107028b05ac9658556820f03ac0a2800b27da06c41f6809b07e2041c6db43ed81d6004c70a826327b106c6075814500160a14036806107da026c0ad938d01c6036c20184ad018e025404b81b0895b03ac0058285065a0b2c15880610d761ef436584ad1bc6048a256c0eb00160a1419682cb00264eda1f8d2cb01d50fb607581450743002c142832d0596004c70c414581d6183c301814502d64b142ab92d928160cf4170416b81c203ac00993d8828b03ac0a2826102d64b149ae416b81d6002c13083290026384c1328c391c2d0516075800b02d6026c0ad8031265a051407880eb002602fc0308071074202f4231840d08124dd42e685cf0d220804532821726910e860a2840302d6026c005815b004a03ac159c28901b505160b580eb032a0a040a28095012e39da0a2c013017e03c4075816b032a0a041448463017a018406386b70f9a1a840a285a92562395a0cad2c526ba03aa0b5c0f10026385c7108e1302d6101c9178e2482d708040098e21012e03ac0058061018e4b9c35d81491c2a1ef414486eb26ae0cb2078c0eb0026002c307860304f60ca4196833d276a0b82075c013001605ac70d809b02b600cc0ca801302d64ee470d809b0016056c0788de50262038c012803101d6155c05f8097056639349f68e6d069a16a4259828707e20e8403083ed018d0fc620184051d963aea1f6c0610d761ef436592b702450ace009816b27720acc1d0c183245e3b12159c0eb02d63a1c00993b91c36026c005815b01e23794098855726be1a843e686b704ca025c03080c70806101c347416b82d60acc0369263013e004c00583ed0742387a1f6c09f00160fb41d08013001637bc20884670a0238921f6c00b08224bcc0198128856705ac009800b05664b3407642b381d60f840b59263013e0f6c009800b05664ca470f8e5501c24b140ad820101e2168a159c0eb02d6027c00582b307434a840ad42b387c2072c1ed801300c238a470b8e13243e1034070820108224bcc1ad8e1d0762503c34a800d03cd072e93180130016018420e8dff25e600cc1ad92a71c3a385c70f8e131c2a01041d880e1040201fc35087cd0dce12b4999416b802602fc159816b27da05249628837056605ac9f681490136002c0ad80f101c600cc01880eb0aae4b1497483ed00c2072c76e8e051bd239dc01e8131012a0e840638403284a140477543a180da018435b86bb0f9a1ef435086cb00fa048c1d582b10741072e159816b27da052404d800b02b603c40718033006203ac2ab92c5002602fc23192e907da018404b81cb018e100c20384092565072e00980bf27da1544036806100e21adc35d87cd0f7a1a8436581cb0b5239d46ed9385007a04c4158807d07560e860f880d90741072e35b87cd0d4201846f6803d026201ec1068f0282d70fb415980eb0026002c5ec85ab258a05ac0c080ed2546380a0b5c0eb05660fb45ec85ab0136002c0ad80f10aae4b140b58913265105ae1598bd901d60fb42d5809b258a155c005815b0062038c07883f10d1605ac2038409039505ae9d2822d012e026c005815b01e2038c95a815d0aae4b1403080c70d6e1aec3e687bd0d5a1a8436586c7096205ac6f98dd9014e04c46d5807b048e4e3a258c09709611b1e0308df91bbe1ee4723468b8d9a38fc34545ab8026002c71481491c2e388470f8e13012e10242d592a301d916ae10080e1013a004c03080c70d6e1aec3e687bd0e161bac2d58def0572359c0f245ab8402038404e85ab006208a411682988b57002c037812887db0acc1f693ed117205249628013017e24442a893010b524c8a2a8c8211c1d118e7478e690b523a6a1f6c01307da03b420a88e687db03ac1598bd907da026c005815b01e2038c01892c50aae0fc428082b317b203ac1f6809b258a155c005815b0062038c07883f10e760acc0758bd907da4b142a8860f0c060b942ab839725c2118c4ef93a5096308b42584551812e2442258c20100c24b02231c3ed01364b142ab800b02b600c407180f107e20e5c970806108c615443458e8f012a06bc9ad871087e3036411588e487db0e5c301860b0b02004c7148e130ac2004c70b8201117238941efc67f15750ace009800b082e))))) (q (q (q (ReplayFast.packedGroup 6 0x12438d822881d7002c91e8d7e818301dc043800b052a0f7406080bf1af2390c72e81b100261182060c0770cd2021c30786030cca06240cc82e501e20cc49198257268902fe03b8087052a0f74204860f0c0602fc06082e503660cc2060c409017e02640438077051601ac06d80c1032a0bdc2d4801318e902fe0328077052a021c1f0817d012603c40d88daf017e037c20980eb018d0f7600586690cca366c74094051e0248cc25a82571c8208bc5744295896239a2149ce651c8201940fd92c284870c3c60a41499886312c25a85a91e01041e04e86690cca4b441134087848601dc043809d050608ac0db81a9006a009c1f0860f0c16180c06b81890bba0b942a78149020e06340c4800b1af213c46cb937f1ae6019465381e705721a4a121c08704770274141822b004e4e5a0a4c035004e002c30586031afe041e913857c810f183c3018107010e395c73b8189031a0b94702823b1dd5021e08380d701aa177406780770c1e182c3018189031a0b940788243010e0522121c18d0312153c1f08e691c8639ec6fa8065096a0ae473f8ca70d26080c0f440f180ee03c40d884b081e319a4332825b0c1e180c172800b1af639a47218e7b1bea12d415c80f115c1021e02480870af9041e03b83e102fa024c00581071b22395c73b8065035e0bdc0d9821d9cee3a3c334866504b6370411880df15d2087457886fb0f9e1ae406384ef245e3baa083c077245e12bc25881b10366041a009c4b105ee48bc1f0817d012619a433284b51cba019400987cf0d721ba439183dd018e090c1f28293052a4b24919831104ae2bc21f2c2f7095a312a121c069245e0f840be832f28920ac409682428027024c36b86fb07e2004a083c2f7245e01dc1f0817d0126002c6bc814909e2365c03281af080e041c3e786b90dd21c8c06383e50abe310c158829525910f9603582f702fa024c19794490562049c07181510db61ebc37f821d0522297a0d8c2f700ee0f840be80930cd2199412d84b3036208c406f8ae910a22bbc25a83e51cba031c0d794088967002c278867d1add12c617b922f001619a43328d7f1d2a12d4457923304ae38bc574823525f636ca257c00b1af601a49178e7b095e068c28e8e7908ba116c6fa8e75025200cc91344afa68248f2256c3e3187d118e35e80c687ef2ba41f18ae687e308b49a292bd02ba37ac073814a8367012491e41b18cd2199412d8db31b8e12d457480f1a46636a203bc00b01e2032406a80771aea178c0e5822b003e30c40c492471bde1174711407780ee03c4307860303120b9474f834905d101de07880d50192183c30185e30362395c0d982e51c0a0ae41f880771dd90fc6778860b0c060bdc5f68be90b9615e45f341b181e206340d8431980ca4c5a0d8c60f0c0606cc17285e303620e5c07880d50192182c18c822b006a0cc42bc92288663002c6bc8d731b3613c46cb82b907e10c661fb82f706620c621fbce811c8637d415c83f686332fa45f085a9285101de73b8077044e07fc1529459149d08ee15c82f70bf106ce0c480f0836303c40d88ebb03120c620d8c60301e2035c728860b0b020354064860f0362395c778935b031206ca0d8c0f1031a03c406b8e5101aa033c06481b1047602fc0b5822a83670b9470282b917ce30dc17b830f1cee15745fd40bf817e39ea078c0f1001606cc6c340f181e2027413b822b004e38b423141b381e2027413b81b304551196219922088c703c404e82770456009c2f1816b04760bd620a80da8477180c3058581001635e46cd8d8f09e222b46cb41b3804e05ae00f808481574d1c05540f1801603c42f181cb05ea06cc037823b1b0e3a7c1a4816b034108ee307860305ca0bdc11d8e571c0a3bc415c8bed0cfe4a8c775423b85ee0e5c307860305ca08ec231846518ea15442d482b91cc911961cb823b0a02090a231c60f0c060b941cb841f0663090c198855f08c20d2475a4243896a50ac15c8e5c84770bdc5f08be9096a16a472d8f0083670bd42f181cb0c06002c30585810366361c75e8e4d1d7612cc03485610b5208ec12141b38c06178c305858105ea072c30780f105ca0bdc0d98e571c0a3bc49ad82b917cd06ce17a85e30396183c30180f105ca0bdc0d983ed87da2f820d9c6030c1616040d98e650b522ff47258349189506ce15c8e031c1e15440d942f58bc6072c307860301e20b947368e771c8637d474082b905ea0e5c95183f79cf638341f8c67f18510bd67408d630c16180c3298e750b021ad45f38c25186e30d417a84b7095e19ec2d2859f0f6d0fb65f483e317b90526307860305ca002c6bc8d731b0e13c476c40f181e2178c0e5814903290e860b59244847732040a3816b142506c617b81b10b52322433f823a8363180c30585811dce3c0425a81b083974d4c4b941b185ee11849d78c72832b002c30586031af2361c6c88d9b05ee16a463a84f1254616040d98d8e828b0514093416ba68202120a4c06b0252051600e8084820f1d3437d86d7096a002c3298d791b0e35740d782f707ce506c11140f18bc648bc0058d7b1c2a01ac73d80bf079a022a075c6bd0f5e1de49b3800b1af639dc74084091c2a39b433f84b5017e13d44c8850308fa48fc73c83cf2685030673d8413017f3a0430586031cea160435a84f2811b013c04640bd81b600ac09440b99d4e) (ReplayFast.packedGroup 6 0x114a1d1c06f074504be035812e811701a404540af813202ba05ac099016904a603581288a8b18842a2454d8c4215322a4c6210a91152e310854a88b3188c22c44558c461152228c62308a1115e311845689e7187c32644ef8c3e193a0aac09b02a9056604d8158874b01bc1d243a780de0e9a275c3db008503b60be80ec896f002c9bc44b38c724a0a258c36124950f5602783d4895f002c6cd44ad8016365a230c00b1b290fde0058d9087e3002c6c743ed8016362a1f3c00b1afd0f960058d7a87c3002c6bc43dd801635da1d4c00b1ae50e860058d70869b002c6b74331801635d218dc00b1b0d0ad60058d98852b0a249cb42938f6a1c1a121c0e126bd08861818256843b06249bd414580d606240a241cba63e1bea0d8c17d00ca0ae49e341958a3a069a0b5c4ed09d638cc18e415b831a144c0d1414980de0ea20a0c513248104b63bd8728810f09c4032817d2892021c96440eb8cea0d2a063c27102fa0bdc964831d010f1bac3de8724810b1cac3aa4043a596004e04380130136002c0c3815b004a00740428d911b0e025c0c392b502ca057497292c5001635fc6b993811ade35c413380630302010c07580a70d5e1f3c35c80c7080e48bc6cb40eb801608b411893a51af5021e043806d0026026c0c3815b00621a149ea40b980660e4a043c0130136061c0ad801d004a4b14307860305ca002c04380851b0d021e04d818702b600740128141273a4b1404380850157002c6c14087869202142af800b1af236446b982b907c6021c5f8401380264fb405c8e21039601dc70f8067080a03ac70b8e1b1c32002c6ba93ed1c2a09b497a806d24660214708801d00720124027822f024e369470e8def01be0fec0c080aa81d702e4009800b01d635d205cc0b9002604b4743800b1b0e4fb47368ebd00da19a43329233010a38d412b804b00924d04027822f1bca36ec0ca8eb8825b002c6c380eba7da01b43348665025902e6009806d029203ac0b583a10c1e180c16f855f245e02e20b5c5fd0c06022c0429341034e0bcc24e864a81d705240d882f700264fb40b5834d02fa4bd403686690cca0cbc1a592330116021412b801f003a012c024934101d6049c11082b128921ca43bd86dd043a3a3c6f48dc11b52057c4da421da45e0872110c06d0bfa182c30182ef03ea192c1e78576843b0bdc0be9403096a1184a16412780da0624167812681d70524009806d02d619a41a5808516060124025801f01160eac33293ed2466095c19781b105ee0d340be92f5050e01dc0f981f101d6153c15882cf245e512439287290e4e1ef43bd87af0e7e1b7437f9403044238ec0d6821c844305f41f38407096a0e6ca17414983620bdc0b5801327da002c33486651afe0524110829314be310c1478ae91b06095c0da82428527002c91d4221802619a41a58243003e4fb41108099001635fc03686690cca0a1c12181b51aee095c11780af15d2066492184f08487002c03b8d8f050e01b40f882cf245e35cc2338d968443002c6bf8d910cd2199412d8d6f04620fdc57741b180264fb40b5806d001635ec73b8e690cd21994919808504ae012c0249341009e376c6d78da91ce206560af83fb136d05ae00993ed00da19a433285e302d604b6078812d258e0972096c27900da183c30182a7262a0d24096416ba7da05260058d9b245e05aa096c01f00364f540f982df0dea041e0c480da81e301b4026808481d7019c41a88b310a2073471b407788423b2a009c01300ee03ac0e5800b01e235d203bc0131c42025c03b8e1b1c260f840838e17001635d43348665246603c47088e1504ae07ec11782b4820f386c0768e1700ca3894627800b1aea01a419792331c2207ec14992c71b49030604e921c802701dc0098ebd245e0302075c18d044103067268ec5096a3a1c0058d87246638d40fd80f11d0e38d433486651cda095c1178a24817f0a0c2ee408980d201340444013a45e004a043c24307d9004e04380770016004c6c88ef11dd619fc078800b1b2248cc08340138182021c03b800b025a03ac00980bf1b2e03c6034809d246603c404240bf88120f840be860f0c0612d433f855f11e20b940c483a10126002c05f81a1034a05740b685031ae213d4073877d029a1cac36f40bf91de4e0406381a50d7a140c3d7877909e9004e03b808701d60304096860f0c0605ac05f8e7b05ee16a40d8814918ea2ff40ca8012817f01dc04380c1025a183c30184b508c2157c72180bf032b0624172416b801635ec27884611b2d03ae0758294825b0f840be80930016183c3018d9b1d363994780806900ca12d42af923305620b947208189248a06ac0fd815d03ca1bbc3bd86dd1dd20532060c08700ee0f840be809300160cbc0608d911cae3a3c775806924660194a128e3b03f60a4c9638dc0820f38ec74786690cca39dc12b82f71c01030603b832f010e002c0608195025a35e472e8069096a19fc47792c7020d04b60ca80eb065e019408381b3001613c46cb867f154e4fdc9bf4107881203ac04e83e102fa024c3348665020e034406a812d2466097c0b58228852708e406f92c2825b002c6cb93810cfe031c35e87af0e4e0c6c158812d06610656075832f07c205f4049800b1b363c040349233284a06549638dcc832b390406f8239052503ae04e800b1afe48cc07580f1803e)) (q (ReplayFast.packedGroup 6 0x70c0e286169b07480c23d84e116431dc45904d7f812a098c9dd4d7b836a07ca6bcc0b3060e4b8a6bbc349054d35d604b84070dbd35ce1388185267d35c631686829adf062c06d4d6d889a14742504d6988420e9a15dc22d05751f7e3ef87be9acf48643214d658a4214f26b1c61927a248226b0cfd9026a3f0a0abc23102ad357602b811682af029c9f281569a7315cc0fc40e982f603a40a54ccf84f60a9a653c6bd0c95042628a842c808f011c08445d38b52174a652c09d0502036a072c0e501d23f12640c5c50165005e00b86a298f3016c01b4c75835a08d40ab4c738c7a185a0e5c263052e072c0ab4c55881a154c1cd4c2188323082627c19105020c8a625c25704b648cc0ba816704a20cc41f282f70635310e18a920924264a2261fc51f0a7530e62178471088130d6345878a9863139c2cf87e98a121af43f44c2989ae19da612c4d708a1046e31d84f2822b046c00e811498430d841d14c158b8619da600c61f072b0c1c2e2867687170e2c010839497fb0d6c1c64bf5a50618142a34bf18d72192a5f6c4e317d3130c28449118b6e24425f0c7610f1a14e42fb843e85ff0c3c17f4bd98bf21abc2d8435d8c22151c2a2805b06ba0e323abc68d0ead2c863c08506960749b43224af1870649aa25ec4e309792b8e35c87c90c892b863b18440954b18943224a6d821e115a526c5290a4e00da50fc2a101b5284e9ed83348337066c06d49df88ea25924ebc6af0bf126d69e88640931b1a4c3ba4969850606dc1124911812e02544884965a7a21912489c5a30ee64ef432249118a4216c2477c0650e864cec10c933f001a079a473c09708121b7a472c01d03ad22e61ac83c724a922ce02a92e2915b0bdc18e485180ae0772423c85102f6211a428c85120ea060c8704851830205f40c29078908f05fc0be90b2906f083441ac353076e0be61cd82f900fd0bd60c682f4904b18840ee48238082038410683bd00fd208641091950776463a410c3b1076a46423f0c1810572048a3eec05501651f661eb808a8bc3178433b456f879604ac3ec87988ad315a42b786168fb7136c33b47d985920b4c1b2c36506c6185a343c68703cd06c615c81b1104607923ebc17525c51f561a38676849f093c05947d38a2a06923e7c03102211f361a186768f8b0ac49bd436f86de007491e410780d6041a3dec0d503411eee2f286768f730a9c3dbc0d908591ed621685e524691ece02892e28f5f014c3d747b185ee05f40a5419784f6065c17a47af849a02ca3cfc1970f3d1eae02d838c852b064c03582948f4f04a401992548f4309942aa85d08f3f0a24921479d86b2107c92a479ba3f2103c8fa4777865e1dda3ccc41324a91e5e209842c84a3094c12886768f230d641c6478f806a0e3a3c3c61f0ced1e1692e81e68b33079c37486f10ca61a141bd84750b31042621e81088efb009c0eb477b8a9e05223bcc07f0d0e0d523bbc2b105d11db620981488ecf0124971475d8512096621080da84ab096433982548eb7014c1288173015d1d5602992e28e9b0144057474b8c9a1b5419a474982e605d433b435f86be0d7430b46c380f61b0c2d5474784c608bc0d69365043d1cfe32586bd0a0d1cee13281fb0e73037c02282390e511cde077812885c701440b692e285b70b6c30482e28e6b4ce41cd416b830a05aa395c40f284d1ca6048932083c301940f0435780ca0d5a393c65526a91be604b86f88e47099499342bf84ca0afa34ac0670d29031e03280c68e4302549e04679812e19e238dc06727111c5632a92148e23015c92f470980de38b215bc091056d13c600584f08e0f015c0eb47058caa4a42328c61f0ca101fe030807e80f7018403d408180c2020203ec06100f9020e03080828b67195c2d945b18cae16c22d7c6570b5d16b632b85ac897b196425e44b98cb212e229ec61b0a79052e049814a83cb01940f2421f812a087a0a6c0930299054604981508737019c1cd40a78122029a0a7c093029d07ae03281ea83cf01940f341e980ca07a2091c06302450fa604b83e88153024405444418c3a1102111c09504450fbe04b83ee8c87186432146818caa1a0217dc65b05f512ee32c84ba8603196c18042ff8cb60bfa17ec65b05f9191e30c8646887f187421f46838caa1a0a29fc61b0a7d14e630d85388a77186c29d46ff8f8a1eea37dc7c50f311bbe3e2876c8dd71f1438a46d18f8a1b42373c7c50f1d17f63ea85fc8dcb1f5438246e38f7a1b9236fc7cd24b51b6e3e687aa8daf1f343a546d58e6e1cd2366c7370e411b2e39b87088d8f1cdc36a46bd8f0e1e1235dc7870eed1ae63c387668d6f1e1c3ae46b58f0e1d22357c7b50f4d1ab63da879a8d271ed43ad46918f6a1d1a347c7b50f211a363f087a08d171f843cb46898e561eca342c72b0f3d19f63bd87b08cf71dec3ce46638f5e1de200bc7cf002d194e3e787388c9f1f3c371464d8fba198a325c7db0cc517f63e986628bf31f6433145cd8fae198a00bc68d002d0c5e17b817d04da0c5a1aac06506a916ae074806325b5169603693d48b4719649d0459f8caa4eaa2afc18b2715157631c929e8aaf027493c455180de489a2a3c6210a8d07c603681f087eb027c1fa41f980da07e20fac06d03e907ce03681f283ef01b40fb422b813a08aa112c09d0449089e04e82268453027411444538c46) (q (ReplayFast.packedGroup 6 0x1ac0348fbb1e86117c7d84e0590023804035806f238a46e422f90ac9c03034c06784fe90032004625482b834a0c140d148018fea034c067849b09fe381440081a506920b9c7048e011055382603580691e863f047c6820310613806702806b1c12081486848018fea126c06780d309fe381430f806f0236205c4008e010bbe01a425680cf00d606940d183050cee05c4450cf95215a04c482d4801819e034c27f806b10022282704ce05019e04c40d2802500320b9c4188117040a41b2702c06d00d601a401280191ee6423c0988117208d380e7009159229e154c8ad4e019c0247bc2aa91f09c0315642b092009bf30ccc3f5c6d50fd537d60fd8f8e9b2b365493b480583c620126f9c67709b60e326f1c0cf034937368288f1d040a4102418c7ef024220c26d4c20103fa44026cbc5250af936563b5877e9897034c21648258cde20925fec01f03e11a5634a81e692034a3c19a48eb8356234e13981e6917b012491b48b1804200a40178035240e1152455c0d7034922a61ad92f28d67039c0af814c82af07040f8414b85ee08c4359814b000a00440ab46b38dba4bdc38086b30e42001c05348a7896a054244dc18504ea504a0abc26302ad225e1b4861683d709ac0f54291812e16a40d7829103ce225644a86f085230a44381c21f0e06225634485d085230a4462585d08e631d8c3984861883a0da497947758d5e1dd242dc94f139a04145d24859a07a40fc22f9026817b01ac05e484f8b7a213a42bc76d07b121561ba88538a4214e2427c3730b1e14e240ec6250c812056292854490271adc3c9480d8a8e151402d8bfc9013170405287ff8bf21a4c200437f86fe0e1c01b40b9803a02e211fc5bf039a0a3c11f47f386220cd23f6c055015d1a1e0f19142846f36cc11b44ef8d0e01fa11bc23709de22f430c889510a637343f988b11ba21fb43e085fd0ff7195c45d47f3846e13bc45e88391022214c04c819f102a22a405290130b2a10ac45347ed898622ba277c237102213bc27980cd019618e427b88b71182204c45d85dd0b964732277c8951b82027c015801b0136067c40a84ef093222ac08987fb085e04140908de3204a40c425a88ae89df204444a8dc1019a032c2778639116e177446088bb0b9642bc09087fa846f20446e088611012067c11b87ed0fe613bc3ff885a8fe7203404f802b0036026c24c811310aa1fcc21781050242378c8129031096a215a3ffc0cd0196032431c88590bba0cb442e85cb062a46b23f6c811033e37043ff881d042e02743f6812121291ffe4088dc1109e051c04d80991fea029404e88d30ffe085c0909070909f20446d4884f1107085c475484f8196032404e832d22c5206e26981051bc908de11b888c8a7f073429f4809902621844088dc1019a032c064832d09fe202240bc63909e5202604e809b21be46a418a82f71012048484e48139026238427388f49027138427689009003048485646cd805a07c211bc811109e200444182371026226c0a380990136225c7fa42379b82204442788011106205c43c86190196026404e802d013613240a382a90cb643647fa9073046e193436682fd057207c486b48179036204404f809d102e365440e48cb89aa232a6cac21707c6459a46fc6b9087d236e04c802b0036026c08b81769107067c43e4801909e220c6ca88611002186432d88db10361fb426192230f8217f42dd881c91b7186432d88790986236c2fe87c124461fda46dc4db060a16d494e480190c2200426584c311b52006281865b1002121c6cb4801900216ec46f4d978c32196c90487c11b2e17f26cac84f0c32196c2678df31b2a1f443b7889b028e168a6f9c84f0c56133c30c865b1b2e37c62fe87c108f6191244bc0a5112d37be04c809d04b609542e38d9a9bdb125c2284db38606026404e82a51b65374623d92089b9b16ec45d4c4b8cfa4eea46ec619062a1c5244cc5210a75204640882ee9107032c064809f065a004a437c099013a026c0a380a51ba23fcc1178ff090031864400889911ba4f4491148119b82032c04f809900360274016861f247a07c44088349067e2184432882f1896075c4278883110e085c437887907c6400411c915c910702744414c4b867e0d24182809d1896006c0168dcd0b8e07726f4c3e30b59220e6e8888305ee43c47ad82012205220e87d907d057243aa439c3e3097121b621884409023032c01681f11b8221cc4088861003648f43fb8865105e21e40a38121013641bc79681e300f2220c2ae886c90e721cc6f4886090e720443fb810510e537ae26888169bd32044432802b003604446e087f7013621e40a381212049379e31b92869bcb10bc23b84409bc7134c31b812108ee0414236927d0881377e26685cc9bb7085c1f1916f21320ae48954dd987c616c26e8c099013a026c7f790d3046243526e6c099013a0d2412a4dc7803600b40eb4dc1819200ac0974dbb807601ea412c82504b936ce2e2825a9b5f17e434785389b571abc2d74da991ea0c5444d4835880a20d26d2c25d1b37006c01681dc93af275c2d74d99909e365e2dd88868d3b4a043f242c385861a743e54d958b76229215bc03b00fa4f3415b4ae195c217325f8cbf1087d364613f81bd03e5363e1de820b0a6e29f26bdc2791af5362e54c8a8706e629da6c3c5bb042e1f4438c82fa8387) (ReplayFast.packedGroup 6 0x13b48d44ee78a161dbc3bf4ee380420772770c5fb0ced1f7e3ef86449dbb0e642b145b38a46172c2d94ed986ea49a2767ca1324113b2e30c861d17553b260c380da9d8b17f43e08dd690d719542fe87c11039006600c886a9d7b189490d4ebb8f82190275cc2830bcd3ad61e5857a97b3195c2db852117b13abe32a862512c93a9e9e886469cf318943158b529c7f2f242db8bd29c530bac7544e21890a121c5c64e1f8caa35ce32b8bd48297099c0a5480989aa2022621c631188520de20288368e53037c39448258cd62092343c58b0d0d35b60328d729acb0f446b648ad84da22b20d8c27103610afe07082be8ff316dc6b2470d8e1a1fe2453c17f114d21562db88549c2b09ec6b744bd898612f2390c26d0e4119e620286788e3709bc38d47158c321c526f6c4d71bd906fe0df8e789a730a1c69c4e1386221c1261cc4cb1871160604980971c42498c70f80951c2a4fb47098dff1c52182c301858081a7056401992b501ae4bcc0c88012819f033c034806f07e2034c71f850109591fee32d87fa9d3f03649794e9b8ac21a5274ac03525e516062b0858111013a3e20f88b89d1b4ef43214e87836a07c2741c49909653a0630392828de709e40fb420f841e30fc3c686f29cf700c400e81dc9cf30b1c0fa4e77836a07d273ac6130af939c607086949cdb18541704e6b869238aa34ac2f90d2907ae0d781ea93f313144fc4e69a382473c2d4916c9acb0ddc6b249f989a613444fc4e6589ae114a730c6330c5218bc6ac4e5d8c7a14942bb4e5b86ee0dd453a4e57835609c40f24e55934601e45604e518c2e0d7c719c52d006d0f4e31283d30d0120c641882011ca138be2e282a69c5706840d282a7072b13641ca4de388ee11f42418d1e994f49640d048d38b7a14e208cc56111a500660358e2b0232006465383b5076e4332653c06b00d23d041d98f44875b1314218843e82330eac1d6811884871314218824298971a0490986448feb329c28645178a2e19da3bec1d70a951cce311861f093d090e3b0843e8233046412181310fe9090e121845f003115fe19b850d07231af4399424380320eac0348c4b0a2a119c7dd4109815619da02fd1cd237e16a48b540199c5601ac0378019214e0eac8db8c4b0a2a11748dc40198afe046403780191c56017c8ca83bf232d017e7158391023215fc3be813101c20eac069806f00da017c9188e2f077e45448f3826504861a840848de323dd38be09880e101a601bc036805f229a478c13282430d4204248f58de3830635d23bec06f00d638ca1c8c57f00de0eac1d687f880331df41c880188efb0eac1d683ab00de38ba00cc06f00d20fc408183ab01a600a400c8de30ff210b43da838d071e146c22986110a8e092c3be4de38692378c28c834900de01a41f880d1019e068433b83071aed0e461d5806f07223b8c1de8ecc9ca307f4882477d80321df2726c19f05e5391e1a282f28aff15fc034806f00d63cf428a851d1f6211747d74e438c22115a71fc06b00d238ee23383a89c5b170c40a450f82ce4b8a1dcc217240904661d58119075b1474625411987720eac0148025003215fc26c84d7071a0eb408c850e9c2f18a432243ad804a006408c806f00d20eb479283bb20bd0eb61da83ad1e45143e03780691e4e418c1d8906087730eac1dc800b0afe143c1d883b7076a38fc8ef906b1c2e38b491a450f877201bc035850f1c6742ec1df90be8a1f0ee4287845d00160eac03790631dbe38b433b8e2f9c2e1fe21dcc50f00de01a41dc8faf00d6119c7a043b99c5e38b41d5806907720e4470b8e3307660ad433b4e3387560ee41c8806f00d20fc433b43b980de01a471983b307723e92717c06f00d238ba71ac3450ced38be7928f2707663caa3fcc7f923ae0efc8ec47f987760ef48f6470d87620edc1da91de8a1f0eac3fc857f1c561c3471a83b1076a38ec717850f23b938ee3fc8e2b0e1a38d47168e3a9c8306bc0f04e3b87560ec41da8e3b1c7f0e447684e3b876a0edc1d8800b075619dc70b91de9c6b15fc715870d0a2a38d271bc26b269538d603791eb077e47ba716c025003205bc088470d8afe38ac28a8e2c8c9f193c3864e3380de01a47d983ad1f550c8e1918f9a872300a400c86230c420e42717c0290032113c1c64e2d80d201bc7d88fbb07663f026d0cda107c913ae27583f690db13144364e2b8a3a15fa3fcc7f900d201bc792906501a6033c83383bf20c6144427f47f98756034c3fc83b7076a41ac836851108591fe60348f29075614543f787f9094e3c9a712c5210b6e14ea711c5250a8d37d66fa8f749c3b09c42ad457f8756312a2bdc57f0c0a15ea70dd1650462461260ac6211829386631286809c2f00a400c85c3071d384618792989c1f132c28442f9802a001c17c4e0d8b861512704c6530d4514fe2df853e9c0b130c3934e018c760b9c27948f78b8e19da463c63b25052276217843e9083117c83d4831a1e6081c897480583f607f47c54803a88e0a62400c201026e40ea3fecf3502663c723f7ce010fdd1fe63fc847d0902231a3fcc80308f21ff23f7ce05100201b40358e090fde432c8aa8de305ce20c410291fc8fdf378c036806b1c1a423c4008e0505ce12cc3f7847d113a23dc0f188408fdf1fbc40287f89c1b117c4008e09026a1fbc036806f229e08148f74e0980de)))) (q (q (ReplayFast.packedGroup 6 0x316a604cc2718263074604925d185d03ce07980f50c2d4bbe15682dca5d34b8489682051f094b9e1799228a5cb18a432152e1840608347b44cc989b219da4bfccc908ee25fa96fc47f1715331e23f8b8e927711fc241893a960311d423f8b00993f11d423f8cc6991f327c2458c8e999326242408cc892ff11cc4bf52db8a42213a966ce1f176a4b345cd52d9973e131c5dc45a7883a169a93ac4ed24e94b4609090aaa59b131c4b252c98c7a15e2693c6550cae349a93ac43324e94b1e17484f296270ddc58952c18c762f623b7c76f0fa14aee31c8bd8a573136c22952b789c614226f8c6191be14ace07393f8a563131c6804e338a5638ca955c591155d22662db81cd113141e629085b720f14a8e3b090628fbf18943ef491388f6244a83cc59120f133c62668cf0a5431b943974b3d8b7e16dc59e52198b06164455548998b22190490c8898a5371dac3df5291893633424c6c98d07f91ade32b86b68b4f027c2d3453f8a7e291a35ac6b50f251ade1f186b69643130c23e8b20a51f04c4851528d8a4216ba859c6572165346626584c31a3134d632c86571a6936ae2fc85211b551dd60f1856486cf10741b392f28b5b1dd42d6425980de0962943c12102792c4e1ba8b7e94132824589518f886613848c785a2a5030d940a450018c36400293cc28702ad49de2a2805b03ad11e623c847d12f125ee239847712f5484e32292130d05244e3148912a4db035c216526981f604aa6cacd950a0d45be8b79202a0cf186475750638f02419a67ed0630c9912ae2558cfc8edf1dbc25d525f894248e292ec371090a4a341d64d179a2e01540bb525b8866138493b524b80b64aac1c652498caa195c6ad524786e249a2922c28703e1490e292854893bf18a44ef4cf38b86388a595ccf31655482621883e3090a0dc421f83fd0d261d9258ec5c30a992c3658685c10b722c72586ccef0b762c32598cb3124122b5a68bc0b302ed33ae00f803507192cae59584cd098633a2595cceb098e345a121c243165547662f78bf098e718842928c72996332c42668cc0965747642dc85bb161d2c4659585b90b762c42595cd010b822caa662ccc50b12162c53b4cc5998a165454d4d218c56189c60d4ccb9a421244665498b9a42124c4c54333851e0cca710cb8d178212145d54cd599aa388423d8de313113356921847519a9490e68f847f198148ee92a857a99ab11cc66a495fa15644fc7c99059234e0ae4098895ea45b18943158627186d48a609482daa44f13845da5223894e1142910c47908fa251290fc4e709c22ee290ec47b0906253290ac6191d4d48262e08b9aa40b13342618b92a403048486151f9819206928f7c48308fe25ea59fcb3f0b7216ec58c4b3f967e170468951df89c22c8659092028d031fa434051dda3ba16e42dd8b16a3bb2cf42e08d10a3b32c8c2e08cf6a1a70f8c86951d78b861e1a8e7c607088a4a0a6fccdf90d0547362768e18895716246eb8ec50f7e4844255909ca37f15f42bc91b9884249528c8c4e72535463e3b986ef24ed45be3778772a2d713342618cf6a07b104481e516784f2179a67cccf9098e130c6814cf99a62133467c515d8c7a14b430b515b972a131c5d751598b2229128a7c5c50a89326664c84c3099a33ea651c61912c9326668284c71a65325e64b8c99098e328a64bc4c3099a325a533c58f14cd26d630c89b4a257035c0d050fba4de1912746c59114a134260e68a3a99fb16247468d08941f0c4474f8505066a1fac38249fd941e133426789fc935713544d54a0f99fa135450750f3a1e6341426a8a10a1e713342678a04a1e3350c2668d0aa1d743ac5ca84d5139543ae26684cf138943865cb84d513991e8e2e58d090f4635c286fc4e321a543662ed819a9acf16dc6b38852a1a734243d1909ca17716fc2fe485586ea215446fc8df0f250da62e18368a167493c42950af88de2fc2853c5bd06ee2fc284ec5cb0c5a1a0284ac43117e1423e1bb8be0a0f3073490d4cf3898a13442658cf28e8719ec3a1507589ce1a02838c48717793b7629185cb1db941be23d8d1aa0cf139c28350658c7a0b82831c6d525d9414631d84a1250540c65b58595146d2fc630e8bf082731da43638138902741445be453da6062b6a1b4c36907e90ffe1ff88130a792f6624e9282912f189c81846b786ee16e430e864b0b9a2f6435b86e707fe08d43fc436786ce225a75cc5f90d5e3422504c5b714110da601a802106d1342629185cb0b592cc62dd85b915952c5626a8b9096272c4c2df85bd16292c4e59885c11a1128262dd85b916251df611282771d710da61b4835b0ef927ee4fd906313ee13345045063899e135467549fb89a2132c26989faa0c316e42db8b96a0bf095c82dc75504b541462e58b76a08f0d6c92892f2a07b3c0497950318b06190a813c4e70e7d40965228a4b148e172c6b850018cae14842db8ff5a49e14ea558c5950b122ac27f9c62f09da1c9a4c9c49513253fc618187869fdf186430d8bc89d9f0c347674e9f86223b3a6f8c6291be13a5601880331d3e08aa1c8c0d501ae3a5219bc391066d3eae0198021022d3e962c88abe9f370bcc7184f8f8c620c443414f038d721e4a780c36906b615120e2c1c5036e151a74ace9504553b1632a8ec49d1b189474687a49df31f043234ef18a4a3bae31c85769dd3) (ReplayFast.packedGroup 6 0x186499087c118b5297e30c8b1916162cbc2668ea692cb0c6432a896523ba2dec5db8cf916ce2f042f4c30f2566138c397872d0bfa48442f4928892cb195430c8aa50c4a1f2c36a8a5f1aaa318418783331662290451f84c312c9318630c8d8712ca356c63784c718c1361e2e085bb18cd356e26184cd18bd355655287bf24222b1418793012531297e55287c10c32195464b8ac718ee17f252cca5914b718645318a6114b6297c2dd84aa993f0c3c6f9471b96f62f045b3830f0e361cb4908859e98ef17045b64c5383160692613c30f066517c604f85f0961728c42ca8b0a96732ce4582905c981330248af9009046a4422604cc09045e08e48014c099ff208c487e43dd87ce004c6d083dc9613032c153480da5e6149c40647b9971e16542c48aba844f09dc113458181b20a9a27ec619266112be2e184ae87cb13641f285c3261912be716924b1c450f9626c83190f71084e14782128723035415343698b86151a18cc19f060a0cbc10f85c30c420c6426d867706d208b41528b2525aa096c0ea81d300264fb41158dff1d2a48dc1ed92630722104499b8261095e4a9c1f3831b096e13f42068581270203b498543698c42170c18284db0cee022c1a6848507ce07641b4801283b307649bb823107c912169658b0886330c142e18621090a0c6433b84a91811304e0db82289813022499743198632170c99543198b864c34242923302d205c40cc84c102ba0d241a08e1f18120cbc18c4c09a62a388423a8c1318110c6647293e909520c641588c268373184c0dc9276984f43748b490592412469a18cd2f1025e3e4c86e913f22d241648d390ab02620c62609c61903920a3464f8b0d042e485a604cc0918d5239601888e49607016c2a24485860a087c2e18621164a121433b84a9011611841a683dd262a08e411a83e707ca0a8c11345f186b600da242c16902e2066426085c3043e0c145928e231d9617c42428e21262a327c2dd8ec512bf11d466245f18b862c9470f8c131d96022c25485f1167e356c8898f931496082c75345f18b862c94609808b0952388c2f885470a9a4c34294926705460d0498992290bba04bc2118847238e42ac8898f93227e404482c91a70262082c06e8e1c8be3022c25485c31c46151c2a685e70a52499c151834103e648a4095895f0be214343128b029827170c1a4930c9813121c629486b8c3221aa596c3f50a4e0d6c2a545f18caa3b2c59685f1176d2cb659684e318260c546044b2d98ee0c546134b25854a097a10fc21f0c42170c1828b2509b619dc45e80ab067e18842e1830509b619dc584cd5f002517c68ee8b0909c6304c39385f10c5a361c6aa4b258b864cb458e8055071a149c2a34b1f850208aa584cb17164a2c7c5968b08a6632cc47574da183b23682996c21f033e4cb2997ccd508c14cb610f85c326464cae152930ca6534bcc009532380a602ca911c4db2445497630686769a6313b42738d3096134974584520984da4822959c30f0e352ffe14281f2843f087c5ff85c32646014c0eb85290a89482617b92b2a2fb0a242ee4cf199e22f0a0a9c153031204026f9c333204930ee645830d187536de18783348e372b641998a488e2f0bdc49542479f7645f48ce82bf22a9087e5ff8e2d117a170c310822d060e48246f984d91992182c2a583f5048e093438b83f700260f941f384af064a36dc13183a50b520ac41f083f1035e1c6c9a8821e9be72ffc2e18df30a994c9e928842ca64b0ebc7d7532397fe2c72904c5c30a4e2ffc2a24d5b971e34fc5cf8d291a9248246ad505d96722882582c58b160937ce126930c858718941618aa497ff02642e186211be6388c5ff84d90fba093412885e7019e1bd486c4c4198824172990ce1f045a2cfc64c85fc97ff1f746f985c31c46074c5ff8da98bb210b262bc63d2622185a5ffc42d01b2104c2bd8e5d03e12fae5f58bfe97b70c3c5ed4a598b2a162c62b4a4f94b2515c5274c2f985e3d646d490eea3df11ec8f74c538922314a98fc2e101f6185a59ccb390b2a4c7a6f9cdf30fb94c7e2c48a2a9887139c6214b3996721634517531d8c3248b44b2531185564c4238bc7170ced289651384e314494c5e64c8ca2a62b2c047104b2d965a138c592530189ce2b42617d301185d37ce9188df2a6230ab401b5133882a10b26f9cdf3049a0c1c2e1862126224c327c6cf8908ce3cd27b9cf8d226608347b94f8d840608147c64a5986220c5452c5313850e07ca988ccc90bce1c5e38b8012a61b10b420b85e6a4271894909429184e60a42983c0d50bb9312e3128c4aa60b0bcc0554c4d899a143255fc58b157d2ffe626831517fd37ce02a8df2a60744fc88981fd1f253bd60c983289a6734141f18d329027204c5bc4c879dea319a641cc870b96320a678c4cb19e148262dc9208a603081c0fd8f689be70c1c2e186210a8e182c2938df2a5ff4a0c47ed2390c760ba2478c8fd09c223c297dd1eb0ab2455297acf97231208048a1520b886613b494b4f8589b6481c01b810d08a5332e2c48a3898b72f0c5c7920b149512162428c5b19952f7e2438bde890b339c69484851a91316e245848719ad310662090b092db0c344b64c4182623e7a23cc47108f130be8968da91f093076157835e822f016408b4bf398820c545f94beb86220c3c5f54c1398da31dc6348c7d24ba)) (q (ReplayFast.packedGroup 6 0x3d3404c8f110196032411a872106451fc69a693552696161c2c280c9005620f42159357025e20cc79e81210fe14d5e0648e0103494d2e065801b005a4d2c4215355920a161c425535391aa0f8c4764fb19f6223b27dacfb50aaa3db29a6c8490196006c016934b83e63db40ff934983ba3d729a3c0cd019612cc2ee4fad813a3dfc04f8fad1f6a16a448b8ef112194ac62e28786a2d7195c2dc84d50bf934be8b592b11a5d4d1626785fca6871084083533d8c3e188c252533994822eec0e68ad0a66f188c5d1499f8b96267a99ac6a100f54cce0a38b82a6630f1476b532f8a3e36ba859c5b721654cb63158a12930f34742498986a64b176c9cb53218bb6179a3bac63d05c918d631a8774a17742ec37985e6a63f196c91247db8c460c1c3ed5315839a389275dc2dd05c2064c98f812897c32f8475d478f803e1e3a89ac1c9243543de2e385469beb43dc6fa8f62a1ef43dc10081fd221543de87b82072269193e334866504ae0f7214bcad516c6085c5e641cf81c2098c0d6803f045e081c14b864f039d4c360da8850a4e318a42709270a60b19c433a825a9d4f136c7535301809202ca1add32906b6004a970c6251acd016602c8450a4ff2274217927e85f70c5415482fa90e710cc43952d989b6115a655d1a30ab244da624c27103d12fee6558c49062a2fea966c1a904493a6e2068e9aa567037403f5299850608aa757c63503c63aba1d3c413074d4a36946820903fe44b2946d101040643ba3f9c37311a51fae3f587f2a2a71264941514ba51a452c2a99152a51b15642aa91e8a51300cc3cc4735835e103439a5281839a2f2293bcb4f039a2b0a366c6cd01b5491e1068082a47707dc0f982d103813ec67d884b51f59485e1c780330221482610285590d2948161e293e680fb00ec03e515b803a456a17ec2a905f9077e02d80370702077a0e5c1ad045e072a8adc033071d307601a8033183943f6131829ca1b3253427389569a4706f413f81f091df06240d248eb9a82348c2438d4c8d0b10641b08148802b155447586f10d0a165a007c8ef0736003c00a81e08443171411050bb850e07da855c0e1100601fa5f4c4e117d1077e02d81dea0bb016c8df905983da075a818c7610f021432753d20708a11f9e35687e69d2b186426a8ec48d5f148434786af1d2a14ea738c61909aa3a9a2f8c05b0be136ae30d8daa9c4311d47108aa48e0b0994738469d8c621a7438240b180c202c2478c1c103e9223e04e809904aa209a0dfc1bf02924a0401a82d103e9222604e827f01b51e761e2879c86770cec33b487b81c201fa43ac62f0d3a167a3f7c7ef111d1b0e06e803b0d851fbe478862f0fde21ec444887508f6130c87d50258fd636da808c4cd0bf9402620681ab0e6923c643d84e711e1400e26d92729ff30e0c7064fa78996121c87d4017802e01fa757c2a9061a0b0274accb10392085412b42518fae0942721c5c5054a179a710c7c11c3b1d8444e4dff8b8e37ce721854a9b43170c6c1c383102935562b9931299f3130c6c148ad82fa22b2658c5b72519214e2db885289b3171c26c416b80c605aa395c2750e5520060fe88008e6b158439a8118995f186c85d4c9f898e1732089c05924ce044a25dc433028e12ea64ac4d1248d284e5098642991f41647c9813121550a7e12f825d053e08aa386c70d1f4e4c947de41018c0e18240804c77a40a456a637c527070215120a5c0df029531861878b5698b7184c30282de8ae315c430b4959861e2562121c7c104862c3261dccb10996134465a4b398c7a15f257bc5b915e713346f84ae9886e4a9a2f4c3f50025136629481d30a8d0c669f681090af1087e0e2822a8213176c115402786320bcc0138307043e170c31084d90bd2075491b810894b3061c95344d9863213644b2c8ab08591e8e61d8cae8e374da400945e98b860f9429ec52906d10f9612e825f054208aa013c3e51c5a1c6c1c085c31c46016c292802708de0c6431081d7036a17a429e91bf0c0e05bc73245e99c3e47bc8ee8b7b19f22f5c5e08bb70bd22d9a38dc4af07cb0c641f291dd0f462f5a1f2c02707ca331a372c2d30c2d0f9631085c306320f94013846f0e362bdc29e8af315d2259452c816f011611641c486e48e5b28fc1f18a3a8dcb0c3c237816f1b6e0bcc732872f0e5a184437292110a8e07240eb81b516624b7c81292e1165f085c11e4ae996722ba4585cdd716030c3c509453d999214f43068c2495e72bcc63b861916ee2dc496f84ab16d52bde013831915ee257c58089659bae1f2c36a8db712c92bf6247848b12892bde30c8c8f15e631dc57b90311d892bde26284c719291c6e013871b17ae296e23d8bc28e370c6438d91ef004d25969768a5a8a7b023498240278a7a38b42e18e2324960e0402d81d7036a009c01689650852436491d453d8a7a2cfc6b98af717ad0f0603c83c095ef18645258b8f25b21654753453d863214f48ee87a396f62d9c1878bb7179e2e745e983e30f4514f618c853d154a1f2c36a87bf24222bdc64f86191b0e3abc57dcb59098e2d7257bc61918ee3abc5b884c716d914f6312861915e614f4574c61915de2ba45738aed16162b92579c61915e62bec57b8afd15ea2c2e2dc84aa83b30f9c0ec834c8a7b0c3c9098b310a7a4b3252fca3d14720dc451d496592ca2f5c6b98b3f14be) (q (ReplayFast.packedGroup 6 0x188473d8e31007e21740778dfb004a00ac01885fb0c02188c150822d01ae04540ae8e1502da0b7c74e8db503e203740538e490d6207f415c93871cad217642382a50c3e0bcc43286211cf638c442e8ea9054a187c179883f1d62082c43c8131110737ec43fc18926dd21e63108933125a14dc1e88ea090df187c71448658c3e0bcc6f0485d908e188473d861f054a0bcc7588e311bc2082c09b8926908f007415288469087187c311884308e211ec5d548438c3e210c99b484d88420522425c84b0aaa1564772484b9cc6154c7294847a47a2122421c475178120fe4258843107e3b5c76683b3076e3b443ec8d88907f0eac41f48439086212c1d5884727ce3622423c84d077e0eac1528846909b212c1d586210c460e2c76b484b8c3e0a94179884b077a3ac2425c2a51086212630f82f31b01209601a80211049211e30f862305e63aa428e84a890870eac045483f8c42188c1c545d384de174a2bfc4cf0afd20ee41c9115228607f47cb4839907208140ff8f58907343bc1058f6890674ba497a482f92b2256a413c5c10bf920663ec80a290170c3c1888be28a6b373429a8f2b0402412229ac53504063c6a051cdf51032028c4058df51032028c7ab481f86222f6a40ccdf50412082c0ff8f669017080c7a94807970a13345bf4337866e14223fdc30502291fc626984d519d91fae1e285448e9f18649124441885e11d422046978d2e134c46546979bd62062008c0110c321a5c3a787530ff621f43fb887909261cfc27188928ea71d4c46784c311991d4e26384cd11c11d3e0648697034a36cc6cc4497892e399234bc697002220bc2c8887e8d2f033401786210b861a5c6d9874f06820d1c99492348e9f170c06680cb003600b42f385dd0d9b075c67946978192068400885ad8c7e10ac01344b98fd6384a008c01111190fbe1f185b90b5a12e2008c011019a00bc1f781488a6b0814106904087df0fbc7008811102d0fbe1f791f88a0308d4118903a87df0044066802f111a495495d8148854f1824309857684db0294200408f8262414a011c03b0e510046008800b01960324446861f07de14d40118e2b1bdd008e417802307de032c153820b041a018404f8099011e006c04e802d0136075c2809101220e43548828ff721f207cc16782cb080a0d4c1db80dd0a9e41fc881839b02f609b434b4535905e082c10680230c760fbc065801b013a00b404d84f310ca14d415381d70a02435487c82cb05ee440a29ac0c9060e0682011c02307de0ba2280c0cb003600b415381d70145008e01180c9019a032c36683ef005604bc2808535040a450484586b388ce44ea29ac0c9019a1404065832b107620cc4268839107e0c3477443ef9c0208da051c205041a082c8764011802222340648e010c764dbc9414085910622ba008c011010a033406580c900461b346cb863911190216008939b019a032c04285dd01463eb2191ce1b201d09763f8825d1e1208bc786425d846208d47ab40a3819603342ee802d03f23ed42ac80a282c3182473a414f9f8e14dc7e940e9918223d446c885d10de207a008d39b01d2004406580c9029e243c48a88b71c020ca4462830f0196006c01681f3109207747b581ff1eb5053e0748011064615640a785871096032c064802d1c020ca40f9884d107209747b5414f819603240168905121222d4700832911860c3c0f98f6a81d3004419180c90056006c01680a30ab2228c403812f1092077409081ff1e5d028e06580cd0bba032c01681f9013e3dbc04e80e91eee154c4864085819600b40fc80c9065a0214452890d123622ec2ac83151ed502166e080cb005a07e4066809d0bba021405180e90ab2228c48a8315116d03a67b285a91eed028e7be85a91f450216065802d03f2027c7ce8f3f1ede452c15c88a280232c2404280110646032c064832d014612cc700883c8147027c476891708ce3edc1f188d4810b2c2404280c9005604a2042c3231e86027c79f835301363cb420584b501323c1c2a780a307de0fa40429352814705fc205874f0ea24cec97b839b0d66116c1d78f171e82359479d40858c72027c79f80991e0e00bc00d83fb1e760e3c94f839280230c8c033809f0132023c017801b013a026c44681611b8214d4584884701d23cb47838f331e863cfc25a840b06a6004433c83e91e8e0fec9a38f3b07a20e3a008c26d096a0bdc3a98751010a1c0497b8233114e053c05180110e4103a60b08dc10a6a153c04c802b013a026c2338f151e9e3e0c17b826d10161cf49a792d718ea03a47b0815d02be512c794480b813e3edc1a98405005e006c1cd83ab075e0e3c7d445358a6a3ce42338fa08a6b18e429a8511250514d606680c909fd0586700861f02c2224c432825d861e21a20b0c01b005a077404d809d01323c3c7a58f7d1b0a3d6c11a825d02c220e212ecf5b019a00bc99480cb019208247158f8682c3032c04c809d108620ec413888f0a6a0a34717931f04ba0584183880a907b03249b747f19e163d5411c8f7886471fc4191883d161303340648500907b026c7a6809f1f610c8e31c84f3013236341f880cb0192006c04e802d064638040ee8f5d107a38ac12a483d81323c4404e8f7f046a2c2441382091f110c8e2a78811019600b40f88f6d00364d2404e8f7f03fe0c8c9a88e36864702747bf81af0136) (ReplayFast.packedGroup 6 0xab407d86e4832309f49cb40098de24b743a286a107360024040418f824e3f3a072c2051fb9003e38b8fdd01ca3f241028189030e062c7e18fc51fa20ae400782d703621b3c929800704321a9c2d5854f1891003e00780e11f9a07a42f18fde801f23140728fc9040a05e40c78fd50ab20edc007827103163f420c7c0e51f92081446281791b3e36740c78fd7012e22ec0c881e904663f7c0c58fd10eba3f0c8dc80330ade3f3a3aec27105720d5c2a78d688323063c7eb809701ca3f24102818d1fb623140bc80d70eba3f7c3d08fd9032250dc45c8fd2832303947e4806502f21a840c88d748f4303947e48205031a3f6c1df87a09177063c7eb809701ca3f24102818d1fb623141d583cb1fb208cc3d0c0830d4a35b47e8819308ba3f0a0c7c0e51f920814462817909620eac1e583c51fa601040068fdf031e064613287a0831f08cc0728fc900ca05e495f80931f8a063c0c888ba801b0814139800c9237070c11548c581ae06347ed840b080e3f547eb836125e522ee2ad8fd0916f15cc453c3cb074d1cae070871780d23c12364c269053916ae04083bd076e3f4c27d8fd485af06240c38fc30b563f12072c0e501aa0b5c7e740e580d20392168c8b71fa103960728fdf1f863c140f482d081cb3f0c0728d551faa06341b3c4671fb503960da81bd1f9603940c3818b1f8a3f4417b85e31f963f1c7e68255045e2872168c18b1fa206347ed81871f8a035416881f303e223142a782b11fbe16ac367867d0e550b460c58fd1030e3f1407281bd0e2e3f2a072c0e51f8603541688f05247a007c46081f085a303947e180d51f9e22ec1678e8681cb01a478280e503d23f7c45d818d036a3f6c6aa82cb88ce3f52072cfdd1e0a03546cf8d9d031a082c1068fdb1f8e3f3c7e68e87059e0b2c16382b105a23f0c7e881871aee3f1407282410b563f2c36486cf05ee4b5c09688a711363f5c1b38fde918b03546aa8fd503e206347ed88c108ce3f0a45dcfc704163f72119c1891ac107a67ee8fcf01aa07a47e482331f860b5e16782d6915b10342048fd51fae1a261e584b083d3155410281e903123f0a0f4c273031a062c7ed8fd1057207a437886890e5508ce0c58fd1031a3f6c33f811d1ac2018c119807508ce01cc54283cb1fa908ce0c58fd104ea06347ed867f081e061c7e2809302f20354231823328321a242ea854f03ee364415888ad1f951e862f18fcc8ebb0184139855503c21b7c00393348b3301bc00880db194a0984142827b1f963f247e681af0eba079c37886890f4216a42774439a47a3c12137c01108723f4413788bb1f9510e61338275087109be131826f08733f347ef84171da90b5e0f880310255053e03682d70c2e0d7c07d9207087101a60348fc3029e3f543ec845f1fb101a603488c102890ece1439342829f0f3404540699f923f740348fdf2466022c91e8fc70756013c0ff814e83573f1c0a7c14f002901a67e48fdd0bc63f340d58fd500d2022c91983c9029e2c7446241ab9fba080c3ec8fd925523f4c1a783b30ab2099491e923300723f1c0a781ab0b310f3e1d583bd07460d647e94069884201a404e828301b6041c0c68fc31fb611747ec83cf246e00848dc475d802215642aa8fd50eba3f7a27fcfdb0a2a13fa148c409052124567e182d91fa12436131822f0531242e7eb86851fa9232e23388ca921300447ee43b5876a14447ec490584ca09ac7e693191f9523d61b2855091db0d842a848e186be31e246ccfcf059e3f0a46acfc3119f4b147e248cd8ab23f72465c12f1f8523167e58fc71f9a095411782091451230e1a48fce8e871d0c1cd48c1859e3f3a3a1c7430b2d1c0e13787029177348c45bc2cb1f9d22d604a8e4090bb080c7ee44efa4c63f5a006c55510ba000e001800d09dd22be0378fdd0022176c17a455b9f8635842ad48a59fba07fc9198fc6914716fc2de8b18911f123c2498d1a910731b42448c7c90cb2a841878a5c90972fec642830d186d21266198ca9061a31fa423c84717f20c54623484786220c3c5f2483f97f60c441878be6905f20944b68974904b20bc4b047a397d61e8a405c825061e202c1888bde904b2fcc2438bf7062a3112358c6b1046a08bc7f246b19fc208c483f45fb927226cc0828acc849b0a941268849054a17ec35887d910dd1ac6152861f0bf60bac0a28dfb00d2117c22e8ea31d5a063441245fb8c3e0a9417985fb0fb23aa22fdc0690d624ff42fd86011bf60b7c22f845d03163a8c7568825883e211a15bc34f18a9093630f82a505e6093430f8623056e210c2518ea8856f10ac31086231d620e2c6c78ea0849b09344478241104a18843118893107e09344478241104a0adc42583f51b7d212e2f18dcb048217fc6e48dad0c42366c2fd82a10b5221943848dbd0aee154c6bd890b1096109c42348659b96061c0c5818d1b4636e46e2867f096a34f215bc2a50d62223c432822d01ba228c15b48658c3e188c1798d5d10ca04dc09888831d51228e12682a51146187c1798db4914709344478241104a187c15283f511460fec1798ea09147187c1798ea49127016c1c9488f854a21e2126c2a5049a21e630f8f9a9097188430f884b19c229fc2c88cd890bb09cc102940e908f188433785c5143e4c6404c8da48d63187c15282f3004a00ac3588a1f054a10a40d246b1908e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38547e58fcd035e08040f392dd0d420aea072c0631f9200ac0398fc302320ae47e882d1029a153c09680691e0a03940f2c00f0e11039613d82811f9a3f2c39582011169018e0348f05025a046415880731f86018c01885a51a4607c47ee8fcd1f960a14395820d1fa206040728d7f061a4c2487e412d825a3c140198550825b100c08c82b100e63f0c012802b0062003c0f2812d1ac222b47ef8d391f920ae41598fd083cb100c015800f1fba08341028fcd1daa3f22096c12d0176100c01982ba825b00cc20180731f86495408c83cb1fb23f7422e8fdb025a3f3410686a926121a8496e80bb0806053408c80250056003c06d81e51f9215cc14288891fbe3f447e586c9061a03920f2c14d0a9e04640398fc3004a003c15c8e37032f3f446528fca825b01cc7e180250056003c096414d80661db2096c1971fa23b5415c8fc88233104c019925500e60eac09692530d4e01a478281191f9a07946b083c7029a3f4a0f2c72b248e3f720d5c3cb078a35847ee94371fa505ae10081e9000e0792096c0731f8600cc0078d9f1b3a05ac7e8812d018605ec08c8fc51f9a01a407e80ff1e0a06ac7e48201029215a41b78fde83570a143ae412d80e63f0c071812c82d701cc7e180e3030204b609180691e0a0f2c6b04003840a000c1ab411980e63f0c07180330eba09f413c827b04ee3f7c7e48fd11f9649541e58fdd0aaa07ac10c83cd0d9e3c146b087e081cb00ac00780e51f9a04647e48ed501ca3f3408c8fc904f201cc7e18181012a018c16880310806107c20c842108c64eec7ed8fd71fbe506433e85a9113619fc15885d70a9e07e208cc0731f86060404a806305a20ae408c8403083e10842318fdb1fbe506444d411980e63f0c15c81af01ca3f340c0809500c60b4401980250056003c08c86fd0e4a4cfc111831d0b9e3f7c13e80da81cb01cc7e18181012a018c168803324c63f5c0728fc9057204b408c933f080e05469178fda825b100c20f84211afe3f6c0968fde81cb03947e280ff01fa01cc7e1818100c600c46cf8d9d0ada054406c8403083e10840fc8d7f1fb63f7c158812d825a226a0a8cd9d1b3e03947e280fd01fe15b42ba4119a70e1dec0f540e589de038c0398fc3030203940a882d1012a06ac08c8fc9057205ac7ed8063006605242a78291115e3f7a0d5c41f08323f6c25a8fd682330b440398fc30302018c08c8d7f0cfa00cc0d58fdf0aea153c9318fd70b52174208cc033080604640d5c573029104667ef840909dd03960398fc30302025403182d10db24bdc352846301ca3f2408c8662829b208c7ee4119850e3f7c456840300e600cc7ee855124aa3c141d58d61248d039636e812d0e021b649c381af05721c840f2828f062d01ce01980731fbe039433c814d00e63f7c1438fc902320a0c7e5801d04fa3f340d5835505621e820d5c201087104660a680731fbe0a1c7e4806501ee3f1413e8fcd0e560ed406c809305a200cc9c3884d267d03960a680731fbe0a1c7e482831f9609f47e6872b05123f4406c80f71f8a03ec07c8d9f1b3a153c2b48fd51fba080c43d4073829a06ac7e6827704f23f2c7e484f50dd201cc2a78e37114a0394782407389ea1ba40a681ab1f9a09e47e4806501ee3f1413d8fd104ee3f2c17b81af076a024c16888c127e6165c7ea856102322294782807312cd165e0a680d90aeb00cc0a444f581ee3f140a681ab1f9a09ec7e882771f960bdc13c8fc9035e03641688033269e088c2d48750835706ac7e48fcf059e1e820d5c85d0e5606ac7ed840f09e900360068fdc8577020c1d5925483571cac1688033003a00c42ba840d081223047ea8fd70a9e1e643ce88ed07563f4c7828fdd104606ac35493090cf60a6415d85968aeb1cac27ac717076a03dc7e2809305a2053406c8033001e13d47ea85610f8a0d5a27ac14924aa153c1d5940e876b053406c80f71f8a0b44012802b016e030c0bf817d1fb63f443cf80691c2a0a147ef8f051f9a3f2410084f51faa3a6c1d583b5226513d6007836f8b323f720a6c0250056003c06d814d1fa215d47e480f709ea0dbc7e284111fae10547ed84b508263f7c2bd8fc908263f542b08aa286df0394782836f1f9d21ee0be82d1006622d4426c4050ea34bcc7eb4679909a3f520a6c4f50299198e0158025001e100c06d44f5804a00ac0079396829b03dc7e2817d01c600940158031001e3f7c43d80db082610542088fd51fb63f5c33f84b5029a1d4433c822b1f95053620a8fdb08223f5c25a80bb25ee198c0a684f502ba140c92b487b9fbe21ec07b8fc501260b440be85751f92019446093bb043223142aa8fdc918b15d47e48031001e08ac7e587c503d523062068409121521ee007887b0c7a4dea43dc54f1fbe03dc7e2817d0aea3f2403280fb01f20b44019801d0062367c6ce86170a4a08ac7e581af05ee21ec3908223045a16a47eb88c1116a076c7e3821b039a3f6c33f8c7e918300cc45dc40325e521ee04982d1269e4fcc372c40d081213bc7ea457591821b922b6c56d0aea185a3d0c00f26f51b9601881f085a31b94130803103e21b943d08fdf04ea0b423d0c41704c21d76012802b001e036a2b8c56b0ae11b967e4802504e63f7c0078417120916ae0c1817f11a90e6e0948fc285af3f440c08fc302fa233a119c00f025107a6100887a8363) (ReplayFast.packedGroup 6 0x8e411890fe801b02cc01083f4801306d44704007875612c2001c029000e3f54037800300123f2413280691e0a08043958061001e104c0068fdd0022036c1418fcb012a009499f88b50d4a153c41184fb1fa5009600680071faa01bc209800f1fba004406d828905ad003600680071faa018c0358fd71fbe001c7ea8413001e01bc0128073194a3f2c2d480091f9200a4001826500d23c1410088951c6d00960358fd7012e001c7ea8413005201bc00180091f9209940348f0504021cac007807b116a00940cb407b800e3f5400680638a9e0e9a012c029000600247e4826500d23c14100872b004a003c031835680e73f44209800f023100367ef80071faa104c014800300123f2413280691e0a0804395800f07560f2c096800d1fba1c3c3d685550b321b242ea83131fa101ae003806a8053001c7ea806f000600247e4826500d23c14100872b001e100c05b8029024635847e88ca51f9601cc0418fdf09f63f4c020807b0d423f7496e85551c6d020e00780071faa01bc0398fdf08123f5c201800300123f24132872b00d23c1410080b70052048c7e88ca51f96153c71b84b125ba1a840d5407380e63f6c00180091f92099439580691e0a080405b802902463f440038fd500de24243cf4073800600247e482650e5601a47828201016e00a40918fd1000e3f54037800f081e101c7ef8fd705124c6a014c0071faa01bc00788ad1fbe00a47ed84071fae0f2c98d85db184100a64568fdf000e3f541e588af1ad1001e012800f0052030c003402980123f2446680691e0a000c10082650e5607a47ee40078252000c0048fc904ca01a478282010e56001c2a78fdd03d2102c0a840079f86000c0048fc904ca01a478282010e5601840148fdf0ac2103444081e106ae1b7c0038121266900a600180091f9209940348f0504021cac0078fdd082e15641db88810df21c8c7eb8fdb0a2a00a47e58e3725ba1a8404188231ac203fc7e940299d8200a410d406385720e6a004c009000601a4782806300e6098413f8fcb050a3f441d580d90e5601a47828025001e034408f86a10e16020c14e8fcf065e4dbc0938d60823f025439580691e0a018400786df0233061427f40d1850e1b947ef406ba4c63f52031c00904fe3f2c1438fdf00061cac0348f051fba08340318fc70e8e24342d4870f1fae1a9491888231fa5018e00180091fba01a4782820d04c20364036872b004a06d403185f11fa6208c3549309053208b495692f280c706d400180691e0a0834004827f1f960a1c7ef826101b2032c03680251fae16a403188231fa6016c01b83591faa0edc540400980da003c98d8fd700d600247ea4073841a3f72035c06d001e104c035400980da003c0048fdb082a01ae48480da801301b47ee800300d23c14007801101b6105c7ef855304d216ac37c40039f9a000c7ee40058b521c0a001c025001e004400180051f9205342098fd50aa63f7c2118222800b000c008800f0aaa15647ef8fd504fa0962001c0691e0a000c0368fc9040a2114001806f00da01ac0b080050c7a0b84068800f1b3e367473540059f9e000c00280d1001e0cf4195400580d23c140368fc9040a01ac08c800f1fa209c40048122800701a4782800f1b3e367400182051f923f3c13c8e6a8007060c7ef801100d23c14007818f00e63f242bd8273035e4c6406d8fcb000a09ec04a8e371fa24e1c96e86a1023e020c05b8fc31ac2060415c88ad0005047e0348f05077a0efc7e98fd91d1e22b46b68fda80e7060c7ef801100d23c14012800f1daa100c0f28fd5082210541378fd71fb601cc9788fc7046604bc08c407380d23c141a980730e82506404b83b704f2003c6cf8d9d056205ac15e811905b2047c71541e584f200440f2418f8022003c10c8fc9029a09e46bd8fc7031e08cc0f5418f80d23c14012818f023109de0e081f2846701a4782803f004a003c41a8fd70836088e7ed846711b2232a10cc1831fbe00440348f05001e09cc0d7931901b63f2c0028e3725ba1a8410c8fd5081a07a210cc0691e0a0f3c0348f05010601fc02080b71fa635841ac83c7074506be139801100d23c1400780d9080606bc0f481eb8e123f520f4c3b70d2906be0348f05016e04620c1c00f04fa367c6ce8e6b1f9d05ae0c18185122905360078ed4825b0804132872b004a003c3529387010605ac6b082b1025d048e7e181810ab5047e7e8832f283d04667e18011001e01c400287091faa04643e9836682331cac4618fcc8013230c9b740059e0a1cac7e680bb004a003c06c827d04f209dc7ef8fc91f9615541028e370de21d140028fd5076e01cc004834f1fa604a46b0851d01ff0f4421640059e0a001405bc025046500163958fcd001e3f0c7e78349000a4dbc6b040058e563f3413c8fc904f63f4415c820504fa3f7c2aa82771f9638dc96e86a10dda494c05b8123000a02041d583bd27ce3f4a039c3b718a9018e007806d11123f2c35493090d421b6c030801101b63b5414382851f9a3f7c7e8872b041a102447386c90626174a012c0631faa01cc7e1845f1fb203fc7ed802500560bd428980d9248103fe0398fc300c60b2a07ec41d25e5039607e80ff0ad9018e0348f05029a153c08c82b100e63f0c1688033004a00ac0318fc905723f447e780e5016e060c0bd811f1fb63f1420f833f189e)) (q (ReplayFast.packedGroup 6 0x131c43945ff831a1f4a0a5c17d029511a61e584688837135c20d426f8bfe09ba0ecd2d503b101f606e807c84430a9411045d380764aca2d3c63f1cc1033e2e285d2810b062c14485a7019e0f3c0088eed0136389c9178eff096a4b2c74c866901321994760825b26ee021473f46798cca1bd49b486638086179a255c619095517ce30e89de853f0c0c14f45f1898a1ada1ffc5bd07fd175e31792748bab038441b45d386062c92195c32b12fd1746155915c8b9f163c55845ab86b20d8c22b4469882611a22d2ccd109ce33322d1c619176d166602b929286730ce433b42b7875e0ada2cbc6071cd915fe0c2867f0d7d09be30286130c1609ba2bac10f021a38ca2b6c28503ed15a61ac92ea8ac313341bb848717c1118e30c85cd136a1b9c2f6884e883336dc9ed82ca87f32cc42fe4367973610645d48e1f0ac20d9c5df84cd08c60fe4818889c8ac310645d4861d06ce2efc5cd84cd08c61fd21fcc367177e2e6c266846307f2477c5da441988322de41b38bbf0ac227445cd84cd08c614343bf878924221b54523857f25da0a3456b85c517aa18bc9df90748ac32e6c2318367177e133420c8b790a1a1e2436a8bb523be0f6c523833525da0c2c56b80130ab717143ed4551861a107229fc1f31af614a42a345398bce4bc4289d2050af5142e3e486bd0a1910661b38bbf244e1062218c12108711066231843106ce2efc2858b65083213fc5e9441986ce2efc5ea84190a11142e4a9846308620d9c5df84ff17a60b9c5a8812116ca10e45ea44ffa4de385a27ac5c5054a0a6459244ef8c723bc46cb8e23050e3a1a108c58b03c6084223cc6291f4d118e1b38bbf08fa254a20cc77f2422167c08d841888730c54154887488630d9c69744238912383a210c61b0e4d10761548de6883712642294419862a2d420a3c4c9028e1dba20ac4d1211d065e30e8196881b186476243fd8c4223da1e7c41700510e6e24192d086cf254c5b2836716f20e6c5e98bd51c022d4418a836716f20e6c5e98bd51c022d4409082a927861a721b3c3cf06cd0f0e30d85850a3e16f492787f286cf10ac5c58481179a0f0c5e9842b17160d9c5ea8bcd0c5a387c5cd842b17160ff42e18399081a2ea41b884d1278649fa206c49918de0e948f643fd973610ac5c58bc70c36147c2de87f30d1e17e42638bb4879f2f541e783c317a50f3e5cd842b171618e48a98ba9192a1cc46db43c397aa0e6c5bc8b65076a254a1cdc42b1716387c1e184c109ae2ea45cd8bb509160dc42188bf116620a941cd43c388562e2c1e783c30b2a291a1e7c42b25bd0f0e0cf83c313a22f5470f83cf0c3220749de8b9b09aa173459885bd24b218845e343cf88562e2c2e185c5178e2e6c56b83730b1e0f3c3e0878d0a7d0f3e5ea86250b1e11fc32043a38c4630a21cdc5c507462f541e7881d0f821d845cd84d1073622721e7c885110e10ac2f38b8b0852162406d85db17990f0e4e880d312e62d940a38bb4876b2c0490743a397aa18940ce8b790c8a1f2c36a8db716c90e6e1b8842b17150dee1b6880886df2cc465143678b1a291a091c30302450d96914812e86af4a6412a4355894610ac252432b88fe120c23a8978863b11e44bd8cc10902261218bc44d24c90a4614886b11fc50b160f18121058909de16f82e1050a09da189c325234d0bde28f81e085af18649e942d196022a92165c49315490b0e0318578857b11ec70b42bb88e201aa159c30f0b3d0a6608581dd0b8a500213ec613055a0aac1bf8e0c84f709ec13e8a8a85230284358907d0472424a140c36524a909fe5bf8377170109f66c5827b06e229f213dce5b1b1509ce4e78ba7020a25420e2c5c3038909c618683151925072e17b81ca84d7082c29b80811c120dea12cc5cd0be614e2119c5bd0b72354a036cb9f09ae08cc12c806d04d60f8c1398d4904e2268a139c49b19ae2604138c4e1164109ae9488d3e80db08cc26b84c108de01b45dc826b09c22f0a137c365074909ae21988730ee61dc43778781252e142c6a2406d8466112c26b84c10ce209ac40a899121b2266c1b9806c84d716e4237881504d634cc6a1837307fa14843ac86e70fe6164c557426b84d634dc2908373154e01e42c983c30d6a234a135c3e309c23b9c90142338466135c2378d471a7a138428587810ee2168c0a38c8884b3135c12c8d471a7a26841358783277a483a135c46f17d1096612c8b9f07c62ee212cc4d71786387c26b8af719f633e46824233942e281450683e309ae2844260846f23bd088e2718680843734c46a44219890e26d20f5c5bd0b6e33da0f4c5b71b550796186932c83c30ddc46941af8be6486a0cbc4d3032d06ae26989ee832f0414570418f806600840884183974204144e44181a0e2261a007c00f20163fec117900682d719cc1a5416189ce34b20a6c14d132e11c44c44151991e054481681371e6d054609a81331e3d053623d8475130904b6303861505bd048e152834a823f3eec7df867f1f3d01b626385b907c62634439400980da002208cc26b116903461c184550c223832061c5c70a9502de18a82a90242120c1614083842e0bea03dc47500d501ce26d845307a24b62037cc2b0b222952035c42f06ee134421f4069a556350a031c6130c0a0b72014c2891add0096412882f06220c544b1400f801e458411a910a801f) (q (ReplayFast.packedGroup 6 0x14ce14685e6846708cc2998d0a936711d44d5859120dd26ae23d8a96932302d4085805c8dbb017c21389910dba49024cdc18925cd265e33985e693231b7431f814d130f128c17989158e4e4712486ca0920cd23b6539859119511b76215805e8b5727f42c788ec896306ac2c78a8b09a22a6202fc05f0b9216ac4c486550c32169470c8c4b0fc6261c2f78b870bfa1644486405f8b56266c31186dd122a1c5c15382d5058e12c434e84f7131216948d4805f061e31642ca8a62922b16ac4cd863d0c7e264425386230c7e004417991ef034e3aac4cb89150aed265e26d86110aea114a4c8c5ab0b4a264241ac0dd041620d24c8c63f05e6129c8f791c48b571b744cb85ab131211bc2e49213061e26422d5c63d136607bc214899b09ae00444d582a70f3216ac0cd818e935718f44d981ef1356062c31e863f05e626cc0f789ab13a3062416f4997933618fc4cb452b89ae18442958059071e30924cbc4d70c7a004421489970bb60f3c0cd810705e60b7c09682ad00b204442294997885218f400889b303de036c083818b05e60b7c09682a7240a30922d2c9890b4a16542c784e715511d0612b874104b5233e4cb89d10b22233a4e8c47514ed26ce2bd85790a561e624cdc63f065612944cd49ab8022036a4d0d16b0f42281a4cdc38b0c7e0bcc8d8827b0b2216545c3405980b2114a4cbc5950b1e122c54c44e38c4a130c27149938b32115a4c8cb570b1e2d824c6c475090625224c4cb8f0b1e2f2a4c3c4910b1e264a4c2c413050125fe2768e1088f3139c23c497b8cb632ba4bcc4db0c2a226c1c28a6c92eb04342cc4973821e22924b7c1ed16710066086801892db195495249058642036a480c4e708f6312a47bc9e309aa323246ac90111ee27ba17ec59f168a241446a8aa50f82374c4b68b57062a4ccc17e496d93c202dc48f4905968a167c66f89f50c56387c65e85bd09aa25b416b48cf88ea330a40fc6710bcd167e40f88cf171e2a943df9211120a167c5ab4905980e1894602890509c7138c87d496d8b222a122cfc59f17091abe2db86ae903f067c40f4967842a08822d2c4ed0b49207e5a28b57171e207c05b896e903f235416846fd89c638120d5c1ab13da134c2648cbe84e31bf45f786fd04e230f237ec6fd061a207c60541c3838608a24b1c61b1b5d25868ad801892b716fc67e49598b6e1cfa4a9c6232005245620f82808bdf17bc65b85b919b513fe23d84fe921b29ec2618a789217387c6f88b849213162c66c4905980e130c602468d8f161a3465849018992135465948f7898e27aa476c8ed09aa133c65a48ed93e213344f548e7a532096a470c3532011237e52c817691b30db43bd48d5971a120c4a2441d861a240420e48d3898649c2467c47b1709233623d8cd29197171491a4197885e065a3a8c62905ad006600c87508137006404d4599803216622cbc0190b2d15d600c8574879f00641e7427d803209f2462c0191c65064600c81908053006401448c38032315a460c0191499077e00c81de916b006475348af80324c92456c019272d229600c8f84913700649884895803239421bfc01906fd222600c8e14910f006450f419b8032066a17ac01905e9221600c927a81b7006406d4037803200da43dc019240d21d600c920c909f04144a244ff89c213fa3cac1c9200117be2de85b719750cd618683348ac313441bb85610bda17bc46f88d2898b123c42741ab898a06aa3aece250eba1e52439d0af096521762c8858314fd213e20a8ef8909b189c16b4849a3c2476c25a90e2908f0784422cf0300d51a6e34d850c906f07b4964482f8b7a1e823f7c30307f900663f78018904b16e46f44803899e43ea3f7c42b0fdd1fce8208f1d03fa40ea196c32d02d51f86947904e8fbf3cc40fd8f2e8fa707f484447c5a2a612643038e648f5b171c3ed4705880a1c123d0c659193d15862de85608f3f081c7b8460f8c1e1e7c6a6859319c11e7e2c6858719b9183e5418ab50b0a2ae2304c6130c12183c30a857d24f20a9a3cec2a916991e2685d81e31ee91dee26d84588ee71814303849b15e11dbe29481b50a8d1db623d84751635026e04d8ec88e4f487c3938bae8ebb1b2c33f475989ae11623a8d20708ad05366f1814c8e8f1d1c85c840721791d1e2058405218917ce4fb8a0313f217ca3a0c05303b91cc626689aa811f023c7c8400184ca038400090aa8e570384106880310451c9e2768bc28e4b13b46a14723839a2b6a390c475175914062808002891334a42448d488b2f171c2cb84d906fd1c5e30486130af11c2e59e8b330b763542384c5bf0b7a2b2a381c5850a3e1fca380c61b21651bf640f8c5c8de31bc45c485951489118e2c785bd08c51be64f9858b134d1ac627186b08de3162c66546ed91660d5a374cf21026a40ba372c33527b6375a2cbc5970a891b7636e85910b2a324236eca6714dd1b6e2dc8e948b2f29340ea854c850b04b41428596839703840e5414b82be052a0bec0dd1b7505ee0be817b2161060e0c1894a8d9f0c1c33a866f0cd219cc0c38ca68d9325544e9810517551afe9088d708d6f0bcc13b46b585d620ca358c30f0fbd1a9e42388488d3b184c304860f0c2a070c18c459f862a167a235c62908661384320929b08d51a566988d3e882b16f420a406d89b601b2340c62f20e919fe2dd8b2e8cfb) (ReplayFast.packedGroup 6 0xa9418184d90456096a3bac5c3102a0e1c67981d70ede48fc3ba48cf88f631aa2bcc63d0bb607bc2bc43c9879203c46cb48cd88f611d465048b19622121c586488f973e21762dc8366900726ec2e089fe8f57170c70687ab0a8d0e36222861685ab0b5431f805f004e1ee41c686250c8a200c3e486bd10ba162c669919113e521764d3919114f50e361c6885d0b16233242ec47b14f50e36248838c900718942ca8589071a26b427388028b57495c21642e180220b84706805b113616ac17242e18b86184c17042d98c260b6241ac0110a9a151c1c488c08373184c0dc46f5811202342a646dd8dba162c2ca897c8dbb24b42c489348b57170c3b793131c86075a170c52905ca4c4c6bd85e685b3181416c41b98372151a16fc0110247390c1e7812285b30b8416c82de893f09e491d438d8b2a162455542d98ede2ffa16ac63f00be009c0d38e2d19e6016c292863d0b86004416a8c6f237e07b4078839d09ee1bd41ad84ad24aa0b6471d83f085ab38b4679805b0c7a170c1c6835d093e33541ac8d9701e2118463982d5058e048c0dc450b861e3fca258c5b907c63ae2249c4cb099a33b21bec5bd0b6e3432165c37d11490a2e2de901080bf017c039842b00be0a2c2b484930b561b7425885a50596133428545ab8b06164490c8a61126a106453844938b56160c2c89219092624d22d5c6dd092612c22b5c56b0b551e663cc84e709611e6627392188b5716ac90c879921f516ae31f84b121f6121c2d588ea8f33160c2c89219090e2a6a2b5c56b1a3212c20edc0350042076a386c5830b2216f4546428b8516017c21580728b57162c54c45698ad216aa145c28b0b92017c38647258e2e12c44fe8df08e2f160c2c8921915e62a32386c70d243224042b4470d8b562404258c4b115511b76499858b1331177e2ef8bc50b16290a2efc58322b1173e3928d2a8b572adc2c58d4e8b4b341c2c58a8a8ad7160c2c89219099a2a322b4c5830b222aea145ce43051512c62c58d4086d748645dd42ab8302162c2c1888f1265030622983d108ad01ce2e7885d0b9e242453e405f80be01cc21485a502160302039c05f00e649b4155828b9412387c90e862906d64c5a039c05f0962177c504898900e64d8470f863f0c3218a425391ef154a4ef42b48fab07160a2c3cc870c8ad3017c258863d1412387c03980110b5615d408788af0aee20dc2b488b48963109c2b585c505010a2e61d85cc85030044442932101b501ce039805f050210ac21484b11311030621485a50022067406d8885115e0c7c0f7828b0e2e030411444b1919e1694504819f20ce06ac2ca84b08b4b004472185db0587067406d4281850201cc02f863f029a0b0c93685df2456042c3148b2b0b4a449487d93388bbf49b445842c380be01cc1558a090ad60664161456b802225e4213863d13be221445781ef051615e42968228858727ec07542ab802225e41528e4306061714457819905861804155869d0e8103ae31f814d01d514ae26584d115110c662638a06850318fc03984a284173e44105910c80e70c6402f80731312189432a86230c7a14ac21484d708ae116430686110c2a10d42378281237e15dc0f685df0ad6254c50485aa8a5701cc02f926d11620c6450480731312189432a86dd0ef647bc2d540c18a5a030227ac30309e90c6602f80731312189432a863d0c321e3c18c84df226614442b5852b240a15dc0cf8a090b9216ac70c87e30bfa11fc46a431980e61e3c02f89890c4a195431e8011063248142b58a09033e16ac237852b033a22bc2bb456b854a390c18185c50ad50c66039878f00be153c93686dd1162042c3ee883509b647bc18c4835a46202340088453240a16948f7887b23d6408489291f51f7600e441a48b1802222bc72146dd80e6071a18cc319131116ae65188d509ff16542c78a42863328242d59066838f18fc25340eb9c3e419c6f8806880e7017c008842b12f203ac6af801300e6115422c877b0c2a19c433a82c3016a282490e810b08b2130422a86150c2222c4311863d002203041ce831900ba23d42bb85e31812419c03484ff164d03060f688370182071a161c6dd034606240f6877480e7004402f89791abe004c1be8385078a01cc59c81ed073901ce008838501d6017c215861100e6114c459867509ea487416144438c7a25ca075c01100be25e4311863d07960f5c1e88d5f002624342bb8b390bbe178c0f6895301d6110c43d867706062642075c62308ae185c16380ea921b0f44237861108ae19c433a84c1121a01b24bcc321063e277a486c52d00be1b74486497385ba0b7c0f7812501791b761528e430ad704243a0436b98ee419a161c6291c3e282416142a789d6076202fc05f054e00441e7405f8022017c15385db13be10ac31e863f0dba0bcc4b980770ad6357c4cd812d12f20df41b5499b854e176c2ec8011020d25ce31f82f30c7a0b6c977899a854f0a9c02f86dd0c7e0bcc4b981ef0022062c4ef40738c2215d403949738c7a15e42bd87170c220b840c9812901de3ad41e28454873b188c43d88c2858743ac65142a78c7e0bcc16181ef00be18f400889df073a0a9c4e8439d8c7e017c215801105e60b0c0f686dd073a0f2c1e281a712e61dea4bcc1a7031225e416f42c38c7a0b0a4f1c629085626cc625806919e243ea4efc42701b5)))) (q (q (ReplayFast.packedGroup 6 0x34bc10b87188b1f163c2c88a3480df002436184cd00dd1cc62e1862124e503ae138842b01d519fe33f8c0f09a2305a33fc4cd09963032075cb2b01d5167e177834a81d709c421580ea895f080c33f4281801212ba075c0eb1c3e0a044588009119a09443b6828f0e9e202c390428180120a04716836d1cf219143e084fd1c3a2eb2140ce1f14121a0a075c27101d6170c140859e8e331dd4621871881d7282407546a793fa16443988a89099e26a22bfc40f0afd0c3600486a70f6a164447687ab061a295a3dac009149e164435347ab94ca164463f4775944e16445944719943a164457546c380123a34608459f84e2167c6d08e2d06da1b0c37cc9f9162a271a378c6f1181a13544ee46f189a613444ed46c3801239e413883670d86275471089c68d87042423a847b08562e8a2cfc59f0d86164487046c3934a135451d459f9412167a341c00920ce328c31584ae8b3f167c34185910906253a341c483124d167e2cf84931ac5167e0048a330b222d3a257ca570b2230ca249c6550cae3e9469a43c98b8216e459b427184e21bc2084c6190c8a04243e042718d0609c4004863f0b3d0bf61b385b916fd09c634188d50d860bf429290f70926171c26c86f9011218fc00483c905d61a0c13883251f2202ac116854f074612bc1259137106600048c146f98d060d9c5bf85b912150f261e486c28ddb18fc27f46c38c7e0bf401386830dba38b41b680090c321b0c46a8e1f0fa21c641b38ac9171e020c5ab46c38c7e009c30c86c28dbb1b7457f85b9160d1b762dd85c119751b0e70f8add13b2202460146b796fe131c5c1469f949e292a341c595001228cc5258a35016e249a2fac76f03ad163e63d84cd18c5124e2498a3d0b2a2e02249cafd092600242c78595171e2dac74f8b448b1f00245258a371d3e28ca2c4c5f5087d14ae527868289270f2424944ff85de0b7a257d2f1264207c2249c4af05f90f2616f800927c10bf617e84ff170d0bf6004863f0b1e0bf21cec525002231bc2a291bf03da053a1c6c6210a820e321bfc65b0cae2bba1aec30707f90b562928d9706b246fa0a7c381029d09de266869f0d01064e32a86571aad03be30286130c161844310827701de04a406a819312190a263138b3a84a311d44d5414f8a4a0e241ce40f38826105c72e405f9362162c50a4009801210ac02f800901e6053c2e184d7035618fc01392e306fe1884637842905aa004426c887b0f7224cc91b803705e602ac1d1835d0bce20cc2e4930701b60a2416d80ef1cca11bc665825086bb170c008888704960d742a3437f8852170c26b81ab0022136443d8c6f113631cc99492d50bc6495472e42d5854a496496a9328835700741c481ab1069094662584ed1765053e004863f00be009c2e180f309ae053c3dc865504a20db458e88e50355094630c82d50df209444048b051441094653a858b197106ae637862100221514308860b0c0a264a0a7c5c318de18f47168cf30a4a4172084c6570bfa45ac2dd8aca81e70024128863f00be009c0848cc5029e170c26c893308520dfc2f383c903aa124c1b687b90c4a06ac662895f01e5124e2e180110a8a1814460917d05e64bba1e4c4d90dda15321bfc0090852094402f85c30c420dfc044824b101a13ac3da437f801210a40088251110e18fc02f8027021233140a785c309b224cc2a382f306bb018c0c982d8829f017c2e1862106061bd436e848f11961474230410980be170c1ae84d90c4218fc008863d1c5a33cc292811300b61eac1ac8d971cba0424078837f1166096c334814f18e60b1c19584a502a23e4c8db83b712890dfe02f8e2d06b2178c72e42d58c3216542c48a2b135a2024546425180be18fc01384af03561ee44af8250835706ac2ca85890fe226b2128c6550b4e0dba123c10d25b1026e8108fbb21961b0c873400985aa017c2e186210022026c123800907063fe463786110c1618144ba92d880130024128892d05c318fc25182f309ee2452128c09b060a091c16a805f0b86188400882e11c860a942cb84d903aa4a644bc84270066096c994825085c300242d3829f125a1dd214fc29f0926132c266858b150d0a7e1e4852b09a2162c67f427d9a8a162c55742478136002431f805f05aa170c2a68383125a13dc4c385c30a9a0e0c1bf85470a5218143058387002209f43108933094648f4213832f09ee0ac4008897905ca049444285e701461d2411d80cf1812091c5128a308203207c15089de8137026c16a805f07063fe430885c30c7e00246378b1d0c16181491f801104fa188417086b681370b54213923f0012069c14f805f05aa1d5408a801104fa170c4758e43054a0c0c2cb84d9121225e412d82e50506026c08048eb801224b44fd88ea853f017c2e1854d0a7a002449689fb11660a7c475493383e64c4c8b3437f8b8600442a6853d06fd0b86008897905c124b623a847b0791243629481f300c524266c893131af6265c82d48f586ce16e45c848eb8b4e1dd670f836e879334742c58a9681e710bc07943219a4a162c55040f395c610fa004c05f05aa170c40a863d19e60f242928da1002209f4310863f06421dd417980ab18e63aec251814d001203cc07d84f702a243648e247758b860a06213819905010c860d3805f0a4a15e416a85c3102a109c008827d050222cc19087750b86) (ReplayFast.packedGroup 6 0x620fec1fd01163e4a1eac4d7074614fc1ea8eaa84330864000862b0c821efc3b5894f1762175c5e543d587aa02aa19ac2072155086600080b704320cd22b0c927039a24e219ac62b0c82195c2db87cb0daa1efc3898493242a132419a8b5c843302dc000862b0c821efc38987c11ba615ac10c858b0c7e0bc41aa8560843318ac00085b70cae18fc2518571129a08644a445718c7e0bc41cd456b800218ac32087c10f1a214c1b680b70f7e1c4c6e9863f05e215ac2b8858b85be15445628899146915c626d83070b8a14fa2b5c001016e18ac32087c10f961b543df87131ba615ac16f8551158a4bb451a456b8b6e195c90a863f05e223bc2b5894d099a251a2b5c1211bfa156a05bc94316aa02dc5be45698cae48522b0c86f1d560e5229fc3a30c1a02ac22b8ded26c114e664b82d68a5716ec2dc8af489ff16ec2dc8ade873708741cd415382564dec07c815289fb361c5774493938224742a889be88d7121c2b0407380e6183a1f7c47b08d50dae300869c835f17ac0d7435788f6234a1a9c52d106d01269a0801d01a619a433380490096237a18cc65713ad096630d8258802f018400b426b807e09aa111c4c304450866265821886270edc904427984f214fa0f4c65703d106be32e81ae861b131c1f742df92720ee44a0428189922e4a13ec98309aa2482138c14d238d09a60008e1f16564852123c00105ad09064f484d5193908ce09890cc8417387c90a41ff8946471a0d5cb9909a22e9a0d4c12b279e10dc7324147886613b40a3411980664bca02fc9f9162a017a037c4c919d101a60348a0b09a22802034c4d309aa33ba02fc65f13f20c642f94015a14a04d47c84001800209c403783130356082c215849300d100161c18b1c8003017c03780090c7e000418384db000a357c177801305be0c92002c5c525390006138806f00be17146c1800106060a94721827d003e4b8c27a400184e2109c037805f0b8a360c2a7822d0756002431f801105d60c3419280010542178c44391ad02f2001489b857b002a0f34931910d1f2246949f18241040a1024806916301ba0462002cd2303e2458c01a81a907ea46942048004802b46b42899137234207fc29b80148003002402f832500de17141388d83061a18fc175842b0d4e153c11683ab2306091c3aa900d01be000433a8997048a17248b1823304c611bc13481dd035206d489b82030f0909a61c2805708b100063aa91830b8a08b482f82991a4601344198000848f002402f832500de17141388d83061a18fc175918308561a9c2a7822d0756443410482470cea265c2e4823308de09a46bc835704aa40340d481bd01be44dc132878484d3007c1c283570f661162123d183045a417c12f8d230ece0006000913684171c342d285b91566162c6a540eb89ce173a037c05f001218fc27f82710856017c008806f0b2e00cc21392f3001218fc17580eb041624b4004805f09b207d42f185c904e218fc00482eb084e48b48be82690b1620cc12383d7234d09a632287bf242214ac525420b80be01bc26c800904e200442cb8033084e4bcc215863f05d603ac0fa801d075609a4496820b048248f40a484a3236e46f47c991c9227e45a41a982050e69082e1d58b1d255213ec1e8883b236e46f48e4913f11c2444a075c0eb09b2188421585c5075600242a785251c5a33cc3f592a907a2182443a820b0bc615c44198251236e46f47c991870e0a44fa105c5c5001214e2037c05f001218fc27f8271085601bc004820a84d3017c2e285e6841748b42b487990ad501be31f800905d609c4215805f06260c1c134824d0bc619e43dd84c11366082c9788eb500dd082e6af854f0c7e0024175827107560c34192806f0466469488683cb07a20f5c20491a32342082c1a985370e8509f694c874084670024192830d092618fc175827100de484c1e88281234218ac119426980be0c4c138827d04d100060008f9084fb09c42e4842b0e4e278a134c42b13661714183842b001218fc175827d06d608b4186832500de460c7c891ad07a209a439591a084fb08b400482571a463ad42bd928d240a0f34128827c86d70f34078857a846708cc651431384e20c4c21581a686270024376805e853f11d44c5427da392461c8d88f9304d21caa123c83f10950586300860880df0024186831280d30dac38b8af30b49017e138842b04e2017c03781ab02c22cfc6788e1f00d2002413e931c8357170c00884db1ff20e0c0d58611048e23020b0c271085601a44968069053e13f2084c4ed02c101be03485de80bf09c4215810904e21a0c361846f00de01a4879805e8d0701bc034856880df0424034827100de11bc34186c39ff20e0c06885290e0e2c72341c65514121c92037c68304e204241c18b1d1ff214a40048069245a1b0c260806e8d87170c0d581d68d0701a43538009245a01ba2c7c6571a4e121c6a343c98b960d9a190cd25090e3512084c3210211064e61684871835042603483c913f6017e02f8b3f001248b498e8109157e064a1e4c00900d248b44fd806fa0ce01bc2c583c902122a3c2e08a2c879326a42dc89ae864301a4496427d84fa121c19040eb8c1602ac9548e0c80df200c1e481091a1901a6138842b243a09c40758da11412387c341858f00de43c40348591099a2a4a037c06f0c5619143e08dd305f6)) (q (ReplayFast.packedGroup 6 0x4679826f00320c141ab8b2b16620d9c32b819286af170c3108cc90c160da2137c01904de1bc4067426f84de0d5c5c886f919e634840008acd0b821682378c8b316390d5e1ab86f10916121c5a2842b16991bc61ab8b4706ce16e413786f10e190d5e37b8cf30a7a07d400c863f16620d9c15280cf0b721d9c1ab8a3a8e1b000410546f7800200641378cf30a7a07d437b870d0df2082a386ccf30002121c4e58b9514822ef458e81e31166033c7ff80a515a11c1618192348def000413786f908ea10ac31586410f821d844358b9f192a2e3a137c0050dee006431f826f019e088415288bd1a460d5e1778c2e84df09bc0008a4106ae28fa37bc26f0e0a2cc467980010dee189c87585a08e0b18641378b310002191c3e090eb1c3e17f22d0ce1f05ad09be00284d7003209bc18185c707fa182c2a3426f811633cc13785a10c7e1bcc177883a8b4309bc26b8019000218842e180b51436269451d80a5069a1f34809426f99e6000431f82ef011609bc3f687050a3a471a137c4d70c7e0bbc04580ab182a1684108854903ea1d341378c2f1472286c52289a5147602941cc900e8e0b404c88a91891f2e08e41038925092a288237bcb8909222ef22c4c5890bf91a0e11c900e80d301a43418b0d075a2c3c2dc8b228ddb2cfc90a46d390ca29aa1e0cc9b191a0f044b846c3924628541e0c39907811a76312865521c2282416b44fd8e121a7210cc4fd1b0e0862353c47d23211a7651485c11515060690a884d03010cce4188f6d03f63e2211ec23d25420cca346c68d1c491a5654e8a870cfa2a520c9c19324290ffe1f183fe8327064c16b4687839a1822128c251155a11c454f4683961a17042dd83ad19ed19fe24189948c6b347c1bb8d02873718d446f406f87320e6a034c619136a190403489f90f824ef403746758a0240e21dacd13076a319a138c4a304e11976451865c8ccf17b430445658a3e159232fc475119d064e313862b032518d602a8634851b0a349df464d8b7a193232ecd0b0b822cd2322c61b265d0a4626890a6832f11dc0cb425d852204c412e46358166237a307cc83191517ce28f8563186a14ea0a0c8ab0281042608485f2802b00548d346098c363fd22c7c6550b1d18069878d36891312244d141098212138469d45f38212351210dc21b09c21a52047c08f214908ce83582331f7910568fb841522fd177e25a8fb88297467c874917f23a641ac0a590228b9f3c640fd8f1a8b53207c1e7834a8b4b4dfc1f045a18b8614a42a5457189aa32ba2b5c98f09da268a2b4c4d724b1156689f8135211515562b485550ab246ea2b4d13b0aa645122a8d1b90a2514fe29f88051ebe0804884453fa2621e7c87a452ba24a46741038fba8993132410087e089934114098908c824736cc0914493a1de3ff411a9128882b16a48ff43d5904208048a483b122990ee606a81a282fb3ef40be9022873747cc8f385a922e904ee03c813a858b07343ae428181b24daa120c24111ee0a0426a8edd13c90a0664e8c8d1dba326a037c2c500de27da0f2c1e509aa0a02190c32109aa131c4dc4321936e132458742f18c4e189419042598c861f049de878d04b10bb646e85a105f50b7e29185cb0c690b162dc89a0852f133416b405f8cc2017a10cc5b915cd084633a86731be507964e284c71391071e23a847b174500661b381c7127e071c00c862b0002186432193bd12962cc43d08946803300640e3862b0002186432181e50f8107fe23f8976816f11fc48f4019816e18fc17681c7131a18ac31f921d0fee07fc00c894e83ff000432187c10ee211bc6b3836d0ef630949e7843512960fd44a3867d07c6117485441c7890602de1b381c7016e00045a186470f961b5451992ed1585071e05b81c70002191c3e08619137a45ac5a341c7816e071c2dc8b46838f18fc05b81c700020bc40ff91f9003219fc2b441c7816e00040e38b4f0c8e1f045a48415168d071e000863f05e202dc2e286470f921af418383d5169a2d4c5f68b4a816f071c0008211016d079648e916b128d02de05b82190c5619043df87130f821864249916b128e18ac32087c90da607945ab8079250d086631586410f8218644d2916b1475084621581a7038f0864315863f05e2000432087c11ba6071c0ff8211052e0b1416f842b0c7e0bc4252839a858b000431586410f82374c5aa8ac701062df214bc63f05e20b142958297004d0b16609863f05e228dc4a18b55158e0a5c10b808916d601e47bd42118c7e086400082f1038e07fc2158cf30c5619043df87130f8e1ab437b87c11ba60b1429f8551051e0ee416f8b5716c601e410845518ad624f42a88aec8ad7148c0f18eaf0ace0e64572453f838e086431f800105e207fc67982c50c5619043e08dd30a57286c1dc8a34858b000431586410f7e1c4c51b894316aa2ddc15482c483ff18847598394838f000431586410f82374c10c863f05e214fc29581c70ad60b7c0ff863f05e20a5c2538570852f304c0008da122da39dc3438296838f18fc17881c703fd07f6087810d1181071e10c80050c7e33cc29582f1038e444c2b581fd227e162e3db81f6838f086400281c683ff00040ff452b8a7e000432b852b192e48520ffc63f03fd15ae7678a348a7f18fc10c91f90032000431f82f103fd006626d8027000a165c1c184d903aa) (q (ReplayFast.packedGroup 6 0x110a113c657096108466c1839c8417149416c41ff84ea15fa0c1c15d030507f61de826a83e717ec2df885a83a3127c17241ad88660c32074c46f11b1031e07480c7008a2f2c5258b9f0b2207440f98bc308d62eb41528221019e156c9f681b3035907ce0cf81d181d22e7c4ea84d5008a2f2c2de8a4b0b2205620d6c5a507cd03be23d867e81d3000406380e91bae1f1c18185c5054a0d9c9df86ae81d300040638045172e03a40778367019e156c0d98bb11abe0f8c1fb40ef808a2e5c4e686db06cd03a60228ba501d211e45dd40e9833e01145cb8ba509a2375c3e0876110b61102063c045018e03bc074865d0012292c5cf8723035a2f0c26681cf835e199c16b41ad833e011406380ef01d200245258723035e2e7c32e861913aa135492781939c4a0d9a074c0c701de03a40e785bf0012375c3e086550c3206b40c941cf833e073a0d6c0090359073e06380ef01d200246eb87c10caa0742074c0091bae4ef432a8619159616f40748ddf15a103a60cf8acb0b7a002407441ad9bae1f043c6931506cd03be0228bcb018e002402280ef1412067c5cb86f9177503be02280c715a60024312865501de438416b40c78002031c0228619039e13f40d641cf808a031c0e781f315b639e40c041f3808a031c0e7862503022b2c02280c7039e1c243128655052e2b420e7cbcb172e189432a81cf0b820a5c5dd41cf96521334504840c818f073c0228a4b033e031a0e7c1cf0c7e07cc39182ef222907ce0e780451795073e0cf81cf0c4a01140c0869c83a3079465741cf833e0114569870901d106b652586551bae1f040c9c70d1481060683c836681df17045cb40c789fa375c3e08655018e286c51d8571134903a6190840c818f438420640c3860a167a05bc01f03e9017e268848b06e2031a022ccf300be011406180e9016e03bc1c191f904dd03be061863f029a030c02282e0816f03a40028b1d01860db40008b2b016e03ba074c0c323de18fc02282f30186000407440ef8c8e090c13440c38b5a017e061805f000a331c061805f000a07fc000805f000a030c42e87170819030e02f80050002169c32087c90d7a030c07790f31c3e0b5c0c08d051a1e32f41cc83ef19f506062dc850d1a8d03be061805f000a170c0228193000218fc0c0854b01de182c1d14181973e223c1b68e1f0b4e19043e386911ce227d436189b0818700042d386410f921af40c081ad10ba030a0c0c1cf0c16017c2e18045032618fc0c083a301df0bcc07741cf8b86152c0c0c05f06da011400085a7000a060420685a70c821f1c356869103a213540e781f31732172c76e8715061e31420f9c3b504f907462d381d106ce273c2e58edd0e2a0c3c4f041d18482279a0c0c05f06da000432087bf0ed648443e386ad0d220014022885d039e06040e885cb1dba473465941d198ca25fc67a4181830232ea0e7c3c114d106b6875840c830334349058cf6818f186406387c10c8217ac8ec40c78ec2162202fc63f00be000406381599c3e1d42063c8f50c7e017c23a80010c8e1f043b0889d06da2c72061cb952322271205bc2f11162163c16b405d8dba0b5a022ccf3008a001402e40638c2207f496c405d8b42018c1a0805c80c701740c9834900c5017602e819f02ba000431f84a3029a0cbc2e18b1d0a7a24cc8cf9157224e1f7439d902280bb011400280b700ba071a05bc05d13f6000437880cf018d018e2e183690a7a24cc031405d8856011631f802701860a9402291ef00ba030c045819309ae02d402286210b8633cc0ac80b7127607fc052834d0301030e31f802700ba030c02291ef19e601140c9805d127602dc0ff80a50b82135470f84d70c32170c04581cf068a03bc1b687fe80bb18fc195804580ba0112034c4db003a043c46f404599e601141528068818f2cc410540698002011403480c70c7e03a625391c6818f170c310833d0686357c70f80130cee130406386250dd901a60348045068e0d04074418186720da413c806282b30cf41a180e880d301141528068818f2cc44da4069963a01a40008e1f13f62cc40c04069a4ce0564022834906820d1c675836d044e02d40c982b100020a8c04681f31c3e48c403484eb182a14648b491a7035a124c98180c721b901166798044839f188433b8b2d07b9011631f80450dee011408980c38b56171c181825f0c4215a430580c28227000408940ef8a9203bc10841ad835a189414441ad9c3e0c8459882d682272cc42d38e1f03ca0b5a074c5c307462cb40094045808a017631f8026808b017402285c7060603a412b40c39166030a074c53d077208aa022c5c30c7e0174254832f0a7a08a402287ed0a99011608a8531181217ec001903f209a413c02281ad04c6037c14d870f0dc6074202ec3570b86044c310854b0c161c14089854b0a5208a408a805d003a02bc91b81ce80bb044c08a854b0a4e14a400080b50116017401b86971b3221ac074411382260d5e18283568227170c38987ed022633ac0468229039f0cbc31f84a5039d01a6312881d0f821d8403441cf981217ec8278f27207e073c826471789aa02de24180b683ff120c0ff4713860622cc12f470da02228ea37cc4cd0819168667985a086030aa4180426f89b6030c0fe8dfe832709bc31f81930def0014013419399e600640c985a18442390c20b80be8327) (ReplayFast.packedGroup 6 0x44ec00b842d0822105c3dd913d228a450c89685530ba9005e028816d208615647b48131211604dc89f854b10fe13dc8a08469031202648a1801703220d043d791450aaa3ad489b883b07bd005e028816d208615647b48137227e11a489d83d122720d3c8a183ab0262422c2a584f7013a059c86b817f031200f404980e7013244b441980e1002e02c417c8261115a15522acc54b00a205b482188bd26020f5c89f81332116048c477454b80a205b4821851d227e04dc2b8405183663da42a581a30a3a44fc2ac813700a2410a2a5c1b31ed2062484581310a9515c60d98f6882ff05fc2b4c4f72281014602892608a970b8c8214549a27e156409b93fb208514f62a780010b3514669fd908a89d71dbc9224497a5a60d2a138c2f304e10a9e153801289131c6c33b423d861e08f2238c6dd27a111264e1884f17010cce199853e86eb139c1ba444388ee11c44a643a38c36110a12ec25d074619d2202c01f0f9d0f9688b918b04724052140ca4925022b62017c021005e48dc6af801309d60a040149362876b4ab41cfc5250c7246fc74380d9050e4954778439ba04a0aca1b5c1c9018d0cd6000840c8643000475e43138c362e1a186c6431bae189c67142dd98c22daa142c1d503a600da137c2e90c760bca0e8c6050c26074462d41ed862a197c44181ec84c70a7c244425984b2098c7d982031ed9098e106820122a109668cb8f89040a44ba0f7c40b062507b64d1831512d50776181905e8337338467385cb19c905be706852707e904360338097080a4cfa077d18d228e08047cf40e9800200fe265863d007d02f602d805507c901a626d92b90ef610dc1cd403f8a6202f418380ef007e031c152805b0532156c0d982b4807f02f401f863f05e603a41838623072a18340558069092e48da074c03f017a03a4077836d0c8e1f043c688530f921af463b82590b7a07ac68092b71a2503be05e83070b8a00fc26d862324ba115a074c3070b8a188c23792b90ef618341b68cc914b64b8407740bd8a62282401f80bd021a0d9c32b80e9098e0ed2074c25901d24852086cd09159502f6298810b018e18fc1799114807f05bc086810f0996188c298863f017a11240cd82f3007e19e42e89047099607741b582dc83bb39a41b3403f8c7e14c426580bd0892066c1798623021e113426d85db1d6617442f0891b03ba07b488a916d2312471c7cb822f04c6081c01f847f215507b6087923c83370434311826f0bb6176418640bd8996136c298863f0336114430680bd018e156c08540bd89b6114421a860d021a043c31182f3064207b40f788a524a2032405e82848337043408784cb0c4614c431f8447066a09bc17986790ba20e7c2ba803725fa066a1cfc02f0196033428c419b888e132c19a863f021e19e408686230ba200dc2ba85790aee0e7c0cd922284df09bc06343358c46132c08684470a6218fc2ed85d9061a0bcc2ec85db088e14c428c803505c208ac01785d90bb6043c26d8623247a02ac2f0819b24460eac7cb91b322da44548c4804104c608bc19a4519888e20f4086810f0c4615d444d8037118607b49948ef520c90c360638d9b061a0b8448293288a1b15d496c44cb818600621fbc3f7147110067ca84b51e910886000862505ad02862de83770ff207247218221019e172410a80a119621d5c2004227898e089a22fc47109ce132c1bac7e90d010c4e0708265062503ae075860086670dd4286851903f60ccc22f8f308a333d7422f8f2e8a1b20c410382011081140609b8801026a40a2260d125233a07ec8aa437586ea117c83f87d31e6912ee8268f810262426a11ec28f047912c6492892b125224bc4988ddb126d129e62086e9026e04cc79c42338a6a08cc2538133026e3cd41018f30894f13247b882031f1508ce1198133026e3d1212acd230de60952252c12114a9128e740845486eb0ccc88243218c0e0dd204ed13b08164502037c0090e2900b6066802f0292004404f809d122e243c03788c88037006c0168db30d99018e1c180630a890a161428320893f239446044858b86188424287d489270e0c595448b8b962f0a23cc63d1c5a33cc16a805b20b111ae93e886c88a718745c044438c3a2e92220c3e3224110ce56085871ab10a2e30d828a86870d0c1b343f7839a2b221f7cc3925161a9a1e0cbf10bee258a1daca3f039a2b3a06ac0d502510e8e00185010472412a1cec49925290dd630886151d750d5e1ba8b90869b10bc1484343885e11cc42a433d8caa409a19cc4ed097501a6056806885bb2c7c9f682dc81af035406b85dc86430ca409642cb859622d2186c2e10b310bc63018ee085c300d477142d98b8a4caa061c1930c7e14c406382971b360a9406182810052390a14dc531052f042c06342898b7e1a1a13ecc3f0d7e1e2a137ce430215064e137827d04de2d1c315826b0392064c321427d8b2228ea0c9c7c10f1a064a137c0010b7a09ac0e481e5039d09ae137804521c20114137826b001209f43148d3505ad09f6137804504d106b627681ac84eb00241b3865704f909be137826b04ea00245ac865b04fb07943a842758b6e0d9a11fc0a5047d09be0f2826b02b300242de815884d7031c00c42598c3209642f685eb1b5d09a642e8b9680b3114c02c921708a1090e3b9929e83b348bc009804303b24e7c2784241855a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f644a289270b260d0a053c94f09a2014c4aa84b308de16f430d80a6820f041c086cbd904de1942083c10712a2253c4ab862f128e251438185850f161a2c76e8366820f253c95d8945020e3a0c4a44107928e0dcc4ab86550b7a10bc23984d117e1033600d89470a4a18e44a684cd24420da471685c30966016c16a89570942205c3b792f906ea112c6af81d70b92004c1fe824b0bcd014e31f805306ce14842db895701970dac19040a987862542029c95500a602a44a8405386ce255426580cb1286255c2e580528197255c4aa88970f821b141b385210b6e0004313921b0392032c2e589670b5d032e4aa8625021a24e2064c67d06cd026e2e582df0fce3e3a044c089080e103c8f44089a3ca10248f84085859204aa03bc449073209ca021cb030a8d00ee2dd8334805b085c11e401b8a3a14542e1851b207a00ec00d802d079e188433485c306760c2c0218869111a00443148a12805b170c28d8621207a00ec334801b067600b42f3824b199d00ee2e18621246a033404286628037032c2e1842b0852357c01680890076067c0ce83470246179c609801b046e036c143883311ca0d94258944b02a1006e09188e5245206d4989801b115d00ee016842b0112032c2e18043020e092c2f38077048a00ea03bc01909d620cc524403b8c42357c0098107072a06840c481790192170c016824b0bce1ef436781d50856022406584290eb6010c16d812d041600ec120807711861514088838102a20cac8c38f93234e052c106809a820f10ac1848043004d032e72380438b86188428e851b24724a0c3018e3504dd00b601685c30a3a2fd2016c0cb27e200b201dd12b0bb900b60be80cb19e6170c310842b0852178c022903d0a8e2c7402186110a5213ec013802d0f7a222408381d103f200ea0bec0cb06820d1c06640cb82fa066c02280ca83370cfc1a280cd8c42170c214851b0911032e215817d033e022c6798bcf033a170c31080cb0a3602ac3f7833b016a033495a8c2f1b22093c307819b250a395403c899e849f462c88b82071f31033655e8ac1145e172c1f240cb8856022c0658287049d032e0be819d19e622b406580cd0bb905f62e185e719e605f2127cc2f149105f6215802701ae068207ac4d50b82173206fcf15026a3fb204dc2b1013615ac004919f23ee408c0be91ed04ce037c07a41ff979e0e6454141fd836e1df20d1d277146506461408e30831b15844a74153a79e49a40a9417f8c3a2d220bbc105169105ce1b380011acd05be0f18016821b0d9c83c892681cf14942a288b909dd02a600c80010c7e250c17980a919e644544a785610b8a255c6eb87cb0daa014c2e489410a661f0a054c367039202a44a785b70a420c844ab40a98032250c4ab80a90b92014e0298940815338b4292863d240a15da053c94d067a255a04fc09f0c76196c1d192c109e64a0c173846f014e02a41a68ba281532cac0548b6f16fa4a8c15d40a98cb61d2c325830f0d720aec5d640a797762dd41cd8bca813f16f4134409d8c22150422b4081815a096a03ec8151c4613bc02d879080df18149634053861e01ba023c63919e6011c1da405180021d42023d2830b8633cc7168525070e0f1c2fa857c80772f3c3d18cab2355005e053809f002e0f1489c4017807644fc05383ab013a410c0b98f69007a357c89e80171c92392c1a8843d228607f487780470d4601f404080511ffa20cc029810c808f0274821803b227e10f400b81731ed2357c89e8351014e00f41d5914303fa43bc329832706f20fec7fe875502ba059c0548046814f027c0bf925506c605dc0739141031a1454053816f034505de04f8177227205cc7b483bb08d244fa073c09f02fe4954010809d208605cc7b4803d002e392472580e700fa3ff4640874900a1039e6af913d080e039c0bb913906a2005c35086d707d213b44c040e7813e05fc92a802102ee44e46af913d1c92392c1fd80e71ff905fe209809e82ef481404f41738fb2027c1e6841302e6422c0c487a682e744fc04f83cd08ba05a48a0409f813e00ee28e803a82df44fc04e92b90639027e89d913f08b6027a0b4c51522650436127874881eb1a9408640e799021e5c9718d79199102a607390d6814f107c28886c0813f48bc8a0409d8076146428a851d2282117489f40519ed2005c040807d106620ec9ef8ffc8077005c27b90d92281005e0288f690a92147400b81a302b606248a0908b00760f2c359403b8a3a16ac00bc0511ed2450c00b83bd076e44e4902913a802f00ec28e809d08d245148a18011002e3ff40288f6901ba0184048857b0aaa29fc41992cb226e07fc8a085ff05460bd204ec417085900ee00b8ffd00a23da401d83ab07960f448a18011084e02742f18029225a20cc89b8267215608b411882392252304c877409da27244ec8a183ab02ba005c7fe80511ed200ec06e9145056e1cf43a293590d5602a405385d307f608b441c913d02de076c1fa40518fb2014428a9141227e022c1e6845b227501460288cad2085026608a811101ea1142028d13f255244e40818133087a422c0c4923f11de20ac3bd805102d2435c04c913d013e104444285a88133005c7fe83fb19d212d42b44051820644fc099908b247e06244158017258a05da00bc54b00a205b4821817302ea392472585591ed204dc01e913f08d2) (ReplayFast.packedGroup 6 0x41dc22c90b700720384049817b04f60eac058840309ca13e4865422189fa088409084a514a2133419e8a568347042c819903f0242068a026c04d0215083e2c3820e82670d2409942c98692028a162c4f5021505de49f817713790ade5618ac5062a2b6a099c1330a7d0ab617082a39126215a147c1b32466097a13bc33f247109b6045846084ab0f8402492368497092c0b7424f86064ac2125c56d0de60d2a122c105014d01360d9804d09e9090673b83a5054a0f547a08fbb08ce3eba11ec72d06cd088630d8a428403120c05341338402140411081330fbd08a685181311f1508063f985cf040e080481b42218a021ff2108cf7321a1082e0908f3a841311f46ca41f986ce0004712409981321162016c5bb0059078600d82d883ab28f408289a483a70dcc1ab407d80fa490a0a5ca4b0b86187c27381d31c5a33cc31c852500b607546d08c6f088a052c37a81f883ab074c716836d09ce11bc59590630ec21dc444e869483a7074c23781d50c760784595905107a218bc27385c30a8a184c29489331862141c185878305ca1bbc08e846d085e1b4a0f0c1d303c107e6936922b095a185c92682ad264d07560e981d503c3126c936936e83ab170c0e9846f1656418c3b081d503c222741b6806f80de15120f0ca53062229aa0eac46f1861074e7008a33014e28ec1b38a3f07c603320bec4e7146605f451e842f1b290206183808083a339dc12a418189aa0602042c0f901090716296896e828f19640a341a18c7a08420cdc65504ed06062e0826c82f300bc2f4407d873e4ab42e38c6f00f9052e2e1814a82a300246eb414b9c5a33cc2778359073d04b600e82a506061f5c47340e7808e017c05080cb05de048a065c0a100be032c0508bc10012011c02f82a50b8a0c0c43e80e70b2e0074721923d056a0ff43eb93050506087a073c0e7177a05444a680a11782039c5de862700122e1424a86410f821b141b38baf172a148c41240e781422f04004804710fa2f0c6eb87c10ec2039c7168cf306da4aa40e982b5029e04b2073c0a100be032e0658bba81432534050808b01422e14520807901422e14023805f1482039c5de858d0b8a38043c48b4c81cf02845c2804700be290440b80a700f212cc3ec8e430bb20b9c5a685c5043a039c0908bbb0b263d12050c04700be17147008b4d014e08745ca8121084e052c5de84b30aba039c1b3846f16562e8c5dd88450141052e5a68a41008e017c15285c50a9e078c85d90912112161c104820d177641ec79881d5247904b65d18b2b038e227202fc36703022e140cd8bc100022e542dc812d00be2e8a096c367172a16e40cd8bc10cae21f40968bbb00c6052c5e1412d83362f04000836702f22ef4074812c8337069c5ca80470b8a0d9c5d7819b17461f6c39384f71ad611920cdc367172a2ebc63b85b902f22ef4259846f03022e1432b8371212906061b38179177a06045dd819b096615742378ba3175e1c9c5ca867d0ebe01aa0cdc179177a2f0c1b38181177616dc2908bc10002375c19087c103921e345ca81e104d603a45d141818cae2e542dc8179177a011c2e28d83174638b4249836d178638842178873178105e65e183670a46172c1b38b95035a2eba0a8c3c91785027e2dc8dd8808f0d9c0a88bc102f22ef45af809f0302186c0238bba813f2904568821702a22f0431c84f30b760b9c5b9809f177633cc0e4823d1785027e5688a4102a22f0431c84f305ce2dcc1478531058a164c5c2855d013e2e520c0c179177a29040a88bc1169a06045d1855d008e2e140538bbb2672042c03c859302423d8c0a2908683032d7c3ce8b4d06ce05e45de8ad1042e05445e08657085e18dc0238bbb0a421bfc38e82fb178505e62a7836715a229040c08b850b1a05e42e18b5f042e066c63783a5073245d40e2822883370d9c2918ad10b762cac5d1861d09160c620bcc17906cd06061b3818102f32eec0bc8b5e830305445e0836715a216ec32b824316562e8c30e85fd0fc62f0c393909c82f32b4410b853114824ce42c3848b0d1905465e18151177a18641b38baf044e2e52031c5c300c6009a0a8c15114822b445dd8bc30c4a06020a8ce2d15a218fc0a881790926009a0bcc3670b760cd45e1415195a20d9c2dd8bc30caa052e875822081972e541b385210b7a2f040658bc2825b43ac3ca826a822318ec94f41078966170c71684ef078e0d641cf8e2281932edc0648b9c819b45bc92d40a985161f02034c30500d1029e054894912ae251c0be894f014e25440bc80cd08562512066c4d11db23c0c38140a992ae251c05480cd12aa014c4a7801b1b42436490e89510002052a066c9470486126c4a7842b022204b2054c94512ae02a44a6801b129e029c029895112aa18b428f87030b0a1e2c083868b07320e742b3893f03c6249a054c95724422514054894f099a066c4aa80cd02a1066e4a2847f00a6253c00d894d000220743e486bd189a251a0bec01b02f32cac4a4894d088610bc0bc894f02fa4a8c21f417d86ee251a0bcc5c320c61d8444e836d102a05464a883670b960dd20a5c3c907a504b631790d9129a13342de84208223014c4aa92830c7624fc18a89408153251c26685310caa02a4053c94f128e16f402989550c3612cc23780a7129212644a684cd0679029e4a7805312aa18e44a384d1014e)) (q (ReplayFast.packedGroup 6 0x18ac04f814882cf027c0488151112104ce00d809f012204cc048809311e6244c47f416380124b920a4c0010c8504ce0008dd6813f219c09987c10ee21b140a48093012a238c48188d1097e17dc04f4149812205240e4815f8f1a07e20a4c0c7012104ce3e0813300361f0406587710126025c44884bd10ed04ce6e98093012a217c18088628213186c32640ef8036039a048c09110ce024c04a886311220bfc6e98108819b4b6421a83f4812303344458003093221c4048819f101d024604886e10ec6206c053409189a6024c0488132819b03bc4458877014e025c70080cd10bd05160ea80a6828716e446b4133848a058a077c0a111f502ce314807b80f611d4571406b81de02cc4ea80ef0266050c0358d0f099a0af43e0897b190901ae074806a828704cc03580ef01d23512099c0ef0266225c3e0897b16d104ce64c80ef81de031c1168531021503be099800901de189432a85bf0a7104ce0778b55168616fc30c80ef0c4a0c5407386fd16e103be2df80ef20ce04cc23d8b5e8267186432a85bf023f17f4084c72f1b6d03be07780090212039c2668a0f08322572084cb5f099a283c5ee40ef8c4a190c3df92110b7e195416b80e7099a2d6405bc2d10a0a3842035c0b7053e039c5d682bd0f821d840358b9e816f2cac2df863f029a419a059c0b30392057413540b382ba064c00485bf039e133c07340998c4612a466a8ea8810f0c7c48240778b8a0a940ee4059a0c20d9a026c51f0b0e0a22011c18d10b617ec0e681d4800712cc02c808b252a016404c8077247a007c0fa8003014e021c01183cd009a161c27b80eb25f5013691c929500b248f400f81f50006029c0438099009a008c27b81090692130204cc0590b86026203bc003014e021c94a8059028a01dc09090cc813348cc5fa407780b2013400180a7010e01640d98023252a033c93b912680b3029c94a805900ee170c941821d0c0642ec05b87fb022a05c460a408788fa028203bc059004648e494a807707160ab404380350131021e02c80770172045c94a812b0726007c0fa814880ef01640018023252a021c03b831d0f6e49b40fb80b3026639ec0858d9b1aba0a940538277099205a445680ef023e3d047b882410572302a099d2952472000c0438077074e1edc0fb802306920cca059d23900b2008c7d582e1028501de94a92390006021c02c92830c06215c1ec8fab00ee0522043c12b26f600cc42b926c80b3000c02c808702661dec087923d09ee02ca099c059239e4ae4656800300b2021c0cc922b016502660fa82c8810f016426d8305010e3a04228854305e24a0a043c05902164a0c301855a80b301649198059010e4a5494186030c7239dc04c81331cf6057a099c08700b24a0c3018099252a18e473b8243026623940afc12b029302dc053413380060b6205bc02302be48e204cc4050e22113c38385431fe1021e02c92830946181c302926b0e21016602c8003010e02ca03bc61f096602da025c4590096026202cc4f70007067c03b84d70006006c740805880ef067c94a821d0966000c1d380a72472000c045811500464a541a481331cee01da099d239022a000c045833f094e0d240b38023252a04cc69181d10291059e91c808b022a008c94a875525c6007c0fa814282bf0d24119414984ba0ada0a1c133014d000e00d81430006029a0a1c19f24720d2494a92bb004632b4202871103ea028a001d239067e4a5410e92bb0c3e000c3428013016e050c21281488287008c91c802105c248f409940b783ee03640df4003833e48e41a49295043a4aec011800303661d5497180b70665000e3e28003019e4aec91982ac8007067c91c8349252a087495d8023016a1f14085800310b207cc0bb827310b604840f1820f026e4212001d2770242050c00181a3205611dc11c8acc82ab048421c8b60828717ec0e6885a816748e405380e708fa008c1a487270a55021e91c80a701ce11f4011929506920ee4919923d0e4e2ff4260407784b201dc29a4075a4d2021430b40399a461bcc12b4023814e008c23e80a1090210ac51c40238046029c94a8039279e063c1fa8a33047a480201cc0b3010e05ec1168167004648e4053832f00720484819833f069242c48518829105a28fc133817d1472022c7a0807502aa057c0a18feb258622cc2018759085905560909077231e061c0508155083505f6043817b0046090c2518385116613d20bdd29514664a540118167043a029c0908a1b02f602d47f5417b814a28ea0b3c0231349021e053802303aa045494a80871466048410e903281674a5410e4087814e11dc51e4023814e008c23e819f0141008e011808709b6090c1368730810f28ec51e84d1252a008c0cf80a102fa292a01cd2951465008e91c8305014e4a5430f832f067e0d2410e8199033e02cc01181210072033c0d9817508c2300201cc22d02ba187c919846102f6021c01c8f130262000c0b88c00810f48cc114904f231a0594986885121b644c40db808722bd00e601c826104ca099c743914680731ca401c8298804708b40ae8e072162428c1338167210a48cc7a0817b00463faa0bdc2530e91059e1338e0702ba029c39c8feb036605b40b3874904923d0483b81cb097502ce10e815d014e042c11090852162428c99c82670e723fac0d9817502da059c3ee80b31e82) (q (ReplayFast.packedGroup 6 0xc1c01c8a39171e0d9c5a28b8303c609544a98453044e2dfa058c3030006187c28b404d80ba003435b8e1f170e28e40268ac8810719846b8827d1bf21f940fd86fb0ac900b6339805d0cca19c4958808316d62b241b38a3901622e1c0e68b57005a2e3a058c6710ce6017433291d681070d9c04486710cca16d402e8b57001a093c5c383f7147214845c78ac9168a02c4318808305521c7438f86e70dd60a4c29d84af05810226700805d971a01745c380890995017600d8807171a02f430c8e1f00ba11c40b1405d971a000470f8b450c56017205ecb8d017a2e1c30c8e1f0232058c3e082fd0bf902f65c684cb02c61f0429886191c3e17bc40385fc80df0dfc0358d34806f076c151400d803613dc0378037090a035c07d80ef00de00dc00680d7000602f46e38199110903be21380d78b8601bc06b80371c021bd400d80ef12a616aa077c0ab279205e206bc06f01ee000a037c06f006e00342e180d704f21dbc23c881519e60e1c0eb40d780de18ec00685c3037200dc1c880d711ca04a466782e481af01bc31d9283006e00342c0801b017a10b2037c5c300de00dc006858100360ba407f9238817b170c1e8854c806f00dc040c00325fd00de00685c30bce00dc1e88e2d0a9a15140dd89330c0a035c47281290c22371c31092ad0c16166400d87d901f214d439380a704223dcc0988fc0806f02040068479006d020608380378b86179c20b801b0265003605e860b025a0d742e1800d060e00dc2f1825b01021f5a01bc0bd0a4a181494185c7025a03f4305808709e60ba4183801b23f200dc0a184a107963004595846f09b224cc30980ef02020494172830b0e4e380c34d8b76828702f430586052506021c3d6819482671edc2ee40bd810e006c0d385c7010e006c05e8c6f0f5a0fd46298012817b006c043914f017a0ba491c83d124bd02f600d914f0c7641441e89282806f149c26c85c7050a00dc05e854c825b006c04381a68233021c175801901fa006c19287a3043646a207ec01b09ed03ee00d824309b903e600d814b01cd021e07d83031b66171c31084d91c86105c0f08597010e03e207dc1e11b66171c2cb84d90246390c20b80fb22fa14943f584ef05dd03ee20b83030b8e188407cc12d091103de00d84a081e3097450d40e38a4a038c7fc80f701c6011431e8009003638b402f91ef05aa03c490f84f7056a47f48e582c7071903de00d85c3265611e2071c01b1656058c9de861901c616d470f85cc81c700240b1801b1656071c07387c10ec2038c7168525008615e41b389010b92357c72e83530f220f1c115841481c71c845d6889d06da205206ac1630f82002430c85fd081a35ca062c10b04d502c65c7831516ad024604880b0815f024436f409f81224c2a04cc0912585025e6888b17042e31a2044c07501122e3c312817304d603a4019408980120c343df9211171e0d9c5c4909d09da2e0a03ac1c902be1f040b14071917a05d405587491802026201cce77007100ce0e9827e80571264001400d89b2170c10f92990542179a005c01b1761001e00380890bc6025c2058403080e00ac344803300160b4c08c812a8017102c203802b0d1208b40198071001a027c00580af059e218403a40af8016102c203802b0d1200cc1168071001a027c057857d00ea06c406b8128815f102c20388610055027e6de8e7304623a2a038c283044a00d407e4033845a46140198969001a1a0c8874033a30a08b48b28323045e4c8c887402b80e200ac8da9205079622dc8d7883302924702015c00b0066464c9fe802b003a038c07c80fb01ee439404f82d30439027e76d800b045a185c2ab91710462405c3ee80af052a47540ae91d10f62479c36c86a5104500ce1e5813300664cf42b74097880e08b404b919b018a407405d9179045e027a062c22d047208c488f896922f102ee0c4823a8113103c205800709be101c005808901760d8445d40bb800e02ec11684df081e102c203800b0112003480d9177046208d48cc840f081644742f288bb1e02076a05dc4df081e102c203800b0112100c11692f3006a00cc06a822481131e6c8e180891dde0f2c0a84007880e102c20780072192433c34490c0800f101c00390c3045a137c3a384070bc64284863820d028d001e20580070176178c84f40bb845a050a003c68501760314116854f0ae6059c01e8689219a42340b4800700fe1a8496e8e3702e20a0c84d41719c6e079c966909a82d3081410685e32111059e116868920664af47f585e3214608c411c909b12d242120a8d2890add051e0a38fe90fba42d41e590c702930ef451c4147845a08e4118908312d242620a1c143212e25a4006908104723f9a0a1c22d046208bc7f39323210104ce1e591b8813f4c8c88f40978816101c04b822d23c6465404f9019047208c488d896922e5027e116800c812f0d8407e40958b7a051a049cb9d13a6029456c409186ce024c048800102662442049c091013e0cbc00c8095012624640a887c10ee2240c04b801b11f212f447440958122000404a81338f4a4ef497240958122027c1978019026622040498097012a050c48388d102a216e43e085b10ee217dc25f88e28287024404f832f0032149467985790122000404b8095259e357c8bd4133812e025429185b3028616c204fc1330122219c0b380c3113e) (ReplayFast.packedGroup 6 0x341c54007800e2612057c0070385028600383948137001c0724091800e3072044c00711e101fe003889480ef001c0e04071800e055a030c0070f75017e003835e80bb001c33b4053800e185a026c61b12b500f639b8129086e115a01bd2f10ede348c0ee81d68053006401b803d0052013201ec037007a006c0268cf31c5a371c47281df036a36a4289404d806e00f431f922d004e006c0168e1f21d60dbc2488046807b00dc31f8118806f132c5a78037005a030c521859501862f2c6eb93bd0077002c30c8b9704d21e82005c03d16e20134053803b00162ee45a580a108622d72005c19f0015013601e8b711c0200ea01ec03d00e200ea01ec007007a00ec5dc800b169628fc02992c1014e00b42c9807916ba0134567839501160ad2026c04d0d32309a029cb5d007a2d2c0658bb90caa2e4c14587e3056500f651f8bb900a600f41b34053976600ec3bb8816807b161c04d403b977200ec5db801906ce2edc029805d00c22d7c6ad803c80bb2edc004803b16162dc2029c367176e058c3e0878d0076029c5ae8b9316e24b6c20c802d0856017a01dc03b00a6147c5db80c300122ee431280c703d644d2029cbb70076030c004800b176603a45d08053098a2e4a01dcbb1176e2ee40008dd70f82021c32a8619003600ec5918d2f104e33da01dc087176e006c5dc8acf18ee00ea020c373085600b2005c0a70082002c0444041808201dc0c9404180ba00b40448bb70082043202ec05d176e12540488bb100fe002413581e5172607240d784628123006c044405d8112272405784991742206c3b486c700ba0242057c8c7090227240448b4b024202bc24c81a9003612cc5d88bb30b0a4332057cba1030604e440d40919742060c246813e811301040d3407f808200dc0c98c2280c3006c638404180fe01040308bb702c62ee432a93bd0b46272456780f5172501fe0438bb100c22edc020807783ca05645c940619c0201060208bb703262ec42d18b4b0036039c0438acf177219544e48b9301ea4ef46e84041800611bc020802d00c212644e48b4b014e2e840c1881b02421da451f86c7027501860308bb880e300345d84061808200b4001846f014227245a580a70d4e04843c186d1027a017603c8a3e80832ee402089c8809b073410940418006126c24e80a7174200e4073403d800210342dc8c5e806f0ac400c40299c5a33cc043924a800f001c919803d000e0f5c0148041006e03e430f86230d92053430f8e4c808300dc003805d0c4219bc30f866b1c7a0a040d9825e8053001c656866b00ba19bc014825f006e188430f804c807b022c003403781f2001c02e86210cde187c335828f052e0bca014c1b3000f00a421584f7000d00a606e80291b26001c28887328053001c014851109ed001e07b800701de00a63108623071600b403b8070800f187c3118355000e10ac42140078052001c1d580f901de018402e86210c463bcc7488ebf1dbe03841338185081602bc35083d91dee02e410681ef00fe396401e8467022e049c6e740298c4610ac30f8029029a3bda003c007006e00a477b80411df900a602e866b0bce109c0088028806f10ac077805d0c3e188c01b8e851d7e0224763403780ba0f1421580ef0c3e188c01b93311d120224768403781de001c05d80371dee010622e8e0a806f03bc00380bb00ba00dc6fb845d1d2100de07780410176061421583ab0c42188c070820d04ce208c39580910d5208b4203867b0a7a00dc3428e390a6e03aa05dc6230856017430f8e931de63bf4044c20d04a1001e02e866b0bce0f1421580f901de02240038e931da63bf476180e1041a099c41186a926120a7419788ee81130b346e08294800f03bc215805d078a109c0038eb71d0a3b1c070820d1046062400886a9034a036c984832f04c20a72003c0ef0856017433585e7023a0eac0c280fb008202247488ef701c2083413390ab000e0242044c05d0cd6179c21580ef0cda19bc30f862301123a5c0c4923f0176098c0d288db1cfa07b419783b3057e397a044c0ef0082017433585e708560eac30f8623002203f405d83b304c602247338e4503da0b8c05e80d70ef103f6020818501c20834133882301221aa433d853d0c42187c3118263055613a431a859c81f70f1402e861f0c464cc47448ed10022062405d83b3034a098c7378e4f065e07b415f40f981ba187c31183551d5103de30f862306a903be30f862301ba0d546c940dd8c3e188c0a6842b0655035e02e80e101ba36c205ec05d040a080c6be408980ba377409b80a680ef0efc1dd8ed680e33b441de8ef680bb187c9f8805d00023ac202ec61f0c420174126828080bb0934310810b00ba0d2443c405d8c42187c0858190809b0a046ea4039820a0fba016c02d170201740538e1f085e11dc0068b8705222dfa016c02d17120174741804d00722dac5c7839b16ad00e60448038809b028402e4039814e2e3c0738b4508622d5a016c05d001a0d9c01c8b8f0b96013401686b7170e07a410a807680732e3c31686b700ba00345c3831300720d9c2db80bc80730f245c7402d971e0f240268039171e18b435b805d001a0c4c5c3802d060e0d9c2db80d7017a0a940cf8071092d035e02e800d06260b9c05ec2dd12d900e65a2836700722e3c51c805d16d6026c0068587170d00e6016854f009a)))) (q (q (ReplayFast.packedGroup 6 0x13c200fc015003a036c31c801f1c020e3c0b0805e8053005400e80db0c720044069801f00063804222816122b601fa00fc01501b618e48a981a6803b005406d863922a60e1400e8e0112c9007600a80db0c72454c1c2926d003a4a0c0949205102e1edc02a804f00b6008400f81f105d215ec8df80cf0bc6155c40c80be802b0db404c80290856000400a88b3006201a406e810b007619546d3807500a2029403d403b81ee186c2fc8693018a01140c0803a80d3021c0d3403181fa039200ac0db013200a41e88385078a10ac9548011059600c40e2806905d6029c09581a50316035400a406987a24aa402e810b01ca48c403480a705de4444035800a80530264000811300510266014801b01b636843db926d19e64aa404c80f3013e15ec2f180f081e7036c00881b51d0e03cc0a7832906b503c62928b390d69026606d8da1004e22cc00d926d0b8633cc1c492a900ba075c47281b5013248c41018205054e068404f8513245604bc2f18f8d1ee5036e07880e9023203c4074838301b6000208cc117005103c608c80df81be03c400c8a4481bf045c06f411987a24a7c00188fc81bf044c0068bc480d705949fd922f00d6100409a91c5096a4372035d073096a42b2025c4ed09c201aa020c0c500360104000403d81f602dc08c80a701fa02d404980c500ae387c022803b0a3a06741bd84d7009600f400584ed01be408208cc0ad1c3e00ec07c8197014d0426276800a81f703f406280fb008a03dc01d801b00ae000432a81090d9608fc01440fb81a203f4022803b01ce03e49a2872f01f500b61d8802c80f301e401641178b1a00b2089c593005904361d7802c820f12340164105890200b2080c399005902c6058805c80c7003403140fd80ba02dc02b80b301fa3fbc32a80f9023e002c07fc4c7018903f600d805d01ce02cc02b839b016d03ee976802881f30d9c2dc80c481ef031426a803a81eb000428f80e50c12133407340f1801a290a077c373005903b65b78acd009a28f206dc58700510326157852f00a502fe08580a70fba0c5c078409587c6002a02ec5c5060601740cf8db3054a390c82f842905060b0a043c06f0016021c04a800080bb0b6402e8366812b186c02b80c500760254059405d9c86032418182a50b8a109c02e80bf20bd0176181806500ba06640ba823b260903266d98e43084e176c06d81990b8a390c2e482a50856021c00085210b6e0c0c82f82150b5e1ea435d80e1019100060008bc8812f000404b40938002024a064c001019103ae00081fe81d300045e740e580020a02071c00108650386000821a81bb000438540d780021b2206ac0010f4503460009248819700048ee40c780022232062c001173902de0008b7a816700045b340ad80022eaa054c001155902860008ac080f700045a0407580023452035c0011a91015e0008bd680a3000450c404780022a42022c00115b100ee00089d28053000452440198b0a00b2004ce3f0003002401480e30052002400080450076032c21d80190c7e002c261808700d60352022c0190012021c08940298032002404380090002011431f80291b8e018a014c009000200a402280470706006401d8237001643ac706807500a20274068820109c601b2028c3831c1a015c24f4047801200046d080288003002400c808706ce195c023803b165600040288dd7081a1f046e9821905da13fa028c03b167e2cac02840759c3e48b45888246808f0064004808702c61f0401d8b2b0c32387c1fc401980120064023812d1661011e004863f003200ec023807511e901ae6cc80631619011e01d843b0c7e00041384019803218fc01d8009008e01ac06a4075a3f2018a035cb2b0ea6018a023c275003100ee00d8009807600245e5403b8002375c9de803b0013132c0b193bd01ae002201fc50d00a5002601f8047001201ac5b6806f80ca156a035cb590016064c0b187c10ee22e7c4e281e5067100fe5cf80011bae1efc90887c10f1a011c100806b00de38940e4826b007e0b44643890116bd01be68082b318cd01ae1b380011bae1f043c680470b6e38940e4826b085600fc005802d09562e62023c4cb00ea002413580470c7e01ac05082f301560126024923c80d7058c9de8619001620bc5cf861902c64ef44178b59008e2e440658b6d090e1ac2023c075018d002614d80ad1c3e132c0b187bf242202a4004807b008e14c4035806f16be0a2c573404780d6186456d8709008e02dc2fe40a98f82058c265407b899601ac57c816306fe02a457a40098e12186400480e9018a01ec5b680b316ed031630c8b9f17a202ce44b93bd018901ee03d842b0c4a00b41b9817280f72d645cc858316150026384807b16da2d645cf8b91061e029c372848f00123b3c5a3407b8166189406e807b16dd02ce0598bac81bb132c004840d09a22c2c5ad40d78b7a1864062c7a1001502b629880c481330f8400b802d0b2a16345e783890b860264177409f8702154204cc52503421e4459c406786e200b2032c0670cca0c14152825f0366019c3328305054a095c9f6825f015a08b41f380ab07c20194132937f065e0cfc287801306624da41f9936d07d6100c04c4067a46602ac197833f0636004c1a483db096e019c11683e704ce4db49b483f3080603b404f40c3893a000a05ec473005902ee01889608173) (ReplayFast.packedGroup 6 0xc4b24055800609ba029c0030d3d000692f8000804b000c0124051a2a60002025cbd9000101260018812808f4aec0004045893a0002021d2830001010631d8000807f126c000403d80062dba01dc00316d900e60018324806f000c0d3403580062dda018c003146d00be0018b74805b000c5a1402b80062d52006d2c10001001e000800d000e3062014c0030281008e1488a3a803f046c000401da472000200cc00316f9005600081110002126c91c800f80060ba2003c5bd1819000e000800f000e030c07380a700062e445cf8039138a0c1400c8817002a2e6431d8b47049628ea00cc0010006001c05380c301ce003c5c88b9f09ce10bc59582e704122d1a00ac4f30001000e0008007014e030c0738003001a38045e58155169d000e00083670b72001c06180e7001e2cac001846f0c36005419e8bac802b0d9c000800308de001c0618377085e16e432b800f16562fc2009c01905ed001e000800f0172000401182e7001e000c250801f014e001c51e8a4b146600f400540078002000c007801d022a128400f80a700f2001c3ec8f22800f000405380790006008c00982e70c92003c00e81150942007c3ec8f2b021a3c944538007010a01f400a40238002003c00e81150006128400f80a70046415401480790fb23c7a014c00f14bd008e000800f003a045400184a1003e029c0468f1f102e01e452292af0202415a00ec001001e000c0cf84a0802b003c0898079172e2e945a780670415004e00080130c0613cc0018015093a157c92b871a802701240008e01002a180c279815307520004001849d09ee12b419f801307b6119c25b40158016022c15a801d002a0fc408683ed2462076200ec001001e0454006800f006a0e8200ac0010c161994700860309e600542a28397005e0194045810b096e104c1ed932927920f7200ac397011a12dc1ed833f0025003e000800f0006126c01585aa801f0664000801d1c020cfc40880030936192400a800f004605840148179007d00a60008611115e3baa011c00108d2000a007c0010006126c1d380010056002c27b800f0002136c00a84570006126c0458e0102a600c40668ae900522124011802d014e04c485f400f800200ac00584f7003a0d24001849b011619247008015021e111c0b68165001a01bc1628031056a003c04480a28063037c000400f8002003415a80af0f6e003c45f8a29144603bc424401d8002136c18284f305e200747008003093600ac03087b724da0cb200ec0010006126c04580aa802b000426d8305003a1e1c001849b0116005415a401d8002000c226844509b60c1424d86651c0200c432480370076171c29282d5003a345c029807701360aba01dc0010cca136c1828003089a126c9588d1722b60664953403780020034000800309361e3c8ad80310c923804332844501220322018c0010006126c26d83051c021994226802b0246018468b87b7274e05aa010c8170001006e7c8910d040e460a008c081000100262598000800b0034000c0fd000a02dc00580cb000200c4004801100c603ec000801b009613dc0628057012600846e187ed1c590086000801b009603a48698366801300c402b84ed018e000400d806309ee3bec07d4001801603fc02b800b00120084000861b0a1602ca013c5bd0075008605b800580160174002801b0002067c07b83670a420394020809307fe0312002c031010e0014072810b06ce03840628d5f09ee11040054005800a170c018808719e6368423c81fd004e38b43f68525008600dc28985d91152002c02584f7004100ee0778644800b0174002402181260d9c802803b203d001600280210b860da4294877d008900160108031000a011c1c493f5008b008400280310b8631bc00d80450015011e01885c318de006c58e800b03fa01161b383f5009613dc8fd803b2301001600d80e9006200140238b1d1c1a002c308809d08aa01b40658044808f00c41c18118800b00c40088063080a1c1c0028118804300c404380dd06ce042c07280e90c66000405380510042011c03992371ec601e405080eb0b9617ca023c03101a2021c06e836701d200047f7842b008e03d4062404781d2161c07180470152172c0cd40518062021c1b3810b01ca03a4000851f00a2161c07180470b9606b40054051818a0d9c00583f507c6448a01ec47708d6175a018c03d16563b2c07c8030807b02b401e80c4809f468401691a2808b0d9c06280e7012a437a01ec0fd008a006c00083670be2002a01dc3e3012d00c602b80e7029a0cf2011d06920da12d481a401f833e007c01880228067019c5f840238076008c2e280b08047067c00f81450036216c08980230216216c1c58033223100ee0cf801f0062006c0cf801f011600d60a2885b02260ad2018c0c301ad00a67e085df1ea1007e053819f08560414015836700363fbc02e80c5012602d401e815b07e6025480e401d8c72365c778852502c213ac33291cf00a5005600a800d002a036c31c9153003a380494f8964803b005401480db0c72481400e80d9082e3bac2bd860b00e1007600f801d0052136c06d8011006223142ba80c1017500c600a802901b618e495485770afa0a1c0f8803500ee06f40da92f30bc6193a014d1cf0029007e00a80db0c724a7c00a80db0c72454c27b9205255200a4005801f2462)) (q (ReplayFast.packedGroup 4 0x5400b804308de003c5d68bd10a3e161c4238b9e8033001400a802f06ce00c400f8113007a2c4c42987930d7200640148009006a01240104029802a00f42378025875a002a010c015005e00c4089803d1626214c3c5868b0a4218b40808562803f00bc00c8011002a00f423780451656039c8318761057600ea00ec4d1085e02f4019401b81163eca00ac01500360004020805101cd006e2818056802f0104000400f801214740028057007e11bc0738e1f07462cac02c87f48003003c00040078096000600f821d004201540738001005a029c00c84310055000602a8001004a039c00e803f1656001c519801d08de14243bf92111c26292a003c05500020094073801d007e2cac0148007002e2e9a003c01d007e11bc0bf8c1f0caa001c39f401780ba005c00d402980aa0174000802501ce007401f8b2b014e108c3c087611bca040c01488a0804b015407384e71496006e00c805d16a6006c20e8b68803726740b7856d0de639dc012801a802f078c188805b002d000602e8001006e00e402983a7009d00de002801d07161134053803900a6023a000c055006e017400280ab00be042c2ad800080bf015402e858b107501763ec801c80b715b43798e77003500de02a8036809f013c7c840558a3a0072025c0550095000e00180ec80af) (q (ReplayFast.packedGroup 3 0x1c0028bc5008e039c5e5839b16c1001e00a8001000a2e945e58655172e09a400e40038a9e000c0738011008a045c053807902020e9c00d4003802a00040028ba500162f2a000c015001e00040018bad17a22c4c053810700261d943478006802700540128bac800f004c5cf4003802a0004089800f000606ac00a80a7174e2c4c083865506fa0f02001c015000219540898003004e2e44589870106cd000e1e4862d003200040898afb061e020a000c001002a007c32a8007001e00640068b2b01ce000c0268ad500170f2422f4007800e005c021801f0c5e11bc00a801901ce2cac2e2800b09c2088c1468336803f) (ReplayFast.packedGroup 2 0xa80050006000451e8a431496195405e842f0045000e00280150746000400c8a431496000c52283c9000e003451981090971001e00a8001149628f422f80e6800700540008a4b0caa011c0048b2b01ce0d9c23784e712b1000600c80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h93 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u76 76),Z6976,(R u1 Z3 1)⟩,⟨Z976,(R (R Z5008 u102 102) u117 117),(R Z7852 u116 116),Z976⟩,⟨(R Z1950 u40 40),(R Z5442 u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2953 121),Z6204,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z165,(R (R Z4295 u26 26) u90 90),Z7208,Z165⟩,⟨(R u71 Z1169 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2251 43),(R (R Z5577 u93 93) u117 117),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3232 u64 64),Z6492,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R Z4672 u127 127),(R Z7512 u28 28),Z436⟩,⟨(R Z1472 u30 30),Z5248,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5734 u102 102) u117 117),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3524,Z6708,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4848 u76 76) u127 127),(R Z7685 u116 116),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5353 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2665,(R Z5990 u28 28),Z2665,Z2665⟩,⟨Z3759,Z6825,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4121 u84 84),Z7031,(R u65 Z23 65)⟩,⟨Z1047,(R Z5061 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2022 71),(R Z5481 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6272,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,Z4350,Z7242,Z247⟩,⟨(R u120 Z1212 120),(R (R Z5156 u84 84) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5610,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3351,(R Z6538 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4747 u76 76) u117 117),Z7554,(R u43 Z503 43)⟩,⟨Z1585,(R Z5287 u109 109),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z5773 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z6739,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z7733 u28 28),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R Z1813 u107 107),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2723,Z6036,Z2723,Z2723⟩,⟨Z3801,Z6853,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u84 84),Z7096,(R u1 Z39 1)⟩,⟨Z1103,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2159,(R Z5511 u93 93),Z2159,Z2159⟩,⟨(R Z3092 u64 64),Z6400,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4420 u93 93) u127 127),Z7277,(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),(R (R Z5192 u84 84) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z5665,Z2348,Z2348⟩,⟨Z3390,Z6588,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93),(R Z7594 u28 28),Z599⟩,⟨(R u80 Z1640 80),(R Z5312 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2596,Z5838,Z2596,Z2596⟩,⟨Z3647,Z6760,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4939 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),(R u65 Z853 65)⟩,⟨Z1842,(R (R Z5401 u26 26) u90 90),Z1842,Z1842⟩,⟨(R u62 Z2792 62),Z6080,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R Z6881 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4256 u26 26) u90 90),Z7148,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R (R Z5110 u84 84) u93 93),Z1129,Z1129⟩,⟨(R u43 Z2200 43),(R (R Z5535 u93 93) u102 102),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u62 Z3191 62),(R Z6444 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4624 u109 109),Z7367,(R u7 Z340 7)⟩,⟨Z1391,(R Z5214 u109 109),Z1391,Z1391⟩,⟨(R u43 Z2402 43),Z5700,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3454,Z6644,Z3454,Z3454⟩⟩,⟨⟨Z661,(R (R Z4812 u76 76) u127 127),(R Z7641 u116 116),Z661⟩,⟨(R u65 Z1698 65),(R (R (R Z5334 u26 26) u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5890,Z2632,Z2632⟩,⟨Z3708,Z6803,Z3708,Z3708⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4967 u93 93),(R Z7815 u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5423 u93 93) u109 109),Z1876,Z1876⟩,⟨(R u120 Z2908 120),(R Z6130 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3881,Z6903,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4048 u76 76) u127 127),Z6988,(R u1 Z7 1)⟩,⟨Z983,Z5014,Z983,Z983⟩,⟨(R u7 Z1993 7),Z5452,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z6224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4306 u26 26) u90 90),Z7216,(R (R Z190 u72 72) u84 84)⟩,⟨(R u71 Z1175 71),(R (R Z5141 u84 84) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2255,Z2255⟩,⟨Z3317,Z6502,Z3317,Z3317⟩⟩,⟨⟨Z462,(R Z4692 u127 127),Z7518,Z462⟩,⟨(R (R Z1547 u90 90) u93 93),Z5256,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5739 u102 102) u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3534,Z6717,Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4866 u76 76),(R (R Z7695 u28 28) u116 116),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1758,(R (R Z5358 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2674,Z5998,Z2674,Z2674⟩,⟨Z3764,Z6832,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4125 u26 26) u84 84) u90 90),Z7040,(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5067 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5487 u109 109) u127 127),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6292,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z269,(R (R Z4380 u93 93) u102 102),(R Z7251 u28 28),Z269⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u76 76),(R Z5642 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3357,(R Z6554 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4753 u76 76) u84 84),(R Z7568 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5292,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z5788 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z6745,Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R Z4910 u84 84) u102 102),(R Z7738 u28 28),Z811⟩,⟨(R Z1817 u107 107),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6048,Z2735,Z2735⟩,⟨Z3808,Z6860,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R Z7105 u116 116),(R u65 Z62 65)⟩,⟨Z1112,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1112,Z1112⟩,⟨Z2171,(R Z5516 u93 93),Z2171,Z2171⟩,⟨Z3107,(R Z6410 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z324 71),Z4508,Z7282,(R u71 Z324 71)⟩,⟨Z1370,(R (R Z5196 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u62 Z2358 62),Z5670,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,(R Z6596 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z615,(R (R (R Z4789 u26 26) u76 76) u90 90),Z7608,Z615⟩,⟨(R u80 Z1649 80),(R (R Z5317 u26 26) u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2610 u116 116),(R Z5852 u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3658,(R Z6769 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z864,(R (R (R Z4944 u26 26) u90 90) u109 109),(R Z7765 u28 28),Z864⟩,⟨Z1848,(R (R Z5406 u26 26) u90 90),Z1848,Z1848⟩,⟨Z2825,(R Z6094 u116 116),Z2825,Z2825⟩,⟨Z3863,Z6888,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4264 u26 26) u90 90),(R Z7161 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5116 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2208 43),(R (R Z5540 u93 93) u102 102),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3199 126),Z6452,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4635 u109 109) u117 117),(R Z7393 u116 116),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5227 u93 93) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2409,(R (R Z5709 u102 102) u109 109),Z2409,Z2409⟩,⟨Z3500,Z6660,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7648 u28 28),(R u80 Z682 80)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z5930,Z2651,Z2651⟩,⟨Z3715,(R Z6808 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z942,(R Z4990 u127 127),Z7822,Z942⟩,⟨Z1893,(R (R Z5427 u93 93) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2933 57),Z6148,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3885,Z6911,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4060 u26 26) u90 90),(R Z6997 u28 28),(R u1 Z15 1)⟩,⟨(R Z995 u28 28),(R Z5041 u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5458 u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2961 121),Z6240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4311 u26 26) u90 90) u127 127),(R Z7225 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,(R (R Z5146 u84 84) u102 102),Z1194,Z1194⟩,⟨Z2259,Z5592,Z2259,Z2259⟩,⟨Z3322,Z6518,Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4706 u127 127),(R Z7525 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,(R Z5261 u102 102),Z1560,Z1560⟩,⟨(R u104 Z2485 104),(R (R Z5748 u102 102) u117 117),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3550,Z6724,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4882 u76 76) u109 109) u127 127),Z7708,(R u71 Z745 71)⟩,⟨Z1762,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1762,Z1762⟩,⟨Z2681,Z6008,Z2681,Z2681⟩,⟨Z3780,(R Z6839 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4130 u84 84),Z7047,(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5072 u84 84) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5493 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6362 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4396 u93 93),Z7261,(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,(R Z5178 u84 84),Z1341,Z1341⟩,⟨Z2306,(R Z5653 u102 102),Z2306,Z2306⟩,⟨Z3375,(R (R Z6562 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z548,(R (R (R Z4760 u76 76) u84 84) u109 109),Z7584,Z548⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5299 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2560,(R Z5821 u109 109),Z2560,Z2560⟩,⟨Z3616,Z6751,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4920 u84 84) u127 127),(R Z7744 u28 28),(R u1 Z828 1)⟩,⟨Z1822,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1822,Z1822⟩,⟨Z2744,Z6058,Z2744,Z2744⟩,⟨Z3824,Z6866,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4197 u93 93),(R Z7126 u116 116),(R u65 Z66 65)⟩,⟨Z1119,(R (R Z5091 u84 84) u102 102),Z1119,Z1119⟩,⟨Z2183,(R (R Z5521 u93 93) u102 102),Z2183,Z2183⟩,⟨(R (R Z3123 u116 116) u128 128),Z6420,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4531 u102 102),(R Z7290 u116 116),(R u71 Z328 71)⟩,⟨Z1376,(R (R Z5201 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u62 Z2365 62),(R (R Z5686 u109 109) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,Z6614,Z3434,Z3434⟩⟩,⟨⟨Z625,(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7616 u116 116),Z625⟩,⟨(R u1 Z1666 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2617,(R Z5858 u117 117),Z2617,Z2617⟩,⟨Z3666,(R Z6777 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4948 u26 26) u90 90) u117 117),Z7776,(R Z889 u26 26)⟩,⟨(R u104 Z1855 104),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2848 u56 56),Z6104,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3873,Z6892,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4275 u26 26) u90 90),Z7176,Z141⟩,⟨(R u7 Z1146 7),(R Z5122 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2243 43),(R (R Z5560 u93 93) u109 109),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3207 126),Z6464,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4646 u109 109) u127 127),Z7492,(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5234 u93 93) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2417,(R (R Z5716 u102 102) u127 127),Z2417,Z2417⟩,⟨Z3506,Z6672,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4827 u76 76) u102 102),Z7667,(R u80 Z691 80)⟩,⟨Z1723,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1723,Z1723⟩,⟨Z2657,Z5960,Z2657,Z2657⟩,⟨Z3735,Z6814,Z3735,Z3735⟩⟩,⟨⟨(R Z964 u84 84),Z4995,Z7831,(R Z964 u84 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5432 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2941 57),Z6180,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3980 u76 76) u84 84),Z6920,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,Z7018,(R u65 Z19 65)⟩,⟨Z1038,(R Z5056 u127 127),Z1038,Z1038⟩,⟨(R u71 Z2016 71),Z5467,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6256 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4332,Z7232,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R Z5151 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2280,(R Z5601 u102 102),Z2280,Z2280⟩,⟨Z3333,(R Z6528 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4719 u117 117) u127 127),(R Z7544 u116 116),(R Z491 u90 90)⟩,⟨Z1577,(R (R Z5267 u102 102) u127 127),Z1577,Z1577⟩,⟨(R u80 Z2493 80),(R Z5762 u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3589,Z6734,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z787 80),(R Z4889 u76 76),Z7717,(R u80 Z787 80)⟩,⟨(R u43 Z1773 43),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2690,(R Z6024 u116 116),Z2690,Z2690⟩,⟨Z3787,(R Z6847 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4136 u84 84) u93 93),Z7083,Z35⟩,⟨Z1088,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5505 u117 117) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u121 Z3046 121),Z6378,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4406 u93 93) u117 117),Z7272,(R u7 Z305 7)⟩,⟨Z1358,(R Z5185 u84 84),Z1358,Z1358⟩,⟨Z2316,(R Z5658 u102 102),Z2316,Z2316⟩,⟨Z3384,Z6572,Z3384,Z3384⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z7589 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1634,Z5305,Z1634,Z1634⟩,⟨Z2581,(R (R Z5828 u109 109) u117 117),Z2581,Z2581⟩,⟨Z3633,Z6755,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R Z4929 u109 109),(R Z7751 u28 28),(R u65 Z845 65)⟩,⟨Z1832,(R (R (R (R Z5396 u26 26) u90 90) u109 109) u127 127),Z1832,Z1832⟩,⟨(R u62 Z2780 62),Z6066,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,(R Z6872 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R Z7133 u28 28),(R u65 Z70 65)⟩,⟨Z1125,(R (R Z5102 u84 84) u93 93),Z1125,Z1125⟩,⟨Z2188,(R (R Z5528 u93 93) u117 117),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6434,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4552 u102 102) u127 127),(R Z7333 u28 28),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5206 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u126 Z2390 126),Z5693,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6628,Z3445,Z3445⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4799 u76 76) u93 93),(R Z7630 u116 116),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5329 u26 26) u90 90) u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z5868 u127 127),Z2623,Z2623⟩,⟨Z3674,(R Z6796 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4954,(R Z7801 u116 116),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u116 116),(R Z5418 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2857 120),Z6120,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3877,Z6897,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4284 u26 26) u90 90) u109 109),Z7185,Z161⟩,⟨(R u71 Z1161 71),(R (R Z5130 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2247 43),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3228,Z6480,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z427 65),(R Z4659 u117 117),Z7501,(R u65 Z427 65)⟩,⟨Z1464,Z5240,Z1464,Z1464⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5730 u102 102) u109 109),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3517,Z6700,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4839 u76 76),Z7674,Z705⟩,⟨Z1734,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1734,Z1734⟩,⟨(R Z2661 u116 116),Z5980,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,Z6818,Z3754,Z3754⟩⟩,⟨⟨Z969,(R (R Z5004 u102 102) u109 109),Z7839,Z969⟩,⟨Z1930,Z5437,Z1930,Z1930⟩,⟨(R u57 Z2948 57),Z6192,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3990 u76 76),Z6955,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4022 u76 76),Z6978,(R u1 Z4 1)⟩,⟨Z977,(R Z5010 u102 102),Z977,Z977⟩,⟨Z1977,(R Z5443 u102 102),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6208,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z166,(R (R Z4296 u26 26) u90 90),Z7209,Z166⟩,⟨(R u71 Z1171 71),(R Z5136 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2252 43),(R Z5579 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3233 u64 64),(R Z6496 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R Z4679 u117 117),Z7513,Z440⟩,⟨(R u126 Z1541 126),(R Z5250 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z5736 u102 102),Z2454,Z2454⟩,⟨Z3525,(R Z6712 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4855 u76 76) u102 102) u117 117),(R Z7688 u28 28),(R u7 Z723 7)⟩,⟨Z1752,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1752,Z1752⟩,⟨Z2668,(R Z5992 u28 28),Z2668,Z2668⟩,⟨Z3760,Z6826,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4122 u84 84),(R Z7032 u116 116),(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5062 u84 84) u102 102),Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z5482 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6280,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z261,Z4352,Z7244,Z261⟩,⟨(R u120 Z1217 120),(R (R Z5167 u84 84) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5625 u109 109),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3352,(R Z6542 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R Z4750 u76 76) u127 127),(R Z7555 u116 116),Z514⟩,⟨(R Z1600 u93 93),(R (R Z5288 u109 109) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),Z5774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z6740,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z4903 u76 76) u127 127),(R Z7734 u28 28),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨Z1814,(R (R Z5375 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2729,Z6038,Z2729,Z2729⟩,⟨Z3803,Z6855,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u84 84),(R Z7097 u28 28),(R u1 Z40 1)⟩,⟨Z1105,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨Z2163,(R (R Z5513 u93 93) u109 109),Z2163,Z2163⟩,⟨(R (R Z3093 u28 28) u64 64),Z6404,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4448,Z7279,(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),(R (R Z5193 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z5666,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z6590,Z3413,Z3413⟩⟩,⟨⟨Z603,(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z7595 u28 28) u116 116),Z603⟩,⟨Z1643,(R (R Z5314 u26 26) u90 90),Z1643,Z1643⟩,⟨Z2605,(R Z5842 u127 127),Z2605,Z2605⟩,⟨Z3649,Z6761,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4940 u26 26) u90 90),(R Z7758 u28 28),(R u65 Z854 65)⟩,⟨(R Z1844 u40 40),(R (R (R Z5402 u26 26) u90 90) u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6089,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3860,Z6884,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4259 u26 26) u90 90) u93 93),Z7154,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2202 43),(R (R Z5536 u93 93) u102 102),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6446,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4627 u109 109),(R Z7375 u116 116),Z387⟩,⟨Z1392,(R Z5221 u127 127),Z1392,Z1392⟩,⟨Z2404,(R Z5701 u127 127),Z2404,Z2404⟩,⟨Z3489,(R Z6646 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4813 u76 76) u93 93),(R Z7643 u28 28),(R Z677 u30 30)⟩,⟨(R u65 Z1700 65),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z5906,Z2634,Z2634⟩,⟨Z3710,(R Z6804 u116 116),Z3710,Z3710⟩⟩,⟨⟨Z926,Z4979,Z7819,Z926⟩,⟨Z1879,(R Z5424 u93 93),Z1879,Z1879⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6132 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3882,Z6905,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4052 u84 84),(R Z6990 u116 116),(R u1 Z10 1)⟩,⟨Z986,(R Z5017 u117 117),Z986,Z986⟩,⟨(R u7 Z1995 7),(R Z5453 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),(R Z6226 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4307 u26 26) u90 90),(R Z7217 u28 28),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R (R Z5142 u84 84) u102 102),Z1177,Z1177⟩,⟨Z2256,(R (R Z5586 u93 93) u127 127),Z2256,Z2256⟩,⟨Z3318,Z6506,Z3318,Z3318⟩⟩,⟨⟨(R Z465 u26 26),(R Z4694 u117 117),(R Z7520 u116 116),(R Z465 u26 26)⟩,⟨Z1553,(R Z5257 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z5742 u102 102) u127 127),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3545,Z6719,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4867 u76 76) u127 127),(R Z7696 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1759 u102 102),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2675,Z6000,Z2675,Z2675⟩,⟨Z3775,Z6835,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4126 u26 26) u84 84) u90 90),Z7042,(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5068 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5488,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z3022 57),Z6352,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z270,(R Z4384 u93 93),(R Z7253 u28 28),Z270⟩,⟨(R u121 Z1276 121),(R Z5173 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2297,(R Z5646 u127 127),Z2297,Z2297⟩,⟨Z3359,(R Z6556 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4754 u76 76) u84 84) u93 93),Z7572,(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1604 u127 127),(R Z5294 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z5817 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z6746 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4914 u84 84),(R (R Z7739 u28 28) u116 116),(R u1 Z814 1)⟩,⟨Z1818,(R (R Z5380 u26 26) u90 90),Z1818,Z1818⟩,⟨Z2738,Z6052,Z2738,Z2738⟩,⟨Z3818,(R Z6861 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),Z7107,(R u65 Z63 65)⟩,⟨Z1113,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z1113,Z1113⟩,⟨Z2173,(R (R Z5517 u93 93) u117 117),Z2173,Z2173⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6412 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4516 u102 102),Z7287,(R u71 Z325 71)⟩,⟨Z1372,(R (R (R Z5197 u26 26) u90 90) u102 102),Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R Z5671 u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z6600,Z3425,Z3425⟩⟩,⟨⟨Z620,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z7612,Z620⟩,⟨(R Z1654 u128 128),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2611,(R Z5853 u117 117),Z2611,Z2611⟩,⟨Z3661,Z6770,Z3661,Z3661⟩⟩,⟨⟨Z868,(R (R Z4945 u26 26) u90 90),(R (R Z7766 u28 28) u116 116),Z868⟩,⟨(R u104 Z1849 104),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2836,Z6098,Z2836,Z2836⟩,⟨Z3864,Z6889,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4266 u26 26) u90 90),(R Z7168 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2210 43),(R Z5544 u93 93),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3204 126),(R Z6456 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4636 u109 109) u117 117),Z7489,(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5229 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u43 Z2412 43),(R Z5710 u102 102),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z4824 u76 76) u93 93),(R Z7649 u28 28),Z683⟩,⟨Z1706,(R (R Z5340 u26 26) u90 90),Z1706,Z1706⟩,⟨Z2652,Z5942,Z2652,Z2652⟩,⟨Z3716,Z6809,Z3716,Z3716⟩⟩,⟨⟨Z943,(R Z4991 u102 102),Z7827,Z943⟩,⟨Z1894,(R Z5429 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2938 57),Z6160,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3886,Z6913,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R (R Z6999 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R Z996 u28 28),(R Z5047 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5462 u102 102),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4312 u26 26) u90 90) u127 127),Z7227,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1196,(R (R (R Z5147 u84 84) u102 102) u127 127),Z1196,Z1196⟩,⟨Z2261,(R Z5597 u127 127),Z2261,Z2261⟩,⟨Z3325,Z6522,Z3325,Z3325⟩⟩,⟨⟨(R Z488 u76 76),(R Z4707 u127 127),(R Z7527 u28 28),(R Z488 u76 76)⟩,⟨Z1563,(R Z5262 u102 102),Z1563,Z1563⟩,⟨(R u80 Z2487 80),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3572,Z6727,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z4883 u76 76),Z7712,(R u71 Z748 71)⟩,⟨(R Z1763 u102 102),(R (R (R (R Z5365 u26 26) u90 90) u102 102) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,Z6014,Z2682,Z2682⟩,⟨Z3782,(R Z6844 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4132 u84 84),Z7049,(R u65 Z32 65)⟩,⟨Z1080,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1080,Z1080⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5498 u127 127),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6364 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4397 u93 93),Z7262,(R (R Z296 u72 72) u102 102)⟩,⟨Z1352,(R (R Z5179 u84 84) u117 117),Z1352,Z1352⟩,⟨Z2308,(R (R Z5655 u102 102) u109 109),Z2308,Z2308⟩,⟨Z3376,(R (R Z6564 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z550,(R (R Z4762 u76 76) u84 84),Z7585,Z550⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,(R (R Z5822 u109 109) u127 127),Z2572,Z2572⟩,⟨Z3618,Z6752,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4921 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),(R u1 Z830 1)⟩,⟨Z1826,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1826,Z1826⟩,⟨Z2745,Z6060,Z2745,Z2745⟩,⟨Z3825,(R Z6867 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4200 u93 93),(R Z7128 u28 28),(R u65 Z67 65)⟩,⟨Z1121,(R Z5092 u84 84),Z1121,Z1121⟩,⟨Z2185,(R Z5522 u93 93),Z2185,Z2185⟩,⟨Z3124,Z6422,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4540 u102 102) u117 117),Z7308,(R u71 Z329 71)⟩,⟨Z1377,(R (R Z5202 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u62 Z2367 62),Z5688,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,Z6618,Z3437,Z3437⟩⟩,⟨⟨Z626,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z7622,Z626⟩,⟨(R u1 Z1672 1),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R (R Z5859 u117 117) u127 127),Z2619,Z2619⟩,⟨Z3668,Z6793,Z3668,Z3668⟩⟩,⟨⟨Z897,(R (R Z4950 u26 26) u90 90),(R Z7792 u116 116),Z897⟩,⟨(R u104 Z1857 104),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2849 u56 56),Z6108,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3874,Z6893,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4276 u26 26) u90 90),(R Z7178 u28 28),Z158⟩,⟨(R u7 Z1148 7),(R (R Z5126 u84 84) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2244 43),(R (R Z5561 u93 93) u109 109),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3208 126),Z6466,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4647 u109 109) u127 127),Z7494,(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5235,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2418 43),(R (R Z5725 u102 102) u109 109),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3509,Z6690,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4834 u76 76) u117 117),Z7669,(R u80 Z692 80)⟩,⟨Z1724,(R (R Z5345 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2658,Z5964,Z2658,Z2658⟩,⟨Z3737,Z6815,Z3737,Z3737⟩⟩,⟨⟨(R Z966 u84 84),Z4997,(R Z7832 u116 116),(R Z966 u84 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5433,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2942 57),Z6184,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3984 u76 76),Z6921,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u109 109),Z7021,(R u65 Z20 65)⟩,⟨Z1041,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1041,Z1041⟩,⟨(R u71 Z2018 71),Z5468,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6260,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4340 u109 109),Z7234,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5152 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,(R Z5603 u102 102),Z2282,Z2282⟩,⟨Z3337,Z6532,Z3337,Z3337⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4720 u117 117) u127 127),Z7548,(R (R Z492 u76 76) u90 90)⟩,⟨Z1578,Z5270,Z1578,Z1578⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5768,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3591,Z6735,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4893 u76 76) u127 127),Z7719,(R u80 Z788 80)⟩,⟨Z1788,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1788,Z1788⟩,⟨(R Z2691 u56 56),Z6028,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,Z6849,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4140 u84 84),Z7084,(R u1 Z36 1)⟩,⟨Z1089,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1089,Z1089⟩,⟨Z2136,(R Z5508 u127 127),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6380,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4408 u93 93) u117 117),Z7274,(R u7 Z306 7)⟩,⟨Z1359,(R (R Z5186 u84 84) u127 127),Z1359,Z1359⟩,⟨Z2318,(R (R Z5659 u102 102) u117 117),Z2318,Z2318⟩,⟨Z3385,Z6576,Z3385,Z3385⟩⟩,⟨⟨(R Z570 u28 28),(R Z4772 u76 76),(R Z7590 u28 28),(R Z570 u28 28)⟩,⟨(R u80 Z1635 80),(R Z5306 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2582,(R (R Z5831 u109 109) u127 127),Z2582,Z2582⟩,⟨Z3642,Z6756,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z847 65),Z4932,(R Z7753 u28 28),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z5397 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u62 Z2781 62),Z6068,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,Z6878,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u117 117),(R Z7134 u28 28),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5103 u84 84) u93 93),Z1126,Z1126⟩,⟨(R u43 Z2194 43),(R Z5530 u93 93),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6436,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4560 u109 109),Z7349,(R (R u71 Z333 71) u72 72)⟩,⟨Z1388,(R (R (R Z5207 u26 26) u90 90) u127 127),Z1388,Z1388⟩,⟨(R u126 Z2393 126),(R Z5694 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6630,Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4800 u76 76),Z7631,(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,(R (R Z5871 u117 117) u127 127),Z2626,Z2626⟩,⟨Z3675,Z6797,Z3675,Z3675⟩⟩,⟨⟨(R Z913 u84 84),(R Z4955 u102 102),(R Z7806 u116 116),(R Z913 u84 84)⟩,⟨Z1871,(R Z5419 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2858 120),Z6124,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3878,Z6898,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4286 u26 26) u90 90),Z7202,Z162⟩,⟨(R u71 Z1163 71),(R Z5131 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2248 43),(R Z5566 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3229,Z6484,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z428 65),Z4667,Z7503,(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),Z5242,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3519,(R Z6701 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z4842 u76 76),(R Z7676 u116 116),(R u7 Z716 7)⟩,⟨Z1736,(R (R Z5350 u26 26) u90 90),Z1736,Z1736⟩,⟨(R Z2662 u116 116),Z5984,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,(R Z6819 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z971,(R Z5005 u102 102),(R Z7840 u116 116),Z971⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨(R u121 Z2949 121),(R Z6194 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z6957 u116 116),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u76 76),Z6979,(R u1 Z5 1)⟩,⟨Z980,(R (R Z5011 u102 102) u127 127),Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z5446 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6212,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7211,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5137 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R (R Z5580 u93 93) u127 127),Z2253,Z2253⟩,⟨(R Z3234 u64 64),Z6498,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z453,Z4688,Z7515,Z453⟩,⟨(R u126 Z1542 126),Z5253,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2455,(R (R Z5737 u102 102) u127 127),Z2455,Z2455⟩,⟨Z3528,Z6713,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R Z4861 u76 76),(R Z7690 u28 28),(R u7 Z725 7)⟩,⟨Z1753,(R (R Z5356 u26 26) u90 90),Z1753,Z1753⟩,⟨Z2669,Z5993,Z2669,Z2669⟩,⟨Z3762,(R Z6829 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4123 u84 84),Z7037,(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R (R Z5065 u84 84) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2061 104),(R Z5483 u109 109),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3019 57),Z6284,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z267,(R Z4356 u117 117),(R Z7248 u28 28),Z267⟩,⟨(R u120 Z1223 120),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5628 u109 109) u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3353,(R Z6546 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z531,(R (R Z4751 u76 76) u84 84),Z7561,Z531⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5290 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z5782 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z6741,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7735 u28 28),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨(R Z1815 u107 107),(R (R Z5376 u26 26) u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,Z6040,Z2731,Z2731⟩,⟨Z3805,Z6856,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),Z7103,(R u1 Z41 1)⟩,⟨Z1107,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1107,Z1107⟩,⟨Z2164,(R Z5514 u93 93),Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z6406,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4452,Z7280,(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5194 u26 26) u90 90) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z5667,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3415,Z6592,Z3415,Z3415⟩⟩,⟨⟨Z606,(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z7596 u28 28),Z606⟩,⟨(R u80 Z1644 80),(R (R Z5315 u26 26) u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2607 u116 116),(R Z5846 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3651,(R Z6762 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z7763 u28 28),(R u65 Z856 65)⟩,⟨(R u104 Z1845 104),(R (R Z5403 u26 26) u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6090,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3861,Z6885,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4260 u26 26) u90 90) u93 93),Z7155,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2206 43),(R (R Z5537 u93 93) u102 102),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u126 Z3197 126),Z6448,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u109 109),Z7377,(R u1 Z389 1)⟩,⟨Z1393,(R Z5223 u93 93),Z1393,Z1393⟩,⟨(R u43 Z2406 43),(R Z5703 u117 117),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3491,Z6650,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z7645 u28 28),(R u80 Z679 80)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z5910,Z2635,Z2635⟩,⟨Z3712,Z6806,Z3712,Z3712⟩⟩,⟨⟨Z938,Z4986,Z7820,Z938⟩,⟨Z1885,(R Z5425 u93 93),Z1885,Z1885⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6136,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3883,Z6906,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R Z6992 u28 28),(R u1 Z13 1)⟩,⟨Z989,(R (R Z5035 u109 109) u127 127),Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5454 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),(R Z6228 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4308 u26 26) u90 90),Z7223,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1182,(R (R Z5143 u84 84) u102 102),Z1182,Z1182⟩,⟨Z2257,(R Z5587 u102 102),Z2257,Z2257⟩,⟨Z3319,Z6508,Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4696 u117 117),(R Z7522 u28 28),Z473⟩,⟨Z1554,(R Z5258 u102 102),Z1554,Z1554⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z5743 u102 102) u117 117),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3546,Z6720,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4879 u76 76) u109 109) u117 117),Z7701,(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1760 u102 102),(R (R Z5361 u26 26) u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2676,Z6002,Z2676,Z2676⟩,⟨Z3776,Z6836,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7043 u28 28),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5069 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5489,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,(R (R Z4390 u93 93) u109 109),(R Z7254 u28 28),Z290⟩,⟨(R u121 Z1277 121),(R Z5176 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2299,(R (R Z5649 u117 117) u127 127),Z2299,Z2299⟩,⟨Z3372,(R Z6558 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4756 u76 76) u84 84),(R Z7578 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5296,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z5818 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,Z6748,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z4916 u84 84),(R Z7740 u28 28),(R u1 Z817 1)⟩,⟨Z1820,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1820,Z1820⟩,⟨Z2740,Z6054,Z2740,Z2740⟩,⟨Z3821,Z6863,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4188 u84 84) u127 127),Z7114,(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5088 u84 84) u93 93),Z1114,Z1114⟩,⟨Z2177,(R Z5519 u93 93),Z2177,Z2177⟩,⟨(R (R Z3119 u116 116) u128 128),Z6416,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4524 u102 102) u109 109),(R Z7288 u116 116),(R u71 Z326 71)⟩,⟨Z1373,(R (R Z5198 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u62 Z2362 62),(R Z5680 u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z6602,Z3427,Z3427⟩⟩,⟨⟨Z621,(R (R (R Z4792 u26 26) u76 76) u90 90),Z7614,Z621⟩,⟨Z1659,(R (R Z5320 u26 26) u90 90),Z1659,Z1659⟩,⟨(R Z2612 u116 116),Z5855,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z6772,Z3663,Z3663⟩⟩,⟨⟨Z877,(R (R Z4946 u26 26) u90 90),(R Z7767 u28 28),Z877⟩,⟨(R u104 Z1851 104),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2837,Z6100,Z2837,Z2837⟩,⟨Z3866,Z6890,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4268 u26 26) u90 90),(R Z7170 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5119 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2212 43),(R Z5549 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3205 126),Z6460,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4644 u109 109),Z7490,(R u1 Z405 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5230 u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u43 Z2413 43),(R Z5712 u102 102),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3503,(R Z6668 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z7650 u28 28) u116 116),(R u80 Z689 80)⟩,⟨Z1712,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1712,Z1712⟩,⟨Z2655,Z5950,Z2655,Z2655⟩,⟨Z3719,Z6811,Z3719,Z3719⟩⟩,⟨⟨Z958,Z4992,(R Z7828 u116 116),Z958⟩,⟨Z1895,(R (R Z5430 u93 93) u127 127),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6168,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3976 u76 76),Z6914,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4068 u93 93),(R Z7000 u28 28),(R u1 Z17 1)⟩,⟨Z1023,(R Z5050 u127 127),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5463 u102 102) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4316 u93 93),(R Z7228 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1199,(R (R Z5149 u84 84) u109 109),Z1199,Z1199⟩,⟨Z2262,(R Z5598 u102 102),Z2262,Z2262⟩,⟨Z3326,Z6524,Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4708 u127 127),(R (R Z7529 u28 28) u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1566,(R (R Z5264 u102 102) u117 117),Z1566,Z1566⟩,⟨(R u104 (R u80 Z2489 80) 104),(R (R Z5752 u102 102) u127 127),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3575,Z6728,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4885 u76 76) u117 117),Z7714,(R u71 Z749 71)⟩,⟨(R Z1764 u102 102),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2686,Z6016,Z2686,Z2686⟩,⟨Z3783,(R Z6845 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4133 u84 84) u93 93),(R Z7066 u116 116),(R u65 Z33 65)⟩,⟨Z1082,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z5499 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6368,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4400 u93 93),Z7266,(R (R Z297 u72 72) u102 102)⟩,⟨Z1353,(R Z5181 u84 84),Z1353,Z1353⟩,⟨Z2310,(R Z5656 u102 102),Z2310,Z2310⟩,⟨Z3378,(R Z6568 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z555,(R (R Z4763 u76 76) u84 84),(R Z7586 u116 116),Z555⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5302 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2573,(R (R Z5824 u109 109) u117 117),Z2573,Z2573⟩,⟨Z3619,Z6753,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R Z4923 u93 93),(R Z7748 u28 28),(R u65 Z840 65)⟩,⟨Z1827,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1827,Z1827⟩,⟨Z2772,(R Z6062 u28 28),Z2772,Z2772⟩,⟨Z3830,Z6868,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R Z7129 u28 28),(R u65 Z68 65)⟩,⟨Z1123,(R Z5095 u84 84),Z1123,Z1123⟩,⟨Z2186,(R (R Z5524 u93 93) u109 109),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6424,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4548 u102 102),Z7309,(R u71 Z330 71)⟩,⟨Z1378,(R (R Z5203 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u62 Z2368 62),Z5691,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,Z6620,Z3439,Z3439⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4797 u26 26) u76 76) u90 90),Z7627,(R Z647 u109 109)⟩,⟨(R u1 Z1677 1),(R (R (R Z5327 u26 26) u90 90) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R Z5864 u117 117),Z2620,Z2620⟩,⟨Z3670,Z6794,Z3670,Z3670⟩⟩,⟨⟨Z909,(R (R (R Z4951 u26 26) u90 90) u127 127),Z7797,Z909⟩,⟨Z1859,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1859,Z1859⟩,⟨(R Z2850 u56 56),Z6114,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3875,Z6894,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4282 u26 26) u90 90) u109 109),Z7179,Z159⟩,⟨(R u7 Z1149 7),(R (R Z5127 u84 84) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2245 43),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3209 126),Z6468,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4648 u109 109) u127 127),Z7497,(R u65 Z422 65)⟩,⟨Z1459,(R Z5236 u102 102),Z1459,Z1459⟩,⟨Z2425,(R (R Z5727 u102 102) u109 109),Z2425,Z2425⟩,⟨Z3510,Z6692,Z3510,Z3510⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4837 u76 76) u127 127),(R Z7671 u116 116),(R u80 Z693 80)⟩,⟨Z1726,(R (R Z5346 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2659,Z5968,Z2659,Z2659⟩,⟨Z3738,(R Z6816 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z967 u84 84),(R Z5001 u127 127),Z7837,(R Z967 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5435 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2943 57),Z6188,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z6922 u28 28),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u117 117),Z7023,(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5059 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5471,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6264,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4342,Z7235,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5153 u84 84) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2285,(R (R Z5607 u102 102) u127 127),Z2285,Z2285⟩,⟨Z3339,(R Z6534 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R (R Z4735 u26 26) u76 76) u90 90),Z7551,Z493⟩,⟨Z1579,(R Z5273 u117 117),Z1579,Z1579⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5769,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3593,Z6737,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4897 u76 76) u127 127),Z7727,(R u80 Z794 80)⟩,⟨Z1794,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1794,Z1794⟩,⟨(R Z2692 u56 56),Z6030,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3799,Z6850,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u84 84),Z7088,(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2151,(R Z5509 u93 93),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6386,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4416 u93 93),Z7275,(R u7 Z308 7)⟩,⟨Z1360,(R (R Z5188 u84 84) u117 117),Z1360,Z1360⟩,⟨Z2319,(R (R Z5662 u102 102) u127 127),Z2319,Z2319⟩,⟨Z3386,Z6580,Z3386,Z3386⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4779 u76 76),(R Z7591 u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1637,(R Z5308 u117 117),Z1637,Z1637⟩,⟨Z2585,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2585,Z2585⟩,⟨Z3644,Z6757,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4937 u26 26) u90 90),(R Z7755 u28 28),(R u65 Z849 65)⟩,⟨Z1834,(R (R Z5398 u26 26) u90 90),Z1834,Z1834⟩,⟨(R u62 Z2789 62),Z6074,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,(R Z6879 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z87,(R Z4252 u127 127),Z7141,Z87⟩,⟨Z1127,(R (R Z5105 u84 84) u93 93),Z1127,Z1127⟩,⟨(R u43 Z2196 43),(R (R Z5531 u93 93) u127 127),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 Z3181 62),Z6440,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4564,(R Z7358 u28 28),(R u7 Z335 7)⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨(R (R Z2396 u102 102) u109 109),Z5696,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3447,Z6632,Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R Z4802 u76 76) u102 102),Z7637,Z652⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z5874,Z2629,Z2629⟩,⟨Z3677,Z6799,Z3677,Z3677⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4956,Z7812,(R (R Z914 u84 84) u90 90)⟩,⟨Z1873,(R (R Z5420 u93 93) u102 102),Z1873,Z1873⟩,⟨(R (R Z2877 u117 117) u127 127),Z6126,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3879,(R Z6899 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4288 u26 26) u90 90),Z7203,Z163⟩,⟨(R u71 Z1165 71),(R Z5132 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2249 43),(R Z5570 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3230,(R Z6486 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),(R Z4670 u127 127),Z7508,(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5243 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5732 u102 102),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,(R Z6702 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4844 u76 76),Z7682,(R u7 Z719 7)⟩,⟨Z1740,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1740,Z1740⟩,⟨(R Z2663 u116 116),Z5986,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3757,Z6820,Z3757,Z3757⟩⟩,⟨⟨Z973,(R Z5006 u102 102),(R Z7849 u116 116),Z973⟩,⟨(R Z1945 u40 40),(R Z5439 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2950 121),(R Z6196 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4002 u76 76),(R Z6961 u28 28),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4032 u76 76),(R Z6980 u116 116),(R u1 Z6 1)⟩,⟨Z982,(R Z5013 u109 109),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5447,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6220,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7213 u116 116),(R (R Z189 u72 72) u76 76)⟩,⟨(R u71 Z1174 71),(R (R Z5138 u84 84) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R (R Z5582 u93 93) u117 117),Z2254,Z2254⟩,⟨(R Z3235 u64 64),Z6500,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4691 u127 127),Z7516,(R Z461 u26 26)⟩,⟨(R u126 Z1546 126),(R Z5254 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5738 u102 102),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3531,Z6714,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4863 u76 76),(R Z7693 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1754,(R (R Z5357 u26 26) u90 90),Z1754,Z1754⟩,⟨Z2670,Z5996,Z2670,Z2670⟩,⟨Z3763,Z6830,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4124 u84 84),Z7039,(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5066 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5486 u109 109),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3020 57),(R Z6288 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,(R Z4376 u93 93),(R Z7250 u28 28),Z268⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5631 u109 109) u127 127),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3355,(R Z6548 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z7562 u116 116),(R Z540 u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5291 u109 109) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z6744,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z4909 u84 84),(R Z7737 u28 28),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R Z1816 u107 107),(R (R Z5377 u26 26) u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2732,Z6047,Z2732,Z2732⟩,⟨Z3806,Z6859,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),Z7104,(R u1 Z44 1)⟩,⟨Z1108,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1108,Z1108⟩,⟨Z2166,(R Z5515 u93 93),Z2166,Z2166⟩,⟨(R (R Z3097 u28 28) u64 64),Z6408,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4486,(R Z7281 u116 116),(R u7 Z317 7)⟩,⟨Z1369,(R (R Z5195 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u62 Z2356 62),(R Z5668 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R Z6594 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z609,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z7601,Z609⟩,⟨(R u80 Z1646 80),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2608 u116 116),(R (R Z5849 u117 117) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3656,Z6763,Z3656,Z3656⟩⟩,⟨⟨Z859,(R (R Z4942 u26 26) u90 90),(R (R Z7764 u28 28) u116 116),Z859⟩,⟨Z1846,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1846,Z1846⟩,⟨(R u126 Z2816 126),Z6092,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,Z6887,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4263 u26 26) u90 90),(R Z7156 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5115 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2207 43),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3198 126),Z6450,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4632 u109 109),Z7392,(R u1 Z392 1)⟩,⟨Z1427,(R (R Z5224 u93 93) u102 102),Z1427,Z1427⟩,⟨(R u43 Z2407 43),(R Z5707 u127 127),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3498,Z6652,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4821 u76 76) u93 93),(R Z7646 u28 28),(R u80 Z680 80)⟩,⟨(R u65 Z1703 65),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z5918,Z2637,Z2637⟩,⟨Z3713,Z6807,Z3713,Z3713⟩⟩,⟨⟨Z940,(R Z4987 u117 117),(R Z7821 u116 116),Z940⟩,⟨Z1888,(R Z5426 u93 93),Z1888,Z1888⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6144,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3884,Z6910,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4059 u26 26) u90 90),(R Z6994 u28 28),(R u1 Z14 1)⟩,⟨(R Z994 u28 28),Z5036,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1997 7),(R Z5457 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6232,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z194,(R (R (R Z4310 u26 26) u90 90) u127 127),Z7224,Z194⟩,⟨Z1193,(R (R (R Z5144 u84 84) u102 102) u117 117),Z1193,Z1193⟩,⟨Z2258,(R Z5590 u109 109),Z2258,Z2258⟩,⟨Z3320,Z6512,Z3320,Z3320⟩⟩,⟨⟨Z484,Z4704,(R Z7524 u28 28),Z484⟩,⟨Z1557,(R (R Z5260 u102 102) u109 109),Z1557,Z1557⟩,⟨(R u104 Z2482 104),(R (R Z5746 u102 102) u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3547,Z6722,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4881 u76 76) u109 109),Z7705,(R u71 Z742 71)⟩,⟨(R Z1761 u102 102),(R (R (R Z5362 u26 26) u90 90) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2680,Z6004,Z2680,Z2680⟩,⟨Z3778,(R Z6837 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7044,(R u65 Z30 65)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5492,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6360,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4392 u93 93) u109 109),(R Z7256 u28 28),(R Z294 u72 72)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5177 u84 84) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2304,(R Z5652 u127 127),Z2304,Z2304⟩,⟨Z3373,(R Z6560 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4757 u76 76) u84 84) u102 102),Z7581,(R Z545 u107 107)⟩,⟨Z1606,(R Z5297 u127 127),Z1606,Z1606⟩,⟨(R Z2556 u117 117),(R (R Z5819 u109 109) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z6750,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4917 u84 84) u117 117),(R Z7742 u28 28),(R u1 Z823 1)⟩,⟨Z1821,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1821,Z1821⟩,⟨Z2741,Z6056,Z2741,Z2741⟩,⟨Z3823,Z6865,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4192 u26 26) u90 90),Z7124,(R u65 Z65 65)⟩,⟨Z1118,(R Z5089 u84 84),Z1118,Z1118⟩,⟨Z2180,(R (R Z5520 u93 93) u127 127),Z2180,Z2180⟩,⟨(R Z3120 u128 128),Z6418,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4528 u102 102),Z7289,(R u71 Z327 71)⟩,⟨Z1375,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1375,Z1375⟩,⟨(R u62 Z2364 62),(R Z5682 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,Z6608,Z3428,Z3428⟩⟩,⟨⟨Z623,(R (R (R Z4793 u26 26) u76 76) u90 90),Z7615,Z623⟩,⟨(R u1 Z1663 1),(R (R Z5321 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z5856 u127 127),Z2613,Z2613⟩,⟨Z3665,Z6776,Z3665,Z3665⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4947 u26 26) u90 90),(R (R Z7768 u28 28) u116 116),(R Z885 u26 26)⟩,⟨Z1853,(R (R Z5410 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2839,Z6102,Z2839,Z2839⟩,⟨Z3868,(R Z6891 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4272 u26 26) u90 90) u102 102),Z7175,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5121 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R (R Z5559 u93 93) u109 109),Z2242,Z2242⟩,⟨(R u126 Z3206 126),Z6462,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4645 u109 109) u127 127),(R Z7491 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5231 u93 93) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2415,(R (R Z5713 u102 102) u117 117),Z2415,Z2415⟩,⟨Z3505,Z6670,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z690 80),(R Z4826 u76 76),Z7654,(R u80 Z690 80)⟩,⟨Z1720,(R (R Z5342 u26 26) u90 90),Z1720,Z1720⟩,⟨Z2656,Z5956,Z2656,Z2656⟩,⟨Z3733,Z6812,Z3733,Z3733⟩⟩,⟨⟨Z961,(R Z4994 u109 109),(R Z7830 u116 116),Z961⟩,⟨Z1897,Z5431,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6172,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3978 u76 76) u84 84),Z6918,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4080 u102 102),Z7016,(R u1 Z18 1)⟩,⟨Z1032,(R (R Z5053 u117 117) u127 127),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5466,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2964 121),Z6252,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4328 u102 102),Z7231,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1203,(R Z5150 u84 84),Z1203,Z1203⟩,⟨Z2279,(R (R Z5600 u102 102) u109 109),Z2279,Z2279⟩,⟨Z3328,(R Z6526 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4716 u117 117),(R Z7530 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1574,(R Z5266 u102 102),Z1574,Z1574⟩,⟨(R u104 Z2491 104),(R Z5761 u109 109),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3579,Z6731,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z4887 u76 76),(R Z7716 u116 116),(R u71 Z751 71)⟩,⟨Z1765,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1765,Z1765⟩,⟨(R Z2689 u56 56),Z6020,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3784,(R (R Z6846 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4134 u84 84) u93 93),Z7082,(R u65 Z34 65)⟩,⟨Z1086,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1086,Z1086⟩,⟨(R u121 Z2119 121),(R Z5502 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6376,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4404 u93 93),Z7268,(R u7 Z304 7)⟩,⟨Z1355,(R (R Z5182 u84 84) u127 127),Z1355,Z1355⟩,⟨Z2313,(R Z5657 u102 102),Z2313,Z2313⟩,⟨Z3382,Z6570,Z3382,Z3382⟩⟩,⟨⟨Z561,(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7588 u28 28),Z561⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5303 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,(R (R Z5827 u109 109) u127 127),Z2576,Z2576⟩,⟨Z3620,(R Z6754 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z4926 u102 102),(R Z7750 u28 28),(R u65 Z843 65)⟩,⟨Z1828,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R Z6064 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,Z6871,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4224 u109 109),(R Z7130 u28 28),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5101 u84 84) u127 127),Z1124,Z1124⟩,⟨Z2187,(R Z5527 u93 93),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6428,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4551 u102 102) u127 127),(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨Z1381,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R Z5692 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z6622 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127),(R Z7628 u116 116),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R (R (R Z5328 u26 26) u90 90) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2622,(R (R Z5865 u117 117) u127 127),Z2622,Z2622⟩,⟨Z3671,Z6795,Z3671,Z3671⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4953,Z7799,(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2851,Z6116,Z2851,Z2851⟩,⟨Z3876,Z6895,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4283 u26 26) u90 90) u109 109),Z7184,Z160⟩,⟨(R u71 Z1158 71),(R Z5128 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2246 43),(R (R Z5564 u93 93) u109 109),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6472,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R Z7499 u116 116),(R u65 Z424 65)⟩,⟨Z1461,(R Z5239 u109 109),Z1461,Z1461⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5728 u102 102) u109 109) u117 117),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3512,(R Z6694 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z703,(R (R Z4838 u76 76) u102 102),Z7672,Z703⟩,⟨Z1729,(R (R Z5347 u26 26) u90 90),Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z5976,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3739,Z6817,Z3739,Z3739⟩⟩,⟨⟨(R Z968 u84 84),(R Z5002 u102 102),(R Z7838 u116 116),(R Z968 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5436,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6190,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),Z6948,(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u127 127),Z7024,(R u65 Z22 65)⟩,⟨Z1046,(R Z5060 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z5472 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6268,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4347,Z7241,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R Z5155 u84 84),Z1210,Z1210⟩,⟨(R Z2289 u107 107),(R Z5609 u109 109),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3341,(R Z6536 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z499,(R Z4739 u76 76),Z7553,Z499⟩,⟨Z1584,Z5275,Z1584,Z1584⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R Z6738 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4899 u76 76) u117 117),(R Z7728 u116 116),(R u80 Z800 80)⟩,⟨Z1803,(R (R (R (R Z5372 u26 26) u90 90) u102 102) u127 127),Z1803,Z1803⟩,⟨Z2722,Z6032,Z2722,Z2722⟩,⟨Z3800,Z6852,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4160 u84 84) u109 109),Z7091,(R u1 Z38 1)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2157,(R (R Z5510 u93 93) u102 102),Z2157,Z2157⟩,⟨Z3071,Z6392,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4418 u93 93) u127 127),(R Z7276 u116 116),(R u7 Z311 7)⟩,⟨Z1361,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1361,Z1361⟩,⟨Z2320,(R Z5664 u109 109),Z2320,Z2320⟩,⟨Z3388,Z6586,Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z7593 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R (R Z5309 u117 117) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2586,(R (R Z5837 u109 109) u127 127),Z2586,Z2586⟩,⟨Z3645,Z6758,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4938 u26 26) u90 90) u93 93),(R Z7756 u28 28),(R u65 Z851 65)⟩,⟨Z1838,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1838,Z1838⟩,⟨(R u62 Z2790 62),Z6078,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,Z6880,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4255 u26 26) u90 90),Z7145,Z88⟩,⟨Z1128,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1128,Z1128⟩,⟨(R u43 Z2198 43),(R (R (R Z5534 u93 93) u102 102) u109 109),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 Z3182 62),(R Z6442 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4576 u117 117),(R Z7359 u28 28),(R u7 Z337 7)⟩,⟨Z1390,(R Z5211 u102 102),Z1390,Z1390⟩,⟨Z2401,(R Z5697 u127 127),Z2401,Z2401⟩,⟨Z3449,Z6638,Z3449,Z3449⟩⟩,⟨⟨Z657,(R Z4806 u76 76),Z7639,Z657⟩,⟨(R u65 Z1695 65),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z5878,Z2631,Z2631⟩,⟨Z3707,Z6802,Z3707,Z3707⟩⟩,⟨⟨(R Z915 u90 90),(R Z4965 u127 127),(R Z7813 u116 116),(R Z915 u90 90)⟩,⟨Z1874,(R Z5421 u93 93),Z1874,Z1874⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6128,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3880,Z6900,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4292 u26 26) u90 90),Z7204,Z164⟩,⟨(R u71 Z1167 71),(R Z5133 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2250 43),(R (R Z5576 u93 93) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3231,(R Z6488 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4671 u127 127),(R Z7510 u116 116),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R Z5247 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5733 u102 102),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3522,(R Z6704 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R Z4847 u76 76),(R Z7683 u116 116),(R u7 Z720 7)⟩,⟨Z1741,(R (R (R Z5352 u26 26) u90 90) u102 102),Z1741,Z1741⟩,⟨(R Z2664 u116 116),Z5988,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3758,Z6822,Z3758,Z3758⟩⟩,⟨⟨Z974,(R Z5007 u102 102),(R Z7851 u116 116),Z974⟩,⟨Z1949,Z5441,Z1949,Z1949⟩,⟨(R u121 Z2951 121),Z6200,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4008 u76 76) u102 102),(R Z6969 u116 116),(R (R Z4008 u76 76) u102 102),(R (R Z4008 u76 76) u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
