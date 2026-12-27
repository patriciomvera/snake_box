import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008871808172043) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1103472078994309146) (lf 12013854883) (lf 12013854883)) (node (lf 6241787917) (lf 7674737335355692335136) (lf 6241787917) (lf 6241787917)) (lf 2007267)) (node (node (lf 774704907278172292) (lf 1117012562409111563) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 134704134553680) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 8781541985277836836906) (lf 47834326425623) (lf 47834326425623)) (lf 3285391)) (node (node (lf 10182836931262867980292) (lf 15033172020) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 7674539165976971395084) (lf 16711688377) (lf 16711688377)) (lf 69825498701911) (lf 3506485)) (node (node (lf 121506572230797) (lf 1117015860944044118) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305052832) (lf 7674737328758622568468) (lf 869299194305052832) (lf 869299194305052832)) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 1335431) (lf 12482723851) (lf 1335431) (lf 1335431)) (node (lf 319525) (lf 1103490771094913056) (lf 319525) (lf 319525)) (node (lf 7449731143) (lf 7969786163542802956324) (lf 7449731143) (lf 7449731143)) (lf 8523817079)) (node (node (lf 1302667) (lf 981870486713958428) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1103512763743715396) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565960) (lf 909834889216999492) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293453)) (node (node (lf 10805764245) (lf 136351925076026) (lf 10805764245) (lf 10805764245)) (node (lf 855787295844221098) (lf 7305676342096147333132) (lf 855787295844221098) (lf 855787295844221098)) (lf 1144037465621479630) (lf 3522881)) (node (node (lf 6375612447) (lf 9372063008604333998182) (lf 6375612447) (lf 6375612447)) (node (lf 4899512387) (lf 7674593214670058078230) (lf 4899512387) (lf 4899512387)) (lf 7047274569) (lf 3539321))) (node (node (node (lf 2483200005) (lf 1105992) (lf 2483200005) (lf 2483200005)) (node (lf 12550758563) (lf 1103503965503078436) (lf 12550758563) (lf 12550758563)) (node (lf 15101206673) (lf 828755801064947750) (lf 15101206673) (lf 15101206673)) (lf 1693419988130267224)) (node (node (lf 401425) (lf 126454307012636) (lf 401425) (lf 401425)) (node (lf 3557187603) (lf 5534689831825006821388) (lf 3557187603) (lf 3557187603)) (node (lf 121510733439179) (lf 1071978769453793374) (lf 121510733439179) (lf 121510733439179)) (lf 3162395)) (node (node (lf 1269787) (lf 1144030862041055304) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 7453376395475658784780) (lf 69823350956063) (lf 69823350956063)) (lf 12986944727638820388896) (lf 3260753)) (node (node (lf 14966841503) (lf 1103509461450686476) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 6272613645666841002010) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1648386740299874350) (lf 85770966892555))) (node (node (node (lf 221195) (lf 1144030862041055243) (lf 221195) (lf 221195)) (node (lf 103915728511147) (lf 1103478677137915946) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 7674728331454972461094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089087)) (node (node (lf 5570207763) (lf 119858310889516) (lf 5570207763) (lf 5570207763)) (node (lf 12416508055) (lf 8781316788803793485836) (lf 12416508055) (lf 12416508055)) (node (lf 6510321749) (lf 8781587036667273412678) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 8043618172539877081226) (lf 1008922871206690900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 828753600833699860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1892579) (lf 3440987)) (node (node (lf 123705863938193) (lf 1103466581167652886) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047094345) (lf 8560027928508030550048) (lf 7047094345) (lf 7047094345)) (lf 16040730801) (lf 10470121500)))) (node (node (node (node (lf 286731) (lf 116553870114827) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1103486372645683226) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802479628) (lf 828753601907441700) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 2023635)) (node (node (lf 647185) (lf 1117015861950873696) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 134706147819630) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 972878686393663536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3449251)) (node (node (lf 117108525670547) (lf 105565599039546) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 7231844329804901122060) (lf 34638576050203) (lf 34638576050203)) (lf 69825364451407) (lf 3440955)) (node (node (lf 103914386137229) (lf 17046683734) (lf 103914386137229) (lf 103914386137229)) (node (lf 4765294659) (lf 7674755343157132083220) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 3359091))) (node (node (node (lf 1597579) (lf 105557948629003) (lf 1597579) (lf 1597579)) (node (lf 860197) (lf 1103509462792863776) (lf 860197) (lf 860197)) (node (lf 14966989007) (lf 909828290805055524) (lf 14966989007) (lf 14966989007)) (lf 8523800663)) (node (node (lf 1433735) (lf 102265050841116) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 1103509465343000646) (lf 4362477615) (lf 4362477615)) (node (lf 15101272277) (lf 1071964475802632260) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 14563942551) (lf 8043735284817523802176) (lf 14563942551) (lf 14563942551)) (node (lf 855786745484361882) (lf 7231916387398939181068) (lf 855786745484361882) (lf 855786745484361882)) (lf 1144037465621381278) (lf 3260743)) (node (node (lf 4228112407) (lf 1103466580496564236) (lf 4228112407) (lf 4228112407)) (node (lf 116561454579844) (lf 7231916392896497319958) (lf 116561454579844) (lf 116561454579844)) (lf 16040878283) (lf 3391869))) (node (node (node (lf 13221601413) (lf 139646433034251) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1103478676869480486) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 7969786164642314584102) (lf 6107603027) (lf 6107603027)) (lf 1121531563521802424)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 6124985642184786214924) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 7674737355146901635140) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 85232590957989897477251082) (lf 136347495612488) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117051) (lf 8560181039900245147660) (lf 140200686117051) (lf 140200686117051)) (lf 123710025113761) (lf 3391829)) (node (node (lf 10625612834976808796176) (lf 1103472078591655956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120453701) (lf 828753601236353050) (lf 44535120453701) (lf 44535120453701)) (lf 2089199) (lf 85765396856843))) (node (node (node (lf 1269899) (lf 123154362794070) (lf 1269899) (lf 1269899)) (node (lf 103915728511141) (lf 1103500667370799146) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 7969885243834116915238) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 139649520484396) (lf 12013707411) (lf 12013707411)) (node (lf 12819259543) (lf 7305586270103599759372) (lf 12819259543) (lf 12819259543)) (node (lf 6241820701) (lf 8191327260602071187536) (lf 6241820701) (lf 6241820701)) (lf 3457321)) (node (node (lf 15944730714125) (lf 119860995244116) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 7969741118750436147220) (lf 175926223028256) (lf 175926223028256)) (lf 1892455) (lf 3318163)) (node (node (lf 15101075617) (lf 1103475377260806166) (lf 15101075617) (lf 15101075617)) (node (lf 12175256455500754599946) (lf 7674593220167616217120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15973613744) (lf 94561490010123)))) (node (node (node (node (lf 9518817198302440800260) (lf 136347495333899) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 94569074278532) (lf 1103509462390210586) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 7969741127546529169444) (lf 5436465227) (lf 5436465227)) (lf 1728691)) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1103500668712976446) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 7969876242132420296752) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 8043735281518988918842) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 7674584201973245181964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 105785658223678075989245982) (lf 3162431)) (node (node (lf 8117414157133615939732) (lf 136354072559706) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 6125039690877872898070) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394310) (lf 3539315))) (node (node (node (lf 7158066364012550996100) (lf 981890277923356683) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1103478676735262756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 7674728330355460833316) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 1103512764146368586) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 1044943977549987910) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 14564139157) (lf 119859653066816) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 936849886958714892) (lf 12953559213) (lf 12953559213)) (lf 53332690018337) (lf 3457353)) (node (node (lf 10805829783) (lf 134702523580428) (lf 10805829783) (lf 10805829783)) (node (lf 14228693124) (lf 891813891356016662) (lf 14228693124) (lf 14228693124)) (lf 15973761226) (lf 3506557))) (node (node (node (lf 1237127) (lf 981901273039798283) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 1103489671985922086) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 891813892429758502) (lf 14295916739) (lf 14295916739)) (lf 1007725)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703188) (lf 7010429357724455305228) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867162) (lf 7969930296323065118788) (lf 999920078253867162) (lf 999920078253867162)) (lf 3490077)) (node (node (lf 102814874558611) (lf 15033172040) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117039) (lf 8781559983183671934988) (lf 140200686117039) (lf 140200686117039)) (lf 1013431976714764496) (lf 3539285)) (node (node (lf 10805829789) (lf 1103486372243030036) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874311) (lf 7674611231267590848538) (lf 57729796874311) (lf 57729796874311)) (lf 17114718415) (lf 954848891969896476))) (node (node (node (lf 3020136461) (lf 1138774) (lf 3020136461) (lf 3020136461)) (node (lf 846773498580123812) (lf 1103490772168654896) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406084) (lf 8191327237512327004198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773386943)) (node (node (lf 14161207443) (lf 589876) (lf 14161207443) (lf 14161207443)) (node (lf 16577454231) (lf 5903651734897633214476) (lf 16577454231) (lf 16577454231)) (lf 14832853149) (lf 3260715)) (node (node (lf 10478164982626875817996) (lf 136353669906516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389105) (lf 882806691967041556) (lf 106115691389105) (lf 106115691389105)) (lf 61029808365639) (lf 3440993)) (node (node (lf 2885984291) (lf 1103489670912180246) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 7231916398394055458848) (lf 981897982089117834) (lf 981897982089117834)) (lf 974931) (lf 94563771711499)))) (node (node (node (node (lf 1335429) (lf 954865381221548043) (lf 1335429) (lf 1335429)) (node (lf 1324114368627269666) (lf 1103478676466827296) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5302214727) (lf 828759099465662500) (lf 5302214727) (lf 5302214727)) (lf 958517)) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 1103496271069052996) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 8560181059691454447664) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 1252047977422446610) (lf 12482953274) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015911276715) (lf 7453232280287582666764) (lf 105015911276715) (lf 105015911276715)) (lf 140202833862863) (lf 3375425)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 6125057705276382412822) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 3424633))) (node (node (node (lf 303109) (lf 1144019866924613643) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 1103490771363348516) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 7969930278730879074340) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 2214731789) (lf 119857237147676) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1103512764549021776) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357895706) (lf 999913478834339920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227927)) (node (node (lf 972878685320429716) (lf 116554004594760) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1564735) (lf 7305793435686459179020) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3391821)) (node (node (lf 12819095707) (lf 1103496267310956556) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106405347394) (lf 8191246163922941165590) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 130857051963562) (lf 3408255))) (node (node (node (lf 598033) (lf 14227767307) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 1103500667102363686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 981901281160872082) (lf 999900283486847014) (lf 981901281160872082) (lf 981901281160872082)) (lf 2007261)) (node (node (lf 1204243) (lf 954857684774584364) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 7674512144379207122956) (lf 12416606375) (lf 12416606375)) (node (lf 6510321755) (lf 8560262135479863541828) (lf 6510321755) (lf 6510321755)) (lf 3244321)) (node (node (lf 120409073868947) (lf 15435874376) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325179) (lf 7231844334202947633172) (lf 17114325179) (lf 17114325179)) (lf 1013430876934635680) (lf 3178841)) (node (node (lf 15100813471) (lf 1103500665894404116) (lf 15100813471) (lf 15100813471)) (node (lf 5436416069) (lf 7674737332057157451802) (lf 5436416069) (lf 5436416069)) (lf 16040911023) (lf 981870486713761803))) (node (node (node (lf 6346382602072256233604) (lf 139646433148939) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 1103512762401538096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106587207) (lf 936849888971980842) (lf 48934106587207) (lf 48934106587207)) (lf 140203706269886)) (node (node (lf 1220629) (lf 119852807929908) (lf 1220629) (lf 1220629)) (node (lf 1107986675349635222) (lf 7010456379322219577356) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1008927827197329564) (lf 3457325)) (node (node (lf 88521223397517) (lf 1035947767908483158) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557105825) (lf 7674728321559367811092) (lf 106115557105825) (lf 106115557105825)) (lf 128108608643271) (lf 3342691)) (node (node (lf 11476967587) (lf 1103503964563554326) (lf 11476967587) (lf 11476967587)) (node (lf 7315480645) (lf 7305766425083811184672) (lf 7315480645) (lf 7315480645)) (lf 811059) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 102258474123275) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1103473178505953306) (lf 15235080355) (lf 15235080355)) (node (lf 7315529741) (lf 7969885240535582031904) (lf 7315529741) (lf 7315529741)) (lf 2007251)) (node (node (lf 139275) (lf 1144034160575987723) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 134704671424600) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8560289142783976652842) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 15435874356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039993) (lf 7969687071156861091852) (lf 2039993) (lf 2039993)) (lf 53332690001951) (lf 3522869)) (node (node (lf 88521223348365) (lf 1144037459110920278) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194036617376) (lf 7969885233938512265236) (lf 869299194036617376) (lf 869299194036617376)) (lf 135805324288199) (lf 3309935))) (node (node (node (lf 1597575) (lf 12483387450) (lf 1597575) (lf 1597575)) (node (lf 401447) (lf 1103492970118201376) (lf 401447) (lf 401447)) (node (lf 7449862223) (lf 8560081973902582349860) (lf 7449862223) (lf 7449862223)) (lf 8121147495)) (node (node (lf 1433739) (lf 10469408796) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1103496271203270726) (lf 16040583343) (lf 16040583343)) (node (lf 12691900403601495457864) (lf 936856486981271620) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3162383)) (node (node (lf 12416376981) (lf 139650460008506) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844221082) (lf 7453250294686092181516) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 2080595991) (lf 134704670924888) (lf 2080595991) (lf 2080595991)) (node (lf 5704818755) (lf 7969741119849947774998) (lf 5704818755) (lf 5704818755)) (lf 8121032777) (lf 3187075))) (node (node (node (lf 4630683653) (lf 589835) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1103509463061299236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329751184) (lf 828759099599880230) (lf 123159329751184) (lf 123159329751184)) (lf 136905775456473)) (node (node (lf 663569) (lf 136349911810076) (lf 663569) (lf 663569)) (node (lf 3959840787) (lf 5682263784414951669772) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439131) (lf 7305793463174249873470) (lf 121510733439131) (lf 121510733439131)) (lf 3195163)) (node (node (lf 50031738724379) (lf 123151745466440) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 7674737324360576057356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 123710025212113) (lf 3293521)) (node (node (lf 1318945) (lf 1103464382010146836) (lf 1318945) (lf 1318945)) (node (lf 126457193447558) (lf 7231844337501482516506) (lf 126457193447558) (lf 126457193447558)) (lf 13503584176538181550126) (lf 9060401163))) (node (node (node (lf 352267) (lf 119855827861590) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 134702523826218) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 7969876236634862157862) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 69826438225983)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (node (lf 16577405095) (lf 6272568601973985820684) (lf 16577405095) (lf 16577405095)) (node (lf 794717) (lf 8191327255104513048646) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 1286173) (lf 14227783764) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7231871355800711905300) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 3490139)) (node (node (lf 123708011454621) (lf 1103469879702585366) (lf 123708011454621) (lf 123708011454621)) (node (lf 7047159881) (lf 828753601639006240) (lf 7047159881) (lf 7047159881)) (lf 15638077617) (lf 1116978478555529244)))) (node (node (node (node (lf 548875) (lf 5771788299) (lf 548875) (lf 548875)) (node (lf 3557072931) (lf 1103489671180615706) (lf 3557072931) (lf 3557072931)) (node (lf 12249124504285399777292) (lf 7231871364596804927524) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 2023603)) (node (node (lf 253963) (lf 1117015860944044043) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1103489673596534846) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 1044936280431722544) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 14295474325) (lf 954865381221662778) (lf 14295474325) (lf 14295474325)) (node (lf 11585104751532957909034) (lf 7305631306099873546252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 105784551419033653416149022) (lf 3473723)) (node (node (lf 121506572181645) (lf 1144040757645852758) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 7969930269934786052116) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 3391859))) (node (node (node (lf 1335443) (lf 954868679756480523) (lf 1335443) (lf 1335443)) (node (lf 860209) (lf 1103512761327796256) (lf 860209) (lf 860209)) (node (lf 16040730831) (lf 936849888569327652) (lf 16040730831) (lf 16040730831)) (lf 7986798679)) (node (node (lf 1695879) (lf 105563585773596) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 1103512763877933126) (lf 4362477613) (lf 4362477613)) (node (lf 16711885013) (lf 936857586492899398) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 14564139159) (lf 116561118134336) (lf 14564139159) (lf 14564139159)) (node (lf 12953559227) (lf 7305703363693911605260) (lf 12953559227) (lf 12953559227)) (lf 1144036915530023070) (lf 3293511)) (node (node (lf 6375596055) (lf 1103469879031496716) (lf 6375596055) (lf 6375596055)) (node (lf 13222035588) (lf 7305703369191469744150) (lf 13222035588) (lf 13222035588)) (lf 16040878251) (lf 3416479))) (node (node (node (lf 11074183301) (lf 116557292945492) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 101166210785318) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 8560081975002093977638) (lf 6107619411) (lf 6107619411)) (lf 1040507)) (node (node (lf 10805715085) (lf 864785691287486508) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 6272559594774731063308) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 7969885260326791331908) (lf 122610245001371) (lf 122610245001371)) (lf 3375389)) (node (node (lf 85232590957989897410068490) (lf 139646433149000) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 8781541968785162420236) (lf 12953575599) (lf 12953575599)) (lf 123709890961617) (lf 3424597)) (node (node (lf 10625756950164884652048) (lf 1103473178103300116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 828755800259641370) (lf 48933166964805) (lf 48933166964805)) (lf 1958095) (lf 837755296490422283))) (node (node (node (lf 1400971) (lf 123151745466379) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1103509463463952426) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 8560181054193896308774) (lf 121510599237829) (lf 121510599237829)) (lf 140204310388959)) (node (node (lf 14161191059) (lf 12482723892) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 7453160222693544607756) (lf 12013854871) (lf 12013854871)) (node (lf 761885) (lf 8560262142076933308496) (lf 761885) (lf 761885)) (lf 3162411)) (node (node (lf 18143888187405) (lf 123159530176596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 7231916391796985692180) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 61029942616135) (lf 3342687)) (node (node (lf 123708011454609) (lf 1103478675795738646) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893198019) (lf 8560036935707285307424) (lf 13893198019) (lf 13893198019)) (lf 15570960560) (lf 837764092583575563)))) (node (node (node (node (lf 1106053) (lf 139646432870411) (lf 1106053) (lf 1106053)) (node (lf 11544076450) (lf 1103472079396962336) (lf 11544076450) (lf 11544076450)) (node (lf 5436465223) (lf 8191102056431446442020) (lf 5436465223) (lf 5436465223)) (lf 1108019663920054450)) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1103509464806129726) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 8191237171017337569328) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 152834129715218) (lf 8265096210403906191418) (lf 152834129715218) (lf 152834129715218)) (node (lf 105016045559979) (lf 828753600296828940) (lf 105016045559979) (lf 105016045559979)) (lf 123710025195727) (lf 3277119)) (node (node (lf 8117414157133615939724) (lf 139652607492186) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 6493974572352735019030) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 1089541) (lf 1008911876090232843) (lf 1089541) (lf 1089541)) (node (lf 10994466657705893576714) (lf 134702523777060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 7674737337554715590692) (lf 14966972615) (lf 14966972615)) (lf 17114783975)) (node (node (lf 7600842271574581133446) (lf 9150539909450900865052) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1103500669920936016) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 1071965575314260038) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 14564139169) (lf 123158187999296) (lf 14564139169) (lf 14564139169)) (node (lf 12953559197) (lf 7305766414088694906892) (lf 12953559197) (lf 12953559197)) (lf 53332689952801) (lf 3162443)) (node (node (lf 12819112095) (lf 1103489670241091596) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 999900282413105174) (lf 1630279) (lf 1630279)) (lf 15973761194) (lf 3539325))) (node (node (node (lf 1368199) (lf 981901276328181844) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 1103490771497566246) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 909828290939273254) (lf 14295916691) (lf 14295916691)) (lf 1007709)) (node (node (lf 14027071633) (lf 954857684640268332) (lf 14027071633) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 7231790286609372577804) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253801626) (lf 8560226106682844512324) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522845)) (node (node (lf 120407060603027) (lf 1035951066443415624) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 8560289126291302236172) (lf 140200686117023) (lf 140200686117023)) (lf 1013431976714764448) (lf 3359063)) (node (node (lf 106113677910173) (lf 1103489670777962516) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436416071) (lf 8191120065332397817882) (lf 5436416071) (lf 5436416071)) (lf 17114718383) (lf 954848888546885643))) (node (node (node (lf 80999653353768227677749252) (lf 136348502523990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 1103500667773452336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 8560262118987189125158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243271902)) (node (node (lf 12013756563) (lf 116554004594740) (lf 12013756563) (lf 12013756563)) (node (lf 855785096216887446) (lf 6125012663782550487052) (lf 855785096216887446) (lf 855785096216887446)) (lf 15101305045) (lf 3309867)) (node (node (lf 10478164980977407000588) (lf 139652204838996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 891813891221798932) (lf 106115691323553) (lf 106115691323553)) (lf 61029808365607) (lf 3490145)) (node (node (lf 6644080675) (lf 1103490770423824406) (lf 6644080675) (lf 6644080675)) (node (lf 5436432453) (lf 7305703374689027883040) (lf 5436432453) (lf 5436432453)) (lf 974899) (lf 981879282806915083)))) (node (node (node (node (lf 1597573) (lf 102260353220619) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 134702523744288) (lf 15503515811) (lf 15503515811)) (node (lf 6375989323) (lf 7231916400593078714404) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 1302673) (lf 17046683659) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1103500669115629636) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 7969930285327948841008) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 10671546515) (lf 8265123232001670463546) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276699) (lf 7674593209172499939340) (lf 105015911276699) (lf 105015911276699)) (lf 140202833862815) (lf 3408193)) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 7674584207470803320854) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 3449251))) (node (node (node (lf 565253) (lf 9060401224) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 1103492970386636836) (lf 11611234467) (lf 11611234467)) (node (lf 6510223433) (lf 8560226089090658467876) (lf 6510223433) (lf 6510223433)) (lf 13872496543863466164312)) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 1103509466550960216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 999917876880851032) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277079)) (node (node (lf 118759605059732) (lf 1008922871206674504) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356244527) (lf 7674728317161321299980) (lf 35738356244527) (lf 35738356244527)) (lf 12986944728738600517664) (lf 3457357)) (node (node (lf 14966579355) (lf 1103500665357533196) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854519879) (lf 7969930271034297679894) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 892973) (lf 3441023))) (node (node (node (lf 145140366835716) (lf 14228217940) (lf 145140366835716) (lf 145140366835716)) (node (lf 11068532857727317475340) (lf 1103503965637296166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 1044936279760633894) (lf 1744981) (lf 1744981)) (lf 2007229)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 7969660049559096819724) (lf 12416606359) (lf 12416606359)) (node (lf 6241869909) (lf 8560289157077627813956) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 6862900449933387776138) (lf 16643981384) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 7305631310497920057364) (lf 140200551866543) (lf 140200551866543)) (lf 1859683) (lf 3277145)) (node (node (lf 12953329821) (lf 972858891627593748) (lf 12953329821) (lf 12953329821)) (node (lf 5973286981) (lf 6125057710773940551712) (lf 5973286981) (lf 5973286981)) (lf 17114718415) (lf 1008892087498440732))) (node (node (node (lf 702640716170477700) (lf 1008926169741606923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 134702926594110) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 999900283755282474) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 29139004465171) (lf 704564) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974287171734) (lf 7231817308207136849932) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1826911) (lf 3375413)) (node (node (lf 86322065875085) (lf 1144034160575987798) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 7969876226739257507860) (lf 106115288670369) (lf 106115288670369)) (lf 128108608643239) (lf 3162479)) (node (node (lf 12013838499) (lf 1103509462121775126) (lf 12013838499) (lf 12013838499)) (node (lf 5033730061) (lf 7305793446681575456800) (lf 5033730061) (lf 5033730061)) (lf 679987) (lf 11543863340))))) (node (node (node (node (node (lf 548869) (lf 105557411659787) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1103475377529241626) (lf 12013887651) (lf 12013887651)) (node (lf 7315431437) (lf 8560181050895361425440) (lf 7315431437) (lf 7315431437)) (lf 2007219)) (node (node (lf 253969) (lf 15033171979) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 134705074077790) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 882806693846089776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211)) (node (node (lf 10537312403) (lf 16643981364) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8191048000041778364428) (lf 16711688377) (lf 16711688377)) (lf 52232909938767) (lf 3359035)) (node (node (lf 103914654638221) (lf 15435874390) (lf 103914654638221) (lf 103914654638221)) (node (lf 869298094524989600) (lf 8191246162823429537812) (lf 869298094524989600) (lf 869298094524989600)) (lf 135805324288167) (lf 3342703))) (node (node (node (lf 1204363) (lf 1116994970222805003) (lf 1204363) (lf 1204363)) (node (lf 860199) (lf 1103496268653133856) (lf 860199) (lf 860199)) (node (lf 14027448523) (lf 882806693040783396) (lf 14027448523) (lf 14027448523)) (lf 8121147479)) (node (node (lf 1695883) (lf 8043618171436002656284) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1103500669249847366) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 999906881764573252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211535)) (node (node (lf 14563860629) (lf 12885491776) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844155546) (lf 8191120057635816423436) (lf 855787295844155546) (lf 855787295844155546)) (lf 1144037465621479582) (lf 3162439)) (node (node (lf 4228112411) (lf 1103463281961631756) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 8191102048734865047574) (lf 5704851525) (lf 5704851525)) (lf 16712016103) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1138760) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1103512761596231716) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7305703377987562766374) (lf 1728595) (lf 1728595)) (lf 136904835801273)) (node (node (lf 3288604689) (lf 139648446742556) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 5903624713299868942348) (lf 1532083) (lf 1532083)) (node (lf 121510733373595) (lf 7674737351848366751806) (lf 121510733373595) (lf 121510733373595)) (lf 3244315)) (node (node (lf 85231410240267290920763402) (lf 704584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 7969885229540465754124) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123710025179345) (lf 3342673)) (node (node (lf 53328528777233) (lf 1103466581033435156) (lf 53328528777233) (lf 53328528777233)) (node (lf 126457663250566) (lf 7305631313796454940698) (lf 126457663250566) (lf 126457663250566)) (lf 13503584176538181550126) (lf 774704906874748956))) (node (node (node (lf 614411) (lf 119852807929867) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 1103490771766001706) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400518164) (lf 8191237165519779430438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 126455380754476) (lf 10134659219) (lf 10134659219)) (node (lf 16577405079) (lf 7010438364923710062604) (lf 16577405079) (lf 16577405079)) (node (lf 6510321693) (lf 8560262136579375169606) (lf 6510321693) (lf 6510321693)) (lf 3260711)) (node (node (lf 18143888236565) (lf 1117009263874195540) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7305658332095684329492) (lf 35738356162593) (lf 35738356162593)) (lf 1859779) (lf 3539291)) (node (node (lf 12953329809) (lf 1103472078725873686) (lf 12953329809) (lf 12953329809)) (node (lf 99135754527527676485877828) (lf 7231871362397781671968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15973810384) (lf 1116978477548142603)))) (node (node (node (node (lf 286739) (lf 119852807651339) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 1103496268250480666) (lf 3557138469) (lf 3557138469)) (node (lf 12249124504285802430476) (lf 7305658340891777351716) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1859795)) (node (node (lf 385035) (lf 1117015862219309152) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1103490773108179006) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 7305793455477668479024) (lf 53332287348821) (lf 53332287348821)) (lf 3383707)) (node (node (lf 14295408773) (lf 1008908577555415098) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909018) (lf 828752500785184780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 105785658228184424664121374) (lf 3506491)) (node (node (lf 6936696433977169445004) (lf 123159932829786) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 8191327227616722354196) (lf 13356277955) (lf 13356277955)) (lf 135805726941351) (lf 3424627))) (node (node (node (lf 1597587) (lf 105562176667712) (lf 1597587) (lf 1597587)) (node (lf 1333122667527847972) (lf 1103473179177041956) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893198023) (lf 1044936279626416164) (lf 13893198023) (lf 13893198023)) (lf 17114800375)) (node (node (lf 1433759) (lf 1008892084880998428) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1103496271471706186) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 972886383511928902) (lf 16711950553) (lf 16711950553)) (lf 3326223)) (node (node (lf 12416458901) (lf 981890277923536960) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 882806691430170636) (lf 12685107373) (lf 12685107373)) (lf 1843297) (lf 3342663)) (node (node (lf 6375858207) (lf 1103472078054785036) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 7969786155846221561878) (lf 116561454579844) (lf 116561454579844)) (lf 16040681643) (lf 3441021))) (node (node (node (lf 13221666949) (lf 116554004594699) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 134702523793446) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151123) (lf 855785095410728998) (lf 5839151123) (lf 5839151123)) (lf 1007707)) (node (node (lf 11879456909) (lf 7822284272944942678060) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 6493920523659648335884) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 8191246189211708604484) (lf 120410684874907) (lf 120410684874907)) (lf 3391773)) (node (node (lf 102815008792731) (lf 1008926169741606984) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 7674755338759085572108) (lf 12953575583) (lf 12953575583)) (lf 123709890896033) (lf 3473749)) (node (node (lf 87046201075363972919820304) (lf 1103475377126588436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899528773) (lf 7305676349792728727578) (lf 4899528773) (lf 4899528773)) (lf 1958063) (lf 864776894657298443))) (node (node (node (lf 1663115) (lf 123154631229526) (lf 1663115) (lf 1663115)) (node (lf 103915728511117) (lf 1103512761998884906) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 7969930279830390702118) (lf 119311307415701) (lf 119311307415701)) (lf 140204310388927)) (node (node (lf 10403111059) (lf 12885426228) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 8191029985643268849676) (lf 12819161239) (lf 12819161239)) (node (lf 15101305051) (lf 8560289168072744091736) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 10477894764999764770828) (lf 9150593983432754987092) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926222913568) (lf 7305703368091958116372) (lf 175926222913568) (lf 175926222913568)) (lf 61029942616103) (lf 3375457)) (node (node (lf 8265006124671624773776) (lf 134702523662358) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698537163) (lf 828755800662294560) (lf 14698537163) (lf 14698537163)) (lf 1007735) (lf 864785690750451723)))) (node (node (node (node (lf 1138821) (lf 864793387331960843) (lf 1138821) (lf 1138821)) (node (lf 11074289796) (lf 1103473178908606496) (lf 11074289796) (lf 11074289796)) (node (lf 6376005711) (lf 8560036937906308562980) (lf 6376005711) (lf 6376005711)) (lf 991349)) (node (node (lf 9961593105864873607178) (lf 15436177510) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 12819243183) (lf 1103490773510832196) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 7674737344151785357360) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 1252047977422446610) (lf 116560715481146) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105016045559963) (lf 7231871351402665394188) (lf 105016045559963) (lf 105016045559963)) (lf 140202833862875) (lf 3309887)) (node (node (lf 8117414155484147122316) (lf 126458870415456) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 7305631311597431685142) (lf 13624729795) (lf 13624729795)) (lf 8781695141208057757862) (lf 3375481))) (node (node (node (lf 106501) (lf 12885426187) (lf 106501) (lf 106501)) (node (lf 10994520702001000833034) (lf 1103486373316771876) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040714439) (lf 7969885242734605287460) (lf 16040714439) (lf 16040714439)) (lf 2089207)) (node (node (lf 1187857) (lf 981870486714236956) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1103503968455868496) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357961290) (lf 936859785516154954) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162391)) (node (node (lf 101165808402580) (lf 136352327729216) (lf 101165808402580) (lf 101165808402580)) (node (lf 12684992669) (lf 7453340366678639755276) (lf 12684992669) (lf 12684992669)) (lf 53332555735073) (lf 3195211)) (node (node (lf 14966595743) (lf 1103490769752735756) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 7305793441184017317910) (lf 56630687899719) (lf 56630687899719)) (lf 15973564586) (lf 3359103))) (node (node (node (lf 1630343) (lf 1008922873824018516) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 1103492970520854566) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569923) (lf 936849888703545382) (lf 14698569923) (lf 14698569923)) (lf 893021)) (node (node (lf 14027202705) (lf 94563771940908) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461588500) (lf 7305577262904345001996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 990912328639266970) (lf 8781587035567761784900) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178785)) (node (node (lf 120409073885339) (lf 1117015860944044104) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 7231817312605183361044) (lf 12819325103) (lf 12819325103)) (lf 1013431976714698912) (lf 3424599)) (node (node (lf 123705863954589) (lf 1103490770289606676) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973286983) (lf 8781415875692177211418) (lf 5973286983) (lf 5973286983)) (lf 17114718439) (lf 85770967367708))) (node (node (node (lf 95118293082253) (lf 136347495612427) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123788) (lf 1103503966308384816) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 8560289140584953397286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204243271870)) (node (node (lf 14161240211) (lf 14227767348) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270054) (lf 6272586616372495335436) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15101304989) (lf 3326251)) (node (node (lf 10478164982626875768844) (lf 1008926169741606998) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557171377) (lf 936849887495585812) (lf 106115557171377) (lf 106115557171377)) (lf 61029808136231) (lf 3514795)) (node (node (lf 2886000675) (lf 1103496267982045206) (lf 2886000675) (lf 2886000675)) (node (lf 7315529803) (lf 882806692772347936) (lf 7315529803) (lf 7315529803)) (lf 1007699) (lf 1008900883591462956)))) (node (node (node (node (lf 1138823) (lf 981886979388424203) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 1103486373048336416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 7305703376888051138596) (lf 7449731147) (lf 7449731147)) (lf 2007253)) (node (node (lf 1433745) (lf 1144050653250650123) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1103503967650562116) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 8191327243009885143088) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 1237139) (lf 119859250413626) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 828755799320117260) (lf 105015911211163) (lf 105015911211163)) (lf 140202699612367) (lf 3440961)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 828753600967917590) (lf 15235375299) (lf 15235375299)) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 1409392645) (lf 119852807815179) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 1103496268921569316) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502259728) (lf 8560262117887677497380) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1693419988264583272)) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1103509466953613406) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 1044953873154637912) (lf 122610379350219) (lf 122610379350219)) (lf 3293463)) (node (node (lf 118759605141654) (lf 14227767368) (lf 118759605141654) (lf 118759605141654)) (node (lf 69823350956091) (lf 8191237151226128269324) (lf 69823350956091) (lf 69823350956091)) (lf 12986944728738600452128) (lf 3178833)) (node (node (lf 12819095703) (lf 999876090942701580) (lf 12819095703) (lf 12819095703)) (node (lf 12027736550504854511682) (lf 8560262110191096102934) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1957999) (lf 3506559))) (node (node (node (lf 1138699) (lf 1117009263874179083) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 1103509463195516966) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 1071957877524906022) (lf 48933972254741) (lf 48933972254741)) (lf 1810621)) (node (node (lf 1812111379) (lf 981879282807259180) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 8191020978444014092300) (lf 12819308711) (lf 12819308711)) (node (lf 761947) (lf 7969930297422576746566) (lf 761947) (lf 761947)) (lf 3326241)) (node (node (lf 8043492070650799079562) (lf 17046683720) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 828752501322055700) (lf 17114325167) (lf 17114325167)) (lf 6913024035) (lf 3359067)) (node (node (lf 15100813469) (lf 1103509461987557396) (lf 15100813469) (lf 15100813469)) (node (lf 7047028805) (lf 7305649331493499338784) (lf 7047028805) (lf 7047028805)) (lf 16040927441) (lf 1008892084880637963))) (node (node (node (lf 774698310208405636) (lf 14630469643) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 134703329247300) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 7674737340853250474026) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 46732801122323) (lf 14630469684) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989973884518550) (lf 7305604284502109274124) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 53332690034775) (lf 3391797)) (node (node (lf 103914386186389) (lf 15033172054) (lf 103914386186389) (lf 103914386186389)) (node (lf 869299194305118384) (lf 8191237155624174780436) (lf 869299194305118384) (lf 869299194305118384)) (lf 135805726957799) (lf 3244399)) (node (node (lf 15235063971) (lf 1103512760656707606) (lf 15235063971) (lf 15235063971)) (node (lf 7315529797) (lf 7674728328156437577760) (lf 7315529797) (lf 7315529797)) (lf 111830139851395718072385586) (lf 1116987274648551468))))) (node (node (node (node (node (lf 155659) (lf 4832264203) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 134702523695130) (lf 15235113123) (lf 15235113123)) (node (lf 12249052440094292082700) (lf 6494001601647080685604) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 2023651)) (node (node (lf 385041) (lf 1035951068658057312) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 134705745166440) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 891813893100847152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 14295408787) (lf 17046683700) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8781343810401557757964) (lf 1531963) (lf 1531963)) (lf 69825364451415) (lf 3391803)) (node (node (lf 121506840682637) (lf 16643981398) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 8560181044298291658772) (lf 1597507) (lf 1597507)) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 1335435) (lf 1144016568389681163) (lf 1335435) (lf 1335435)) (node (lf 401445) (lf 1103503965234642976) (lf 401445) (lf 401445)) (node (lf 14027448519) (lf 891813892295540772) (lf 14027448519) (lf 14027448519)) (lf 8523800679)) (node (node (lf 1302663) (lf 8264979100320919928860) (lf 1302663) (lf 1302663)) (node (lf 3288719405) (lf 1103503967784779846) (lf 3288719405) (lf 3288719405)) (node (lf 136904298930389) (lf 1044942878038360132) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 12416458903) (lf 954868679890862144) (lf 12416458903) (lf 12416458903)) (node (lf 846779546229620890) (lf 8781415867995595816972) (lf 846779546229620890) (lf 846779546229620890)) (lf 9371954918371161129118) (lf 3227975)) (node (node (lf 6375596059) (lf 1103464381473275916) (lf 6375596059) (lf 6375596059)) (node (lf 14228693186) (lf 7305676347593705472022) (lf 14228693186) (lf 14228693186)) (lf 16644907238) (lf 3375485))) (node (node (node (lf 11074117765) (lf 126452897726536) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1103475378334548006) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 7674638259462424887334) (lf 5839167571) (lf 5839167571)) (lf 1121531563521933496)) (node (node (lf 5436088337) (lf 11543150636) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 6051198665889813790732) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 7453376426261984362564) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 126450683002952) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 8191246158425383026700) (lf 12953575611) (lf 12953575611)) (lf 123710025179297) (lf 3375445)) (node (node (lf 53330676293661) (lf 1103469879568367636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 6272640667264605274138) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1958119) (lf 774704900767711243))) (node (node (node (lf 1155211) (lf 119856096297046) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1103496269324222506) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 7674737338654227218470) (lf 119311307530437) (lf 119311307530437)) (lf 14093884496544902529086)) (node (node (lf 10403094675) (lf 136350985551916) (lf 10403094675) (lf 10403094675)) (node (lf 12819259559) (lf 7231799293808627335180) (lf 12819259559) (lf 12819259559)) (node (lf 761941) (lf 8560289158177139441734) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 18143888236557) (lf 1144030862041071700) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 7674593213570546450452) (lf 175926223028272) (lf 175926223028272)) (lf 1859747) (lf 3277151)) (node (node (lf 15100813457) (lf 1103473178237517846) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7305658338692754096160) (lf 1663051) (lf 1663051)) (lf 15973810352) (lf 1144000075715018763)))) (node (node (node (node (lf 548883) (lf 425995) (lf 548883) (lf 548883)) (node (lf 3557072901) (lf 1103500666297057306) (lf 3557072901) (lf 3557072901)) (node (lf 1695823) (lf 7674593222366639472676) (lf 1695823) (lf 1695823)) (lf 1859763)) (node (node (lf 385055) (lf 1144037459110920203) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 1103496270666399806) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 7674728336952530599984) (lf 48934106603593) (lf 48934106603593)) (lf 3178761)) (node (node (lf 117108525670533) (lf 12482838586) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 7305649320498383061004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 105785658228184424395685918) (lf 3522875)) (node (node (lf 8117288054694580748428) (lf 126458467762266) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 8560262109091584475156) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 3506547))) (node (node (node (lf 1597603) (lf 105558888153099) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1103475378200330276) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 7305793448880598712356) (lf 14966972619) (lf 14966972619)) (lf 16712130791)) (node (node (lf 1695903) (lf 10469572636) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 1103509465611436106) (lf 11879702701) (lf 11879702701)) (node (lf 136354476007636) (lf 999907981276201030) (lf 136354476007636) (lf 136354476007636)) (lf 3178773)) (node (node (lf 14563942549) (lf 12885606464) (lf 14563942549) (lf 14563942549)) (node (lf 12685107357) (lf 909828289194442764) (lf 12685107357) (lf 12685107357)) (lf 53332690018385) (lf 3408201)) (node (node (lf 10805829787) (lf 1103473177566429196) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 8191147084731138834454) (lf 116561454579844) (lf 116561454579844)) (lf 15235375275) (lf 3473789))) (node (node (node (lf 13221798021) (lf 116557561380948) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 101166210834470) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 882806693175001126) (lf 14698586323) (lf 14698586323)) (lf 1007675)) (node (node (lf 14026940557) (lf 864785692227010604) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 828743704692031500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867210) (lf 8560181070686570725444) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440925)) (node (node (lf 120407194837147) (lf 14630469704) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 8191264172823892541452) (lf 17114341567) (lf 17114341567)) (lf 123709622460577) (lf 3490133)) (node (node (lf 10625756967207516225552) (lf 134702523645972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 7453250302382673575962) (lf 48933703852103) (lf 48933703852103)) (lf 17114718439) (lf 85766739034123))) (node (node (node (lf 1155085) (lf 704523) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 1103489672657010736) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 8560226090190170095654) (lf 121510330671253) (lf 121510330671253)) (lf 140204310257855)) (node (node (lf 12013723795) (lf 123151745351732) (lf 12013723795) (lf 12013723795)) (node (lf 16577454247) (lf 8781325796003048243212) (lf 16577454247) (lf 16577454247)) (lf 14832853205) (lf 3244331)) (node (node (lf 10478164982626875818004) (lf 126458065109076) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691421857) (lf 7969786154746709934100) (lf 106115691421857) (lf 106115691421857)) (lf 57731273252903) (lf 3408225)) (node (node (lf 1335331) (lf 1103486372377247766) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 7305676353091263610912) (lf 14698504387) (lf 14698504387)) (lf 974947) (lf 954857684640038923)))) (node (node (node (node (lf 1204357) (lf 102259413696523) (lf 1204357) (lf 1204357)) (node (lf 11544076420) (lf 1103475377931894816) (lf 11544076420) (lf 11544076420)) (node (lf 7449747535) (lf 828755800930730020) (lf 7449747535) (lf 7449747535)) (lf 958549)) (node (node (lf 1187979) (lf 16643981323) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1103492972534120516) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 7969885249331675054128) (lf 66526426882121) (lf 66526426882121)) (lf 3326217)) (node (node (lf 152837887868951) (lf 981886979388653626) (lf 152837887868951) (lf 152837887868951)) (node (lf 103916399583387) (lf 7305658327697637818380) (lf 103916399583387) (lf 103916399583387)) (lf 123710025195679) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 136354475212896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 8560009908611962896406) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266164902) (lf 3408249))) (node (node (node (lf 172037) (lf 1116998269764829248) (lf 172037) (lf 172037)) (node (lf 10994520702000933650442) (lf 1103489671851704356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040845519) (lf 8560181053094384680996) (lf 16040845519) (lf 16040845519)) (lf 2023655)) (node (node (lf 139277) (lf 10469687324) (lf 139277) (lf 139277)) (node (lf 11879686289) (lf 1103509466014089296) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 972891881070067792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211543)) (node (node (lf 118757994446996) (lf 139650862661696) (lf 118757994446996) (lf 118757994446996)) (node (lf 864795044787617948) (lf 8191210129628363997196) (lf 864795044787617948) (lf 864795044787617948)) (lf 53332287299617) (lf 3342667)) (node (node (lf 10671579287) (lf 1103492968776024076) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512367419458) (lf 7674737329858134196246) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 15168258218) (lf 3383707))) (node (node (node (lf 598021) (lf 1008922874092453972) (lf 598021) (lf 598021)) (node (lf 11068532859376786292772) (lf 1103496269055787046) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 972878685722574886) (lf 14698569875) (lf 14698569875)) (lf 1711434936395595868)) (node (node (lf 936845490254913676) (lf 11543314476) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819308723) (lf 7453151215494289850380) (lf 12819308723) (lf 12819308723)) (node (lf 1810525) (lf 8191327254005001420868) (lf 1810525) (lf 1810525)) (lf 3211553)) (node (node (lf 120409073901723) (lf 1144037459110920264) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 7305604288900155785236) (lf 12819325087) (lf 12819325087)) (lf 1013431976446263456) (lf 3490135)) (node (node (lf 12953329823) (lf 1103496267847827476) (lf 12953329823) (lf 12953329823)) (node (lf 7047028807) (lf 909828290133966874) (lf 7047028807) (lf 7047028807)) (lf 16040911055) (lf 85767678558219))) (node (node (node (lf 95118293049477) (lf 136348770959446) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 1103509463866605616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 909828291207708714) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204243140798)) (node (node (lf 7748434236364146507923) (lf 1144030862041055284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974287270038) (lf 828747003226963980) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14832803997) (lf 3391789)) (node (node (lf 88521223397525) (lf 14630469718) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557171361) (lf 7305793440084505690132) (lf 106115557171361) (lf 106115557171361)) (lf 131407277777123) (lf 3539297)) (node (node (lf 11208532131) (lf 1103500666028621846) (lf 11208532131) (lf 11208532131)) (node (lf 5436432397) (lf 891813892027105312) (lf 5436432397) (lf 5436432397)) (lf 1007667) (lf 1008900880973791243)))) (node (node (node (node (lf 1204359) (lf 981886982677020730) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1103489671583268896) (lf 3288653861) (lf 3288653861)) (node (lf 6375989319) (lf 7674638258362913259556) (lf 6375989319) (lf 6375989319)) (lf 2023543)) (node (node (lf 1695889) (lf 94568469331996) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1103509465208782916) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 891820490707484740) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 1302679) (lf 123157785346106) (lf 1302679) (lf 1302679)) (node (lf 102816351084699) (lf 7010528436916257636364) (lf 102816351084699) (lf 102816351084699)) (lf 140202699612319) (lf 3506497)) (node (node (lf 4228128799) (lf 139654620758136) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 7305658333195195957270) (lf 1613893) (lf 1613893)) (lf 8121032807) (lf 3506553))) (node (node (node (lf 4630618117) (lf 123151745351691) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 1103500666968145956) (lf 12550791339) (lf 12550791339)) (node (lf 15101206735) (lf 8560289139485441769508) (lf 15101206735) (lf 15101206735)) (lf 1693419988264583256)) (node (node (lf 270353) (lf 9150593952646429409308) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 1103512766159634536) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350171) (lf 1044957171689521246) (lf 122610379350171) (lf 122610379350171)) (lf 3326231)) (node (node (lf 118759605141652) (lf 1117009263874179144) (lf 118759605141652) (lf 118759605141652)) (node (lf 69823350956079) (lf 8560172032700990390284) (lf 69823350956079) (lf 69823350956079)) (lf 12986944728738332016672) (lf 3244369)) (node (node (lf 14966579351) (lf 1103503963892465676) (lf 14966579351) (lf 14966579351)) (node (lf 113263053914246) (lf 8560289131788860375062) (lf 113263053914246) (lf 113263053914246)) (lf 1648378493358686254) (lf 3539327))) (node (node (node (lf 106507) (lf 1117009265149542484) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1103512761730449446) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 7305793449980110340134) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16376365244)) (node (node (lf 3422724115) (lf 11543429164) (lf 3422724115) (lf 3422724115)) (node (lf 12819308695) (lf 8559955859918876213260) (lf 12819308695) (lf 12819308695)) (node (lf 6241869853) (lf 8560226107782356140102) (lf 6241869853) (lf 6241869853)) (lf 3162407)) (node (node (lf 8043618171440365453450) (lf 981901273039814740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325151) (lf 7674584206371291693076) (lf 17114325151) (lf 17114325151)) (lf 1594330349826490402) (lf 3391835)) (node (node (lf 106113677893777) (lf 1103512760522489876) (lf 106113677893777) (lf 106113677893777)) (node (lf 5973352521) (lf 7674584212968361459744) (lf 5973352521) (lf 5973352521)) (lf 16040927409) (lf 10469212171))) (node (node (node (lf 774704907479523466) (lf 14630871130) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 134703463465030) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 8560181056392919564330) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 46732801187861) (lf 1117012562409111604) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 7453178237092054122508) (lf 1581241) (lf 1581241)) (lf 69825498701915) (lf 3424565)) (node (node (lf 103914386186381) (lf 1035951066443415638) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 8560172037099036901396) (lf 869299194305118368) (lf 869299194305118368)) (lf 131407277777095) (lf 3260783)) (node (node (lf 11476983971) (lf 1103469879971020826) (lf 11476983971) (lf 11476983971)) (node (lf 5436383245) (lf 8560172043696106668064) (lf 5436383245) (lf 5436383245)) (lf 2023669) (lf 1116987273641295883))))))
set_option maxRecDepth 524288 in
private def p28368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19346ef46698c9619a269cc06b1a71341602a8d0487e301b41f8408180ce020210ec0530439090e035824299f701ac67d44738c3a11ca03cc06700f101fe033807e88ef187423b44718c3a11c223ac61d08e9191e30d86468c93186c324415d80d205720adc06902b5057e034815e878701541e143c580aa0f1268dc3951a3538fe1518db89bc3018406e8165028937362b28030831f0cc4138418d831e19740c64d15834a34546e681c89a2b06946f047138a923452284c38d075514162828d9b0232142435e87150689141628385050e260d121e3c055078d38f62a38e3b836a14a2378c5c90cf11b1e37886c68e2b1da438a47378e2e1cda360c7a30d8138e606d81129c6f01a40dd8e269c6b039c0184e33836202ca718c02f075d38be0fb82149c5b047407b4e2b8136027c29546a98dda08da04ac6a9012938a606a84270165389e06a8e25885202ca711c1db07091ae63c986b9022538861b281c89c3f018c6cd4e1d8e4a1a3a343c0650d0e381a70dc0530b0e0f1270ccdcd039d385e1c583e89c2b03547084e138e7a10f239ac7a50e693846035829101651c9e15b80b28d4f013c1d545118cc61442351c0950d461a9c3d187930d1e1c9c707c05b000a0eda686cd0d0879383602982930165382e0d2806101c6366a355c0950d5638263b487830b85381e208838b1c0b0f4c1dc4e03819e09e2700c00500b51ab635680949a1714cc6854dff8d460252389c71301291e2e3d5878b0bf937f6296843c9bf70e346fcc46d075137de15a83809beb14b42214df380760f7402d4df18a6610f26f7c6630b851c4e35487810e25363e04a8d8f039d37b612282ba9bd7367436246f38ed21bca396c7170e5937a61338de783f20842352c6a50129365e18480951b2e0512685c095087a342c3514101806e02fc0b2805b0d6204026f2c0cd0575378e05b807300b61a4c34e4de181c6044a118c3090461377e26c844b09fa12da6eec4fd1331376e0dc8dd9852a0d826ebc0630461370630a8dc09bab0aac1b64dd3867a0d9a6e8c7b90e0f1eac3834dcf817e06740e481131b9b367436c46f18f021bc21dfc055084e0e341df46a18de61da43504dcb819a09ac15d4dad80ce03341358dac9b931e6438e4dc78c7a371632b87970f561ea2374c7870dd11a2e345874e9b871dc429d4dc18c4218f26dfc7b90ebf1eac3af47998f361e626dec6ab01291d263d587489acf186415f82d08e0b359c38246698c5214043344dbb857e0b3a3dac7b70f6a35e2358c6b10f4a1a426dcc42b016536de21b85269b2b08cc376c0951b2a1bb2375c7a30dd536d60fa857504311b8e3c986e29b671b64349c7930d25366e04a8d9b023136c63db87049b5f18641678d770c7901f6033807c8d371e9434d4cfd8bfa195c67e87888d1b1a343344dad808e01e26d5c7a50dd9078e0f183848d0f1cb404a86870d5936a635380949b4f1e4c3934da58716120c1de4da380da368621280b29b3f366c04a46818d0202526cec7930d71366e35c87930d4d1a0634086a88d6b1e8c35a4d89812a362434746bb8f021b1a340c6810d76044a03dc06700f536660d181128dbf1e8c36f46c38f4a1b0a392c7a30e49365e3618d958f4a1a926c9c37306c1364636a81ca9b1f362436a4d8d81360aea372c6bb0f021b926c5c6b50f461a3a373c6d70d071e9435842178d061b9a109c2130032085a0b0c06901da05826c4c7a30d45361e02a838d0785361600d802f04211a363da868d0f4f1e9c32b4d8380d2058267ac62119e9360605783609ab3173c33a42039ab21c12100c2010406184a6bfc62d1ad712ac6b5468b8d161e7a6aac4e31aa935f630e865e9af7050c0b74d798c42356a6a4cd490e0935de3cb86fd8f561bf2344c7990d121c741b34d75854a0d9a6b9c62b076a12126b8c4390bd135be318861b060619226b0c6570a7a35843d44d6d8c6235ae30d83010c9135a668e80309acf1a3438c4d658a72358e3a48d618f561dba6afc1c706d1357608581909ab7192c33446ff8dfe0da4344871c9ab31edc37d4d5785a2347e32b8d1f0dfd18fe30a863e9aab10ec29c478d8f1a17f26a9c6cf0e971e6c3a5475d8eba1edc3654d518c5a19d26a7c7630eea1c323a3c7471a9b1edc3ae4d4b8eba35263db87949a8f034415d4d458bfa1d843cd878c9a8712143a387538f6e1d4a6a0c6cf1a7f1e6c37f4d3d87020ac615c82b1016534ee199865e9a730a6c1214d378a721dc63cc879b0ee134d630b848f088e117a699c017005a0ea2698c1fb03f20c9a697c349064534261ca8d089a5b0cb41934d2b8136027c2914d29886606fc29147118f461c42693c3310cbd349602a83be9a471ca4690c7810d7515e62bc85830c25029605280ab0061347e3cd87ac9a3b07ec0fe86129a37015421683be9a3318b42904d17886e02ca68ac4291a2706d42914d118c3618b43244d0f815a07b2686c7251a171e8c39e4d0980da10b41f8454d8a9a197a683c5430cbd1496036838f1a0d0f0602a838d0781148629280af0a41341e21283f09a0b109c1df4d038cae0d9c3d487ab0e35340619a865e99ff12d432b875d19fb1edc3d34cfb83fe090a67cc2570df3195c37c87870f5d33de26c84b699eb18f43338cf38f2a33c63db87b488a71144229803099df136432684fd089612d231dc6150c75) (ReplayFast.packedGroup 6 0x1e527b2c3f707e62b4a75ecebd076d36fe6df84b69ec7034c0658ad88d4307d403986a11bad3d863b187a89ca7010c7294f5f80d60a6c0594f5d8a4a2b5a358c3db08ba1ac402d4f5b81b6038c56146b18d62040a6f5c0f31b0505160d181451bd604527acc04f04293d5e02780309eab09f40f8824704653d4e210856b07713ce62168f389b3f06746cf81169ea30ce411783209e9f34fc38e4f4d868e0b141904f4b99e6356a7a4c3f30a713b5e19c8ed69e6f07a42798f369e8f111c24684609e83111c7a04f458a0219a429d8f438ec61ef27a0c48d0cd211843a587ba9e7f13cc2384f3d81ce056a79dc44f08e1129e2538f2c9e730e541e34f378ab2154c1c28e7d06fd0ec630d8d00874f0e9c00d83b09e6b013c1d84f338e761ea2798c4ff1e5f136429d4f2d89de113c2394f2b889e11d2794c33d061d3c9e28084950a753c963848d3f1acd3c8e11e8d2c9e2b124478a84609e430cbc32f4f1f8c0a197a78cc4f11e313c7636887a89e371d24280876f0a713c660aa84d09e2f13fc25c4f158e763c4e3cf863e9e231d2c2304f0f8bf60c42786c6210c7d3c2e14d83609db7139476d4f09889e133a393c2af0e4d3c1e76985e89e0b0cb432f4ed189b63b42781c5d30ba202cc0ea84410aa93c062e980b29dff172433941e19b920da20eac1e103aa02ca77ec4a90aa13bee08584729df303fc0b94ef786720da277acdb10d953bce30085b29de308f42d94eef8d9e1b4c3cc8eed8cae17b431f4eeb8f4e0afc6d883109dd3371431d4ee7847a0c82772c3491dc13b8e15a85e89dc3172433a4edf857e0c4276ecdc50c7d19be33783229db7018402f8ed9838e05c276bc1c306fd3b563cc863e9da710a422080b29da3112425d4ecf80ce032c0594ecd809201ea1a2c30906893b2e02582149d17034c7454e25836a034c7124d2389061e9469181188d3300f405c8ec90f261ad434c4ec982d601ca763c28106ca0d0a762c5610b613b0e14083651b7a1c541a14ec189ea065a75fc03b079a0ee475ece1d00b532466488c9707b63232648c3cd07aa324275dcb510aea2d0275cc01700f53ade0db80ed02b539ce0398e7303953ad60d481129bff0a140fa8dfe9d67012403e4dcd8ace3732758c4b10a453abe21485289d5b09b432f4eab89ee197a754c6350ce50e661cc83970c25365e03182871b2d1aa6031828706121aa2753c6e502250de61bc865e9d4b1dec3b084b49d470a54068837305753a8669882149d3f13f40e54e9d882a1dca1bac3750cbd3a6e1ef805b1d331a5c3a2843c9d2f011403e4e958bb619ca6c8c6b51b213a4e2e485b49d230d841978e809c6701447194e8f851236a2746c0b108853a2e2a481ec9d13105c6ca4e87802601ea742c04500f539ee06680471cf53a0e18481a502893a0616283269cff0cd413b4e7d852a07047134e7b84d601f268bc1c11a2d39e62b085b69cef0e241db4e758b9602ca71fc1bd00a238fa739c69b0dad39c617882e90c2539be21983c69a2f0a8c68b4e6d88660f12341c683020539ae1c68e6988663492733c6c1028d37c634986b31b3a37c402d4e65857e0c2a6fdc04d1bf5398e29b81ca9cc315fc1e34e5f884e110a137c26f0cbd39761c68d249cb700bc1d54e598c36197a72bc483023139563b98d909ca711740814e5182c60442727c1151bd6051a726c0210421392e023807a9c930e241dc4e47884e0f1a722c18300f5390e065807c9c7310a42214e29819e110a3bcc74f0ef11ae6071819b0d721a7270bc0cf00f9382e1c683ac9c0b01140404dff80e61a841194df18206123c08a4def8cae1c841b44de387260e443094da59b1636620c2c185030e197a67bc16300f533d63d487b78ec614e23d9c0d308850bce179860b05f514160d685048f63108c6f7468d8c961a32343c4190d0d08c603182308f5f10546f847ad80ca385a288c4230a211eae1458e0a8f4b106c6d2410181ba04023d1c05f1bc51e6e3258cf48f27067471c479180aa38a23c6c19d02291e1e2098e048f0b012c10844b98c9a12e225ac64d0969051603081448467018c119414780c2051a0a5c061029501ce02f8072829301840a442d38c320b4a168c61905a10b5630c82d488cb185c23244638c2e118a230c61708c10b3e30c82ce846f018c11b43e980ca0fa231ec6150c79199632586648617193c18544bb8c9a12ea25bc64d096d1e0e3268cf68623193c188430f8c9e0c3a186c64f0619190630a864088bf185c22f46678c96199a11ac06304691dee3cd878c8eab1e6c3aa47758f561e4239cc7ab0e711bde3d586f68d9b1eac366467f8f2619fa359c7930d651dce3d18dfe8cf71e8c33d47338f461dea391c7a30e651c8639187208e1f1c8c38747038e461c0a369c7230da51d8e3ba87728eaf1dd43b1474f8eea1d5a39dc7750e9d1b463ba86d08e631e1c39d47178f0e1cc2342c7b70d09157e38b855e8f031c5c3c2476b8e2e1daa3a2c7170e891da63b487828ecf1e043b3475b8f021d6a36dc7810db519f63d2867c8caf1ecc32b47a98f62195a3c8c7a90cad1e3e3d786568f131eb432b45fd8f2217f23bcc78f0bf91a163c485fc8abf1de42af40118d0a004233fc67f002119f633e80108cf719ec0084e418612069414383429b33038c6cc4de18336378270dc4271c3536ee30c8dba9bbf)) (q (ReplayFast.packedGroup 6 0x37e601180131bf20f341e9805500a604c4676d03716cf313c2f19032910f40f45b3859707a60f5c1ea9043110e40ec6765043876a21a281ec597207a410c02a80530262330481b8ca718a2178c80c503da08602ac04c8055208a332c1ec903ca087410c2cb50478be60b42822cb6705f6222424b8868a08702ac04c84430046004c1d4846d171a01540108ebf9d962d7e1108b5e971b01540298c6907be319a5afcc3507be30ca2cbc0550046004c5af859717020eac75f4b859f02197a2cbcb6716be165c02a805316ca16762f1822316d9165e02a8b850156029c5c383e31706151417d88890b3a165c4434b7d8a8a110a5afcb7d201a0f4c5af4b7d879a0f541e98b7d171a2de48208b8a971b01442a28549026d2df65c68b7d2083008c009903f89520ea281cc4cb1ff535be2ba828d1b52369c1de800f1b352d9e2968b6696eb1ca46d38d211b52001c08a4b6796ce35bc0988b748e6b1cd43704d6f9ade0f5481c8b67087640ee02980211d96405e80b8221044e31b42f18c48a02f304461c82230bc630826b7c2fb202e40e421d805500a6337463485e3192f088c64b4ced87aa35bc676503996ce2dd421d80ab0132015481c903b07c604c481ec44319b940ee17d901700aa04c4672503987aa0f5c5b38b75087602ac04c8131088633aa6b7c0ab014e165e6b785288b2b165c303859496cf10ec8068b5f96ce404c5af4b6780a608845b34b75887602ac04c903908862dd281cd039025e10ec055809920760bec80b4cbd997a0f8c1ea8cb0997b32b41eb8cbca073014481c813ca077110c65b503985f612bc2369038994f329c1ee83cd1961329e64f83d7194d40e602a843b201a40de6559035879a328a819c2231909403e60c900ea06301540298c51044a406c2f18cb0a05b11b42574e8781323a1a5e2d02d178a05a4585502d82d6059457e502b8c421992812c26d0575405e24f849310e535be3199016908f0cf46bc446788ce12ba17dc2fb1ade211c322884100aa008c00984ab205932fe3a4876f09c214ea423c303108e0bea65cc02300260eb25d9c32f2049211e323862f176632e4423902b00a632fc62c502f86620ad41c2502d87a60f641d68c9e9d7f01541e983d916ed33061e983d9193d32fe2b78cbe997718c41808646997301541e983e119cd3276223845e988f0e2475f4c0d80aa014c606822718890bee18182fa981f014c6078227188d2ece05580a7197120ee67685e319390bee17d8cc100a2015465d8caf17660f5423f883a998302ac0538649197318b4294489184321b9408c42fba052191417d80ab014e014c2948c5920520bec44880a7015614a432280551972177465785751981224681485a5112140a61819028a057015465750298c62191a813c7210f7d409627881550321408e27b83a8a043015402983d7044a319a80fc25f05754076278865ea02b0894607500f80a640546214c198446088460c42fb8c5a12ac181864705f6403a80bc05500a6173c2cb42fba02e18b432385a5202632a4448802300260eb417d8840995301541108c2685f715d402a805300a232a433882faa037015480cc223190d405e316864700a631542f18c43202640561138c08a027004c0108214a02318ac3bc8d72a01f19cc2ee8cb8a01b02ac805c0990885402626283f09f4b196c7d24e0f8d2a1ca41e98e0ea00f16b42d785909d8f067c763500589e2065a801c38907960eda052c0a5078d400621a83c69fff161c7c14ffd8ac216427fdc38f07e13fe631a867481770a0c05d8da89fef13246c14ff58966052a7f9c1a301c604627f8c1ab1b793fbe1ce86129fdb132c6844feb850a08627f4c2330dea1e042df4fb79f6e16fa0f0c1e10c813f9e19a81931d823f960738d829fc715842f985f11d8a16cc1f3822f096a353c1854f4d86563d327f0c05103d204da7efc053043a009c0594fdd896e1d763ae81709fb70cac32f4fd98b9e18cc3394fd78c4618ea228c45107553ec62f885f31f613f5627a85549fa718d41a786769fa306cc7af4fcf8c4218ea7a0c4e11e813a5e74b81908f1f16ec038840d8f1e1cc42064fcd89523cb27e5c049010139e6036806b1cf132a665483cd1965347e30c8d1e9f93313c1e68c509f8f12ac3244fc587e6313a6acc6331ab13d867b0853a9f8712b43244fc186663efe30e8eaa9f7b16f433344d389da134a7ddc2d10e061e8431f4fb989da197a7dbc7691b7922562cf88949a3f347c6dd4fb58f2e1bf46dd44d380da01a428a84d29f6711242304fab80da01a42778faa9f6311847d7c2d11f5b1c0c3a84fab889e13522bbc5770c253ea61988fa780ce005403580271f4b085413b4fa384ee3e8600a802704293e7e036806b1d253e463818f909aaf0afc6ab4f9d89fe12da7cdc1db06fd3e66033806909ea07740c94f119e221e227cbcf3308bd3e5632e83849f2717242f44f918f4218f27c7c29903fe08727c6cdf31f17362c0894f8985263e0a12ac6190dfa1dd412a82d49f0f081410386129f0b018c13e8dbc9f0707dc10e4f819c2e0cd403d4f7f81a20dec15d4f7d883a0e2c2ba83bc9ef715d41dd4f7980ca106c3b94f778456316a7bac0cd04c601f27b9c1b9063a056a7b8c6270ccd3dbe0688f6d836602ca7b5c0d11ed306d40594f67886a0f120fcc29104be07e412147b58f6a) (ReplayFast.packedGroup 6 0xf7c0b5824b00aa3a1c59c89b5168a12165af865e84970c5423780550132004c32e824b0ab212143fa816302ca2ba41ec87c500f62f12574c05516862ddc5ec47f584960c5432e85590aaa13ec1378333066a02a404c8ae88f8b0154011801316ee40fc59c4485862a1974125855509f6156423780f9014e008c00f801300de05ac137832f031a360c2658b8507b240fc02a83f7198d09be24584a9095a1f443ea87e3088e1894242874f1e25092e18a846f006e092c037816b0fea2e0421d805300aa319c58b822316fe09a464a424b862a1f14125846f01f20154137818d178a2d0c38bc43b0fb509be32e865b04de1c5c1ba8b48962f01540298c67161f0884619424b80aa014c5bb824b162e2c3c1118b2a961f014c02a8b170cba196c054809906ea0aec1108269161d1f1623780f900a204d2125c46f02d62ddc3fa8037014e015400f8b8108762e140ad832d062e1f141258c7c970b014c02a8c670152026419a833304460aec64a4b81833a02fc05480991ce61f6c122833315d30aec5bf87168feb11bc02a805117622edc574843b0fe92dde0538099003e004c0bf904500f11fd6054805500a200840b587db065e0cd412187f5174e092e124824b16ed0c5618a819d00a201540d08bb908de03e48068545026d0c560558099062a110a5bbc65d0cb601545bf8b7918392dae146828519012d26054809920491c5e666805517010c5623783150db21c5c5b580bf006e0154029805116922e7c52980db1be22ddc6344b4981f201441108b49026e2dde2a58b84969301540098021042a28e238bc46f087203e40288b491d822ddc09b848b095212b43e887d50fc618942d1863b0f3a1c5c1d283e4969311bc05f80370dae1a6c02a865b0cba2d24764824520622de45bf8ccd1703338c6064b7f802639325bcc0a901320dd415d4b4980aa014c58b8223044a2cac2f18b48862b14b423780bf0152029c04c8055003e072c0e7816302d60d8c5b58bc502b62ddc196831516660d9415d8b2a96ef029c0b1801f00aa11bc5b58bc502ba13b40b58055136a197a5b5c1631d0d2d9603181f50cf92d8e35986c48b3b008c00984f3075109be009802104de0842237c46f00aa014c5b1859d18a204c45b2459d96d60f745b1846f00aa2ddc5bc854b0b3a2dcc53f865f16fe007c00984a902212dfe0098021066a0844654459d80aa16740988b868b3b0154098859c96f302ac8058b7796d60f645b1846f00aa32ac0988b8096d72d8c821846f00aa327c0988b7696c711bc82183cd07a62dfc5b1813116fe0f4c1e6904300aa014c6764b6380a62de45b185e304462daa5bfc3d7079a410c2378055194e04c45bf4b8d815202641ba8ead05752e0e0bc807a96f741048064b6d8e060b525afc02300261e1623583a888df11bc011801f00261e1427a84f307522db40888b5e96df189431f4b6d803e004c088805507aa0f6c5bb4785a01a1e125afc05517060f345bd478580aa00845af87851d7e2e323c2c3d500a600841e98c6d1d96088461c446f8f0a11bc02a8b6d171a2dbc1ef8b8b844632525b7c055192e2e325b6c05307aa0f4c6368b698446326a237c46f16da1e145c7900d07aa2da45c5822316dd2da627d8053206e2da25b6c46f171e403427d805500a62db481b8b6496db11bc3c28b8f201a13ec02a8223206e2db2635c63d1aee0b425c7c78500a62e3c62b822319112e3e02a805307aa406c6284b8b89f640da3c2c78516be2e2c1eb83d50bc62e3a5c5cb5f00aa2e0c1f185e3170d2d7e02a8b5f17060f7c5c04b5f87aa0f4c5c5478588de00846358c730f0a014c5af859707aa0f4c80b4b5f80aa2d7c5c64c7380aa31cc27d80ab013204b42a984429933326466583e3199d32661ed83dd19c931ae02a865f207a31ac2f18c99154a0f6c54a4c99879a0f5c1ea8cd898d730f4622c3d3079a0f546684c3d954630d61ec8a948b2f0f542cb4887890621a22cbc3d307ae33aa237c597110e37e461a83d3079a0f542378c4518d60f4c1e683d508de30dc1eb8c3d0cbd31ce2f18cbc987b014c01087850bc6150e61e822118e511be2378cd70a863342635d049196d31162cb8df9186a0f540298021188a31247658221184131162cb8df9186a0f54029802104463b2c608c227182130de81e8a9a986b165c4438df900aa30d461b83db07be33248258caa986f01546568cdd07b2412c665478584d21e1261acdf900aa30dc2cb805318d200847658221186930de44385971bf232bc2a48051027a0f8c44385971bf232bc2a18c4500aa014c635822319320154554805318d602a404c82ff0576197c1348221186d31162cb8021188a3b2c666503b8446317a622c5e300aa014c0108c451d96338e1108c1c999b0a941118c0c995f01546718caf07b640ec666483b907633a2826c7b51b81412e2379049825a1562822c32d02b5410e011801307552e1604c8013170940f601180130c3a0eb281dd03708df008c009846f075140de0968552a06705541628322a05b136c7d94df9910e165c6fc83cd07b20e7c02a90330a8a40b2819c055026240da6fcc8870b2e01546fc8545026212a465c8cc1194530c60298c61044230c25fecbfb07a62ff2816c131195d37e62548df89927178c6494df9997204c465248878b2e40f444382fb00aa37e4098902d194d))) (q (q (ReplayFast.packedGroup 6 0xf4c8068ba1202608845cd437781560e84010846f0a0a0f3434e837700a240f44f8469d87ae15142a7805300a21a7435081a1177e2e942f18223175d1a8602880530d411a761eb854f00a2014c34e86a197222e5c2f1822317251a761e6869d013201440098f8120822b9a34ec0bf0cb600dc2a5852d00a2014c0b58e73048a2de45bf869d0446089c5cc469d879a01448208ba88a0b1414010468389b6112422f459d8e921dbc2a045978cca33cc31f450f8d121902285c5451d611216265815c86ef152c32f42fb8c3a186c25740ab81560ddc01083cd05f60e840998053090a2dec5f2448581560ddc01083d7079a0bec1d08133090a2dec2f18bfe890b0ddc17d8b7b015600841e682fb074204cc1118bf081570ddc01083d7079a11bc17d80ab0132142c1118443017e036c01180130a5a151425484850752067406d85971b3a1b640e5816b167e178c59444858a5a067405f80990026121428785978422324c66d4485a07a1212285c19d017e0ddc01083cd08de0bec06d8053201a1514254850b0b2e084452d848518c9165e29680bf0132004c287cd9d0db233dc0e5450b85f61514296819d08de036c010805319722c54632816b1b2208421bbc02107a60f3423782fb074204cc1bb850b0a1e165c2ce8b8d2026303a2cec3cd07a60ddc111901304422e3460f4597a026165c1e98053163608845884597879a0f4c1bb859d0b2e303a2cec3cd07a60ddc1108223183e165e5bc82450d31143e1e9805317d2404c1108bde8a1700841d082fb0a0a0f3409980550046004c285878517f9142e17d8b5f05f60e8401083cd07a60f5c669864509ae142c27b84ae8a170bec1d08021079a0f4c1eb8cd30c8a014c630819d017e122c2378099002601ec59d805f02d61f6c3f186410f3e1d8c29c841f0906088c6b78c8f0bbe3352282c4a9079a0f4c65c901318610dde81e8a9885f711bc1d0802101f2014c02883d5079a0f4c61b82fb06ee165c6368cd10b3a04dc5b480a900a6197c7bf8269202d0dde23780f900a204dc23780f905f63f842a481c30a5a00841ea83d701b60e8434181ab083e120c10883770f8620b435f876b0c82142c28787a10e420da41b6833f067a0304282468380420f5c1e983d500a631c4111883a85f700841d0868305f60dde241830310e50bee01086830d3a0f541e68c3708de0f4c1d080f900a20bec09b81c30a7e1ddc3908377201a334435c86a10cbd1ae60298c6d06f62da2350c0a70132008c009902303d90dde0e180a701320ddc41b81ed066a37543fe469d9112221c17d468381560264221802107a60f541e68cd108de03e405580a70d06120c67485231e5a32e2341c46f00420f5c1e9803707aa036c07c805110d2190409b879f03861d8c29f85410422138427286830d6d121605580990026110c7c0859d0cbd0e8601083d300a60e8462a8221202630aa1d0c021079a015402983a116ce329a1d0c3a10bc6404c80743a18156026402a8023002632f481f8442842306ac72b402180aa08440298c51002600841108215184d08468218210862b14942d8421184220c5402a8053026632441d0822318d10e8602a805307b640ea1a1c34307b20f7466f434399920f84667431580aa008c009831502660eac64c43158bc604cc02a802300260eac137c26f07be0f6c664426f99960f6466e424b87ba2a52108c46f00aa014c1088bf717ce092c5f9826f062a09ac1a143158132004c03e426f80aa014c5f38037161602dc13783150d3a01cc1228b7f068708845ee431584de01540288b9501b6014c5f380370d66040c112845b180a32e42f18bfb07b23002137c055161601445ca80db00a62f9c01b80a9014e026400f8163178a056c183831517f206a41458eb50d7a088438a8bdd06860d8c15d824504be09bc5f74315803e029c0ad83070152026402a83711ee62fbc6f6826f80a601545f381f5050a017c01180131bae1bbc33f83a107562fea125c21100aa014c1118be6842301540298051062a1f14108824b033a2e7c1118baa8497015402987f508de02fc01b805500a601441ec843b03961b64359826f04462e7c1258c5e84df01540288c8d1756092e65c80db08b6040a108c21108760f6413787c5049611bc05f8485033a072c244c4890db1121602a80510046004c4f98bb52046197a108c26f0f8a092c18a846f00aa01445db80db04220d8c6e7421180aa1a845ec80550422408466f421180a601546338aa3014e007c2ef865f19c213c41468d83060e0842137c7c504960c5423780bf01f201540288135026e12141378bb717b21a841b183711a2a3312350c03700a201545db805318ce02fc0548099044230cc15d826b048a2d0c35c8072891336743c9426f891611bc05f83e10e2e14b425484ad04de1f443ea87e30342111c31281cb0c761b643ca8d9d0ea61e4c24444858f8211bc05f86a107b20f842428a8d0e2e14b413781a1082a3952242c05500a6294c2428c5e951b007c02a828b050a2a347b98b6b0bbe31fa546c055151a121466146a1803e029c0ad830700aa014c633821105160a146628f7318f9084602a805318ce02fc01b8013004208846198211048a09ac12f8b430d4231f23e2c31508de0154029816302d61f146338b4315d236b45874ae980aa014c3facb8b18cd1f16237816307b2) (ReplayFast.packedGroup 6 0x19a463287ba9fbb0f9c25a4faf8cd2261a7cec6f70e351e0e2e78fd90bce39f42f246479a9a1e0a317c62f0b4a191a7cbcedd0df5379e2258de7096d3e0619c8f7b8c52112c2838dbf1ab53dbe0a081909ec30c147cd4ed98b363b627a3c62f0b4a3b62799c6270d193c6e7a782d09e2f354421b8b9a9bcf379c2434f15885e148a789c4fb1dee2e6a777c399078d3bb605784429dbb353425b449989323c6c69a4d65874a10ec24c8d650d053b6618186469dab3b6426a4eb18c4e251a721c02b005e1162718c09f0a512efe3ba87b90cc926061d28d3492db13ec33b474d8e621d3231fcd370c7d1e0e2248782832b0644721819492cb0064718493b89c624ea4b0ceb10e060b3c2fb85f31db9250e2248f9c927f0aac1b3401d80d2007476a49399286252449c893e92ab136c5df494392c2250c4aa496192c225b424b893a92ab25542478980927f2594249893e9dd718543ba4ee9885e10c46614ed9885e14a25c7c615171d3b56191832500d60b32764c06900d60c92166c2cb059a00c275fc34906fd3ac63d08eec9d5b16ac3094e8b82061b9c0e54e87869219da740c495093e252a5c9cb93096d30de22285fb186d39ce15e82ce9caf08341674e4d8a0e40aa71ac4351a4930de61b84749c1f0b141ac83229bf30b141ac83209be31c6c1b64ded838e373c0ba4c8d891a32326f3c7550ec1375e07c84ab1e59373e30c86cf0da634fc32b85f705a12e7e2728b9e9b8b112c25a4db589fe319a6cbc2930bcd36464c884d9132d362e06685e8961713dc5854d7b8c2a3b726bbc4dd131925ee310862512f535d63118625131535c630a8ee89adf13bc22784711e5a0e3c6abc04d0755353e0388ed89a97125c4be4d2f858a0d5419048bf89d6138c45f4d2389c613ac45e4d1589c6266267dc4eb114533de277844f009e012c23a4cf38c360b14676c6310c251a26344863c99d30a942f44329858a0ca2672c7690e55336e3818cda99c7013c1d64ce183ba3f5266ec50712f9336e2f982ce99af2b542418adc99ab3ebc2324ccf83863bda666c3391ae9332e49c896a99930b1431b82f89287124424e8942998f13343094cc58c2e3e5a5f8cd3f0e962fc41694cc38c5a19ca65fc44708c132f61cd8fee96db2db432b4cb98656396265bc491093625f2657c071081532b606a82ba99530a946b84ca786560b141a38322993707a42a94c99893603fc5f94c97838e37ba64ac4250aa12fce7d88bf29927006c03d436b8da61c840e3832d1a5a0c840a083391db20dac03782a504e92ede2128bb688c71c04381873b0cae17d42314c8f86b21bc2646c501197e2ce2644c5011ec132060ae8e8098ff0b141ab832098fb354c59c4c7384c217a2638c6290a0e1a32636c1071c591dc629d87710c7531a6036847108e60e3c71a4c678a0225da632c6211da931861988e5898bf18544824b8d8c4a2e3261cc1b906c130de07c82d09867034c0c94c318e4e17a260fc64f0c32355a60ec33d1b8235247324c0f9a9e3b42606cd671aee3702600c6330b312eae5d587ba97fb0bdc5fcc1b701da05725f9c63f172b1e5c37e874917292fc62fd846097df33bc3a38b38974f192c5d34be78eea1e243cb8d3f208e18f25f2c1c702e92f7e07f82d497bb3ccc2314939892a127c49c4bd98c5a3a525dfc4491da21d1c22f4bbd9a9618ea5d7c447175d2eee00d8214977317fc32f4bb7886217a25d6c4471759080e76f82031b752ed6280853a97630cf4490459d891a03fc0e3859d167102a60548030975f03fc5d6c6251e292eae3cc8dc0975306bc0594ba78eea1e5c6e04ba58c961dd43cb8fce9747350416a4ba181fe11947d682d4973f071c0b74b9b8c5a19da4a4c499093612344a44b99835e07b25cbcdd10ccd2e562308b938bf60b425c8c64f1dd52e3e6e28640971b125476e4b8b89be3f725c3c4f51fcd1e3e275878e970b18547774b81817239ca5bdc1a51b2d1aa60d286a88fab030c3ea476b817e1daa5bcc0c31c1d02ee02f80ba96ef02fc0e54b6b8356348a1a2c28706891a1e06186869113034444447f588721fd25b4c1a71fe92d9e2108f7a96bf0a547b7414581c605125a4c03d1d912d1626c8f1684630a1c11847af818e1eba5a1c4190f5914460d68510967f0a246da47a3806a1e8a3cdc6150f351f4602787d08d7306ec35c4b3b8376121259cc4e11e8d2cae0678f80965306d47454b1b865634ba3edc1bb0fb5101e2bd8406962f16ec3fd4b15853233ea588c06100c63b7a587c437053a02ca585c10b08e92ba63cc863c95cf0b1417a4a8d869e3fe24d0c02b002e0852351c6a30002002c75e488986f607b2443c61105f114fe0e1853e90d3362c02d4855819e01fa425c437038219c4293483b83ea3faa41bc04b022120b627984728ffb18ac312862913411fd61e983428fc723c449e80ff115d1f6e07a8ff68fab0f7c29b843c8fa3097c6f347c5889e13423e1c4df1af51f062bf90008f0b03d42668d828ed7068c6c88d988e2f3aa41b046b9885e132c29346a1913e0834451469d89ea3402282c23d04e111be0ed833306fd101e30386010c1a08041d0c293043901e6024807886ef0ddc42a849510950dde24d849110d102ae271840680430ddc055802100a2014c1ea8ba307ae2ef41e98bbb0bc6088c5d6437786ee02ac010805100a6)) (q (ReplayFast.packedGroup 6 0x28c28a0c223142944fe10688e2a27b17247fc513b8e4a1d6289cc61b0c3a24e289bc61d12d544d60aa8ca69c3b387486a5133847a3d32898c3db07be2a62897c28d04fe29e2439c0c30f190dde30d861d01660ddc4395095888242524a4c61b0c3a25444a4893c9c171874705512da25a186c4c3849d128944b630e8962a12b079c2ac4f178ac216ca75fc3491e2e2e6c6a8832b212a3afa895c0e7167544a603a8278a24f193c68151258c3a3aae19a8eaaa247184c17385989cb7006472d50938baa2a32625c4372125308e21b842f1d89305660a82230442308a60acc15044e312a0e6c533039931b6060827d0129056622782c502b231b2875d0eb069e3fe41c181e51e01448630e84ef0cbd447e6618e7d1aa1447625484769d17036c0ce8e8aa23713b427a815ca23301342384d43993a111c6a14cc7998e0c9a83ec56120f9445e0228e16a22b13dc23a50258b8e3b125e1c65b0cb206425adc60920492d6621383c496132c244ff816b13512c260b4816513552bee57d816902ca2c2257dcafb02d62f0a5abcb5715a92d565aa816716b12d5e5ad816716ad444e1068904a22300e402d510f843a0b8c100510d806a01ca885c38f075544260718146a20f0ccc0c951059f0e090a81cc42f2071440e2178ffa87270e4c1d551019f0e34e26bec4f31af9363e1408d8ea1ff11fc25050fd806a016a87dc4a905fe04fa87bc01721ed43e6031806115e943de01683aa9c33067470c8112a0370cd480d4e63818e398a672cce50b7d43d621184170a7143ce21185c4a1e313b428a84d0a1df25cc2548998992b144c64a84ce9e5f13f4797468b8d162dba3ddc4950f7543b621783f0976f2edc2e585b0a1d7075c1a68382a1d3137c3ba50e78c2a13ac5d34df7866237da872c04f1225438e2598bc89b4306bc03480d31b4143860d7815a9b2706cc6c950df82f6057286ec5870781436e01b80dd02ca02fc844c1472112016a86cc2d905c63bba801c41f2005435e209847f2005435620c838b076d434e06e819b028d081e12182070b61434629881a116ed433e0768b3a8d6300dc358436f86de197a866c5451c71432e067842500f6006c1f850c98b92179a85ad0b50e35431e2e485b28f8b13bc3e2472f8e921cba862c4f11cb1430e6b390c19f5a2ce24b6c33912d942fe2b08ef0a17b409c82a466f8c1618240aa8f19065e19ba226c0db089a121a85dc5b3045e3b7a85cc155216f0cbc1914efb89ee3bea85ac707061942ce0a18dde861b0afc18650b186664072857c0bf039236cc02d50ad879a334a855c4f71a7542a602a8053214f31442418c588d0b193c15f8684a14b120c12a4ff78b923f0e15a85e69dcf0cb47734f3b8b1e40f21a2c1a506893b0e2788ff68a0b0cb42824b4981722d2275ec4ef1e75317e30c8c5e9be318c41818fc28f630a3c3d84b79833e3b0a3c6c3d90076016a12acb7907a634843c6800f00063af2129c65104a609546f84f438a723d0c6ad42ad85660ab405950a389ba1e22850c143096d1e0e3c18d58a13f03fc6b3498189ce260284ec04d0751426e0698db89a8335046b35099895220b2780c5d11e01425e28c8e94a12b0df4849c2971ed542461a983510165326e2548c9a9d7f0cac75f4fcf838e139429d47b58f6a3f3a847cf4d068e097c1c0508d8b662c542cc449989c21262845c11d05f1028e304860b01ed0076197806900d602840518e91003902a605180a8a1131b0c348458d8b1a184a843c4fb0aa542160e083609277139c49d4e2d884a110a4c5c1051c591ff63fe898a99eb140467a5083821607742548553031a1f6c23950818b9a41ac2f4506f857e41ba83fc32f1755083e1078dbaa0a70834829507d8b8e16ca83dc2471cc941e62dd8788a0ef08bc732507580d201ac1935073867a24fa489c06d122541c629386b903820c8a837c33d061941b604b80a3057541a60589068a0d70a4414b85b29ddb026c7764d8d815a3632834c09f0575419e0dc8d8292270e3c018490b9216243424e89129217126c4854ba58c2a2e92832c0070ee5418e06d8114a0c30ad413c505f87360fc237fc6ff059d41760c0865ea0b70bd409582fca0b30a7c10e505782f205ec09f5055867a0da2829c93f1e9e36ea828c14f09a1413e31b903f0c25408601b805a840708341014705927e1c141874c19a0423064604490b893e242a825c20d1b75412617c80f10c25411e04e809b06c141162db85cd04853d2e3108fcf06723d2a81fc2c7207d410e0248e16a08306fc09e4d499cca35243205021844e408281fc2c9006140ee81d85eaa07b0a8410e503b888610ac2f345978c42165a81bc4e3087615026e8c33d1ab637441874c8b9916088c62d5031823e04da812c61105e92e5e19e8b97061d2e4630c8b90a0470cf418550219832310a80dc4f51cb1405e07480eb0c25404e16482f4a01f08ac1128c42a01b3ed46e046a983ea1aa2805c07503252e1e0ea80b300ea2e1a6bac63d1b8235d24c5c62313152eae27a865e91b32eac81548d589ea349a469c8d3093a124446a48d391b2125c4694ff782aa13527fac449088e24b276ec1310ab136fe76e87a68ccb18a4283844b1b7e19921adc35b0ba619d27f7c4fb1e0713d478186729fd7139c4b54b8d8c2a2e327f3c2b107093f8620b8289012931963a286dc8f77) (ReplayFast.packedGroup 6 0x15bc51649bf8336187402d90db0d1e1a544e486c10db6011408881631cc6051c51f80e3024a27924dbc2b5055e170c529803b011e196432d861d14aa26e44d683d904be45e402d86970e8a1ebc4df8ef3086e0fcc4db83f10962132c4d481930336436c41b89a494ab023c30d824514aa1a641ec85a7147a30d612f907c955b0fec5564a5594aa0ffc51e4a558c3a1e8c0b1816b106e0ffc4eb4a53942628946e583ff1355170e8b785e30bc218042ff85c30b22109c6928d1b005e006c10a8a3714763bcc13183fb1359170e2f086010b863e3c2d94a5194a625622e1c5e10c02178c2e187b184be16ca2e1ca43044a28b208ac65b056e1c9c70880671f45023e15b82a5002e268404780e501ce04540968131020a170c51f89e51402284c6cc80bf1a421a543d88a310d3243f403d89ac8f6318741ef8d3322d9170e30e8d33022a023c082812d01ce039400b82b714a21ec42e18a0b13e236641148d21153e1a542f191312221294605f80b700f626aa2e1c115011e04c409680e701ca170c3d84949854a177c4f589fd082e1f522e1c2290b851ec608a808f0262039c0728a0f230e27dc6d291108b8719641ed91110d1e1ad41d685e30ab225221d6c9fb1b32284208ac08f002e0adc08a80bf016e286c72289b0822b023c07282b5056e26845198039022a007c012872714a2103c01680170c36187409e918b15020eb453e87b107b2170a528c40f020a04bc0f68a8313eb14b421f8e9b15010456057808f01ca046c0e08a8513ea045453e49f58c3a34ca08ac01f004a023c07289a11466039c503811b16be286c05f89ed01b200b43d8868f0d2a1ad408a821102ce29fc4d883c704c641f23d8d1110f1a1a642f18a80822b068c69086bb0db6045474f8146823717fc30282f6811f268406c86050c06023c0cc811b01ee06bc3d889c913ca284c01b8113017e27d469085e30d2a1a6402d47b1855e00ac04786050c06046c07b81b90bfe06bc17e821d0ad206ec06c89f50bc6178434c87b10d1e444405f89f9845228a23d8c1990d6a1ccc08989fd13de1ec44fc49f5811e1814301811b01ee186c0d781bb2312196430e8555095d023e08e89a12312007c0128727231646340168017011e28f4207861b0c3a0eb451b83d90b861e32047c0d92312007c012872723164634207917f005a005c30d861d007227d41d6808f0d32016c2e1c6970e8a37f4257408f881e186c15285df0b4e451c047868f222208843c683d314a2161c54a408f8c36169c2cd840f0d6a1ccc110918f011e10b42c38a5507e62942047c5690226023c0d581a90b861ed48c883d31869464630d895aa31f15a45508a5f188e161c55551478ad2451c2c3822113cd27d68c4801f004a1c9c8c5918d005a005c4fa918f0d1e103c30d861d075a2a641148ab70bbe169c55c8569188e2a8c21684330b0e2ab455a8a5703560a347bc518f805a005c30d861d2222088434c8a57075a169c2c38a99079a2a8a8c6c0c3017e28940998a80a317186c30e843f095d46268bf89a101b228fc01c811d027627dc8c281131a421a548c3805b018608a455985e31575461e01680170c3a1a641d685e315360f6455951858352088454882dd14b145fe245801f004a0adc157917f230602cc3028603023603dc0d78136a307186c30e843f127145fe24589a1003e009432c91390a5a15642a88f6b0866103c8bf8127230227244eb80391d35460601b912d1d362a8c23f89f49d37030c74d517f8916047409d51378c3645fc89b8491132d45fe30d861d091a12544b84a5394a615b42b78aaa94a7297c2b58a52a2f712444a24a2387ee05ac51151718bfe181408f82fc8d331a648b8916f153e0f5c54a51739f1e3e2413b5171a2e61a648b8861d22ef0e9c54c51738c0217848bd84271a4a45e412f91730d3218741d39176a2e71a6430e83a7153d1a668b88601048a0f6c1ee8abb156e17848bf812b026204cc8b989dd14521a648bd89c0a2ff0f74543517d8c0245ee13185b2a2f300bc00d8fa4a2ef08a451b5175874e26ca8b9c3dd13f545c61ec91709c17012470551718c3a0e9c1f08a9ea2df18741d3516d818644443c68a36a2d70a242e051699b362dd48b3c00f076d30b68b38c2d0442316a8b3c225045230228b2cd2d03720c82807c1d90aa5322e8078c8a97b708945ed4c1581e6056a603cc071829096e2dd825aa0d741ac2e685e69d6310a4776852890db18a4758485786060bca420c4bd220500860108840909f213c248849b10d9213e427849510ad3b66223849108c12256035907d1129207e326864f103d39fe033806b1cfd225644a8ed890a7139c26e8852a2c70a1c3405075865641d28b0c60b0c1e164264bc4e5192d0d0e2cd83d706853b6644c86311db1301e112822b0452301a8afc44b096d45761629074a2b70b146964bc587ee31525abcbc516ad456635d814aa2af14a427684d4865301ac0348359065145560b381caa2a701ac034832b0649454631985cf1ff931ce2e48c73218d246e1968263052a0c9c0dc80b2914f229c48d84e51149229e26f84d9114d0b0611e832d0a0a09dc066807a81f70b0407d82d0a29f13943ba514d956e0f4c554514b83ee3cea8a4c12905ed451e4f589f313e2030c62351458996344a8a1c215047609d24f5c9f50bc627aa518ca3d0bc6)))) (q (q (q (ReplayFast.packedGroup 6 0xeba097c11b056a049c099812d0026098c01182b7048a04bc4ec89cd138644dc0f881d102c605e44e2814506120ebe4e8837785ba0abe11089ca83a322245cc81990366271408b89d103071adc6d58230825f046c15a81270266004c1318023056e091489c8a6913ee07c406d918502261adc6d5812f11122e640d98a0f04622a42097c26314d2180430282af048a05e46968a0f04622a448638d9282371874047801306ee060c131806700460adc15782b5048a298c0f889cf0236058c0bc81dd03a2281c89c80dd150604a40978a7b04621b1c741412f93da281c53185ff0c0a3a4417c86611b32014c70686bd1e02103c3b4916b1511046e1bb801300ce008c01c82b7055e0ad408d81291c6606c4541840f13ea07b208dc61d011e004c1bb818304c6298c0338023056e0ad409d812f0a9e07b40d9811a825f273c4f6813b03e2018c1228a81231a04bc0f68b99033206d40d98a07150a29ec20a82870dda08c2097c547150a10541d7868f025d0ebe54281ab01b6018c35a877320c608441438285051242a453f8a7b151210d45af4183830617421bbca1b017e008c009826314c607c41148a870bc6177c5408a89075e1a3c888878d07a60ddc53e43af851209143758232825f18743c6812e86ef382c53f426b8bc61a62009c02300720824047865b056e0ad413b826b002610e4061805b0d1e1ad41bb89b1136e26941d78133025626ac3c989a6875f19644dd912d226e15640ee8127075e269c6cc89a8936f19640988123025a26ec4d3855913ba26aa1bbc01307fe0ddc15a82b704d609143d181630026030c011803900b60ffc34786b50872196c1048277011e196430e89b7137e04440988123025a01342ac8a1f153627c44eed137033a045a4dfc01307fe18741d389d2936f058c02f816b02d226dc5118b0916763dcc5138a1d082a06b42d68773051e28aa4dbc61d075e0e9c50543af80d63dcc0d78b99136e05721bbc61d025f0e9c53e401384d6196c011820904ee023c30e82b7055e0ad412283af025e27740888013009a0ddc05b87a321fa1a3c4df8f7313ca178c500816713f128061148a1093cb28940b38a0c937f02dc02f89e5151e28944df819f02ce28342d68b3b15722ad414784230ee5279605b805f0bc617844f283fb04522abc5148abf152610940b3828f033e384450887730376108c55e49e580be2a2c5508a1f033e0a3c0b387731416108c71b8a9c93bb058c3d183779372178c11489c0825f01ac097812d0242046c0d989dd02c607743d189b9137644dc8c1837693bb18740888013009a19640d98f5f03da10fc4dc8551085e26fa1d7c023075e275c2f189c9845227721d7c26b0cb6008c1048277011e196415b82b5048a27244f28a01032e0eba500c5e10bc601ac30085ff0cb60abc099812714021e442c8917314a227ec55d8aa908fe44b2500c5e10bc6196430085ff0cb6180c0da81af036613448b891730b6234242c849e593621e8c0b183ae939301ac4dc87a302c605ac0b48a25141a3dcc0d7815d17322a044dbc6590bfe18143018133024e0bf464a8e0c84d7008c30d861d0d32178c2d3826b0442295c2c389af9546170e1e6917684d7186c34c85a700460f4c13583d307b218741fb83a7152e346c54a426b936a161c11089ae804709ac4db802304d6097c2e18ef30bbe270483e8f89044a26ba2e1c5c3004609ac12f9179011e18741228dfd07fe1e8c0b18837075e274a4dfcaad153126de12f861b0d3241f42d345c384d6097c300907d0b663e242ef85e114ae089455b426b8046170c32d82b7055e0ad41228277135a01ac02f80b7006a09ac02d87a30d1e058c4db8a3d0bc245bc5948a45146e29041fd84231476109471989e503561dcc147828d146a28b40d980531ebd26de01189ad07fe26da4d9c4150f6314bc74d426b8c3a0a9434c8a3107b226fa011c26b0f62008c4d983d91c1628da4d9c0230f6226cc13582630b860adc1578a1302f2060c50089c9145e177c7794a2f806e037402a843900ce179421a805b1d9e38cc347819913ca1ad40894a13804601543d889b304d6098c517806300ce170c047861d055e17444e4803714260064779843518963cec7678a41145a016c0cc8415050a3622509c2b700f5008e3d8826b011e187451c83d300460ebc4e485d1808a04421d7c61d0fc5008e1358a39055e0adc2e189b30f6245f40118a37071200ec1e9841304c628bc033860502c605e40c18a011a5a272406e805b16f61a4451a8b650366364c51685d11c19008e1e9826b00ce18740248a1314760ebc766802302c605e40c18c4b1402272452080dd006e12cc0d390889427012430e8a3e8f6309ac13186010f6126ce13582630c02030c3d8ca3d0bc216ca2e1c2af056a170c05f80b71426372c4d545c38b8626cc34c85df0c3a1ec44dfc3a7146d1ec630087b09367170c047861d048a26fc52a8e45143e26cc3d1816302d620dc4e94e4584be45e46fec61d19c5295630e8a13146e26b43d1816302d62724529c04d022128fe1c783ae937f170c13589b7a2de28da2e1c5c3055e0ad401d8a53136e09ac51e83d900b61a5c4df83f3147526fe1358a3d04c6023c157872d0e8a1ebc520842f137e180451f85b30bbe290a4dfc4b1099626fc5004a3f87e234240178387147241f410e84130772) (ReplayFast.packedGroup 6 0x15a42c48ad50c260f5c3518add03762b0c7ad8d991f1a1afc6908ad30e5a1a54363805b08ae00143c383b915b210647ae41f983f227a61158acc8b17089c56341f9817e27a456181bb15ba108c0fc8ad10332029c05089a504522b1c56781f70d463e2417182d915aa162c30980f50d8e2b4c6f98f8d20ca1a3a4fac0ad0b1e3e0a351c0bf03320f5c241841f0d460954147828115b22b844f9c5e1159927a60fc89f315aa10844f449f383f227a420e8ad7072a02bc69249e981c601840cc868083f30a24147828315962b4456689e906ae07e24f7cad901aa27b61138acc93d7163c80049e984522b1a4f2c281051e27924f3c27d051227965668ae101aa10ac70649e3811e2b124f0c47f02262b6c0ce81331589277e7c486f3158d27762ef8acc937f26fc56649d9835222446d48d9b0dc6003410c4891800e002444849d784f60a4c56481f50dcb08643728ff293a30d943b986d51b7a1c541708ec71c822b041838ac30d02051406c89ac939f06740cf8ac105da2b424e6c52d039d272e208841313932b5c79c8ad4938f105468549c5838219c42d691570a55270e2f18ade937f177c56f49bb958a014405a8adb027e0b8416f8ac915a20a2c0cf877300023a6a4dbc3d307aa2b642a28ada93630c1c4d6c16302b526ae0cf82810ee526a603182871b5101464a48051134f049c567494982562b3a444c27f050a2b3470a8aca8f031044302c60515a9014620789a5027e0b8417282db159201441128ad915be104c20b8ad515c215fc777405180a21df606a8acd027e0b843b5c2231591014608f8051134a04fc17082e505b62b243b58ad5073234123b5c40f0832108456b8ae100da02cc14b86f584462b32379c2210ddb2b3c1708ac88d8f378c7ab457d8bbe2b82281c22315920324399873d0efa369c3b4842107a610f428185691f1e3e0c565829f1f0a2b440d48ac10aef0b84567450387a610843c38e07077615dc56b85030afa2b7234cc2891fd10e6e14882bb04be08f41cd8ac704422b221cdcf8f05220aec130860d0c1226942e386c707362b62260c2dd159d0e6e14882bb04c20e6c4d2865f09821a6405783f08d333e3c30485c715c2105c2b480530d321e145688ac3051e01840d285bf0f02030c35646c78bc6197c2c884c11a111a667088f0b18463a5233ec5dd15bd181668d8ad68afb104c302877d1b4e0ee41c383890afa2b4a302c283082616fa2bed10309962b0c35381a503462b1c5688ac105da087c564457787122b4c00583870506032420986ad1b7a1e0437985bf0ad215d456486a7158e3d541d7cf8f15950eb63b485be861b04ac1ea8ada85fb3c9418642af8afa15da135c33500ea065a118c93f1e9e395a0ecc4731df63cf20e8c53317d9060e5d8893482f728f451b83ff1359051605f81c8825f0cb48b2412d89e24142091c12317120fec56c412387fe0fcc56b411b8b8e179208ac4351e76163c01783c6811f104c29b83cf0879008e06d86808027023c011801304c6046c08a82dd05be048c09785e30bbe088405f8a4713ce04b452b8a5f00c606746908fe0825f048c05f811b022a0b7c16e80130046023c34c91110d1e1ad4110812d8c3a279c3c98d991396280c0bd85d08247046c08a82dd025a008c1108a14822b04b4011812f13f204b408d8115025604bc4f18131138e036c50e81a90246178c2ef8a25231a28ac20b8376825f048c031811b022a04ac009802300720a9405f812f13de067c14381450bbe27ac4fe84171b521a4c02d878d07a627c470589f2828b046c08a812b025e008c11489fa825f02fc011812303e2046c08a8131048a067409789d1050e272403185e30bbe275c74489de825f067405f8023024607c403186050bfe186c08d811502560bf4029801300ce00e404780db0f261adc690867d0d2a0e1c02d86990b4e178c2ef821b0b0e00c4024812f151e2ae4551842106ed04be3c683d31529048e30285ff0c36046c08a812b05fa04c4096801304c6008c01c89e9139a285c3c980bf1a421a5402d86990b4e178c2c38a6707a6299208ac12d0236004c1318023011e187408a8123026e17440b1817b025e28144f48a69142e1dac114853714d6178c533412f8026046c0968023022a048c09b861d011e17440bd824503e2051405f812e828b28744f1814513fd04be009811b025a008c08a8123026e187404785d102f6058c09789ef14122a443b582290a6e2a4c2f18a8e825f008c0f88013025a04dc30e808f0ba205ec122812f13ee283c0a2c1831b3104be01181f1002604b409b861d011e17440bd8039048a04bc4f082310dde1bd4349874500b6252434c412f833e004c09681370c3a023c2e8817b02c6008c32c812f16ee1b641148d9d075a045c2f18559226d04be0cf802303e200e4122852d0a6e44dc08b86b71a4236ac34a823100b609ac506412382460b841574115825a046c011865901f204dc818805105c20454097913923061562097c22114b104b608d801304c6019c011808f0cb217fc30282b7048a04b40998127025e14b40ec81dd028a074417e8e0d081e10fc2a88433230227dc8c28a911566036c0618a6906ef018c8b141d18a5a0b7401c82290442297452c85e30bbe295c52f84171d350516302865b139a270c0a289c521c20ddc190414583e2366435b8dab0462)) (q (ReplayFast.packedGroup 6 0xb40e2851120022b5418680ed1586018404981a50aee2b2407780f1004a007c05080b30a1a1ab439b838b014226941f484b10d52184c2d5858c8d5319ac2954511838a0c340768ac300c2024c0d28577159200b4012801f014202cc28686ad0e6e2b743548ad709660fa41c585108d532b0c2edc5ad0b1b1aa4565450d8a1a2b7420f8511a0022b52286c0a120022b542098ad908821724294430d803e009405080b5018602cc2158ad8838b03b456181a50aee2b2404980d9003e00940508ae1061a02d406180b315b2109c214842515aa2b7456b85750cc612cc288847b15b607143bf90f2838b030c56c842915ba109456b84b301121aec3b381470a1a07140948ac48a233df44fd8510861b2b842c680ed1586018404981a50aee2b242e28dbd0ed200b41868add0bb615d41e18ad48bb7198c04990f2861b17140168e6f15aa2b3c2bb8ac90aea03b45618061012606946d486931b4e0c344fa45c5884210744e4458d95c203b4016858d0c66171420b842113fe2b622e2c56915c22b0c0d28061012636f404a87690d761b6c2e2866315ba308c0d280d9003e009405080b30a5614a4258852d03ce052c562833d039d163607880ef134a1584309428b95b203544f440938bb62b843648ad50516024c06c80250142269416488890ad216042ea85d70b1a2b7c0788457158214ac56e821116d61afc56b872d0b5a27dc56583d113be2b62444c28b04f600ac10e45db851e176c56846c9851627f4145802d051e27ac57045db89820a2a2c6c5890b190a2e564828515960a2c5688889063a176c1468ae101421b2456e8671138a115c29546c995920a14565828d15c216b456b828b15a2222418e8ac3060e024c06c802d09662da4364873707d20e2c71a8ad491132b2413f8acd0142009413d85db05162b4400f8b5f158a02cc4448ad9050a2b2c1468ae10126021c016802b134a34e41598f0b059219c433685d515ba03c48008ac1214a2b522edc01f1592222456c8285159609fc566828b15a20a34570808704f6036405089a5086e2b742ed8a051b260d841648ac506c60dc42d5853320920bc470c8ac0940b0a34570843115ae10d456a838b086e2b741428acb05162b4404980d9060e0c7456184b316d21b244f3c73707d1176e14685db15c122261468ae1014210ac44449df93ce0a14564466d8cda3ab2434c1ad05be2b42379c02f07851b7e0d089c6843707bc017856904362b2414682190dbe1a3c6828ad901861e3472d8ad28dcb0a3424185750dc90ebe20b8421083a2b6456a8ad700da1e4208acacd054208ac56f8581001f3e0c2c540058352030c00288690d1e1a4c39286b50226001c00786f315c2045456a84130f0e26a42b483ae90d3030c4d2878d15a6378c02d83d307c22b5456f8587078500160d480c300020014001803902262b1c35f8d9d1f121cb42b4878715aa163c57086f3882e0a3c6d4412795a206a4560819f024e2b122cac2971b710eee05f805a85db0ecc2de85e30b2906f60de81ad035606845688ac1158a0f4c21082ed018604a456d847b0a5e0eea176c57505da2b220dec3d3018610841448063012a1ab4690872d0de606f42ba8ac913be2b042418781a2ce08420dec0630512108406186ad0e5a1dcc34783d303791bce06186ad0e5a1dcc34783d30ad206f6700878683332dd41db40a7842e20ea050c0a1014e2b640de8ad5015e0f6437940a1814e2b6405081bd0f0102860538ad9018602840308001000e2b0c0db81b915822b444348eb481430284564819913bb089456f419983322b840508ac9044627720ccc0a715b2030c0de8ad501422b240cc80af051a36a4349878d0de5280e5668a018afa2b7a12ac3c71e720e347b28ad6837b029c56c80a11592066412a8ac1037a06dc0df81b115a22b0c56e8ac50516018406383d3138d27d602d800507711eae1e48e7684ab029c56c841301422b240cc87ab158a031c12a848315ba07040dd8ad115863d6c14589f4877734341dd4255814e2b643d58ac50826031c12a47ab814e2b6420980a1159206bc0da81b315862b7456880c309061eaa4ffcd0515a9272e20f8ad50846106c5708ad7072a1f02053c0a11592272c56f8223014d272e05089bf844a2b22379ce5d15a50ef62d68ad6814f178c56640a1833202b40508adf077a3e0c7c78ac7137e2b2c11386f315c2018c1448acd15822b3c16e85e3014e2b6456289cb018606bc7ad8680877b028456f81990ad216042c38ae115aa10841de8ac1037a06dc0df81b115a22b0c56e8ac5051e198c03080bf0d550ef60508adf0b022b842c38ad508420ef456e81c1036a029c56243bd95aa120c57085690332045c35f872d13ee0ef402c800b001e1a0414789fd89822b42050c0ad045208ac5638acf159a3e0c17082dd158202845628c351efd26fe5638229044e26fa4fdc7670e5127e63518acc8c0b108420e860493ef120c1dd46a38bc62b62053c0a115be02fc56880af134a029c5638227159a2b3c2ef8ae10d462b542c390d88d47066414784210d46120c56e81bb15863d6c4fac0610d011a8e5ba8d9f00c607e60058acb077a15a47c740a781422b7c05f80ad03ee3ffc7c18ad50ad216045708421188e3d6456940a1817e2b440cc80a7014226940fc8ae113d208a45638acf03ee3e244fa82e305b2) (ReplayFast.packedGroup 6 0x4563948d21022d03de0608acd052626fa06cc0a1016a030c56c889501822b342ca8ae10f2202cc56a842501b20e2c56b40ef8b0e1bcc10e40d987ae3d4a053c1a11ef1028e06a85948127024c05189f2812702940508093052e389a052c01f004e0054014806d112a2b5c56f841915aa15fc05240a380a61daa049cacd04460454564402585b22b3a00fc02d038a2b540518ac3003e103c20f841915ba0b7c56b401f82322b840a58ac903f22b7400f802501262b1462586f48127029c08c8ae1074207e456e828b01ee03bc560809301b206746cd4119814e07e456e801f01462b0c08c8acd1c6e2b6407b814b1592024c0e28ad50aea0f4c6728b668233052c3b540a781ee052c56481c515aa03bc5608093014e0c34570857513b208da053c0f702962b240e28ad501de2b0406c808501822b3414b829102322b8456586bd0aea029a186c0f701de2b0404980d905460a745688acb0352387a07bc14b159207e456e81c515aa03bc56080a108fe2b6c07b80c301820a2c56c8acd0162151414b82910a462b84565857510761cd428540f7838a2b540778ac108fe2b6c0a58ac903f22b740518ac301b2007c01280f7033a06a45628ad10a8e0ef41a28ae115ae15d41c5830d1c4a2b643c387291a422784567430d8a8e02740588e3d1a260d440a98b9881ef03bc560809301b203dc57083a10d0103de07b80ef1582024c06c8681038a2b540a58ac90aea16f40fc8add01462b0c00f80250142018c032889315962b5c21784cb016638ac2d78c0081ef052c56481f915ba028c56181c515aa028405880f700c601945658ad7053a132c570852b0b5e15d4600889281ef03bc07b8ac0829707e456e830d05322b2c031809305262b3406080ef15820a7c56881a90d5a1cdc28587730daa02c4050814b158a0d940d489cd0a45142e0518ac3038a2b5425884cb16862b5a0a5c30d05322b2c031809305262b3406080ef15820a7c56881a90d5a1cdc05881f915ba028c56181c515aa052c23f8adb0a8e0d146898ad709622d0a0a5c30d05262b3406080ef15820a7c56881a905322b2c031809302950c360778ac103f22b74145809301b20c3434081a913f90ef621b86711c790d162179144861b07e456e80a3158600b40328ad705df10bc16fc4cb07e10a2e00f8025014202d406180b308522b620fcc2df159207e414f80ef158206ac0e28ad50906028c56180f501e6024c06c89a50516366c031806515962b5c2d782ef0c250a2e015828a83f30b7c564802b03f20304566829305170a2c2b4821c83f32b440fc81c515aa03640778ac10356120c0518ac301e6024c6cd83a115c20bdc31a866310f107e60e28ad501b203bc56082110d7e1cb46ce82df159206ac2418093061a366c4d481f8861b028c56180f5134a03045668293221e15a414542df838a2b541868ae10aea03bc56081ab0906024c4488223159a0d1406182df15b10c361118acd01de2b040d581c515aa120c04980d9052e0c346cd83a180c601941de8aca868b03bc56080930356071456a8483029703646cd40a38146052c57080ef1582068c03081c515aa024c06c801f004a028414b830d068a02cc06a8ad908261a021a2c14b15c203bc56081a300c2071456a8093081e10c421b842b0d5a2b5c56e8ad90e5a0e2c24183d3076d028e56680a30ed5052e0a58acd01820d1211bc23715a1052e1d080b1038a2b540518ac90aea03bc56081a301b20284148829515962b440fa89d706121b9423f8b3f068a2b7456d86e101861b0c56c850b02950d160e2834515a90e860e28ad50842028c564857501de2b040d1806101260364340828b838a2b540778ac101b2007c01280a1016a030c0598ad90852109456e8b6b15ad028e01580a3051603041d08acc851714441454579885215142914511838a2b5400f80250142108420f841315c22b7456c82a11c4e0452051c4c101450f463388e2a8147028c56f83d1018603044fc43d181462b7c2c081c515aa2b841a2c421051703bc5608061034603de06c80930d01028e5688141038a2b54077801f004a02842cd80a3054203dc2078413051602ca07bc0ef038a05042cd80a305420c342c485691582068c0308ad5012603640168017003e009405089a51b7a1ab404a87150e5a34841088add086e02cc14583d107720e2c56b80f70cc214ac22b904e81ef0d142d68aca8147028c8b085910c1a03da176c42715b108de14a86f4838b07142198add01de2b0420781ab084e2b6406180d9012610b456b80650d0107160168d2481df07140778ae1052e2b34150876a81df176c0e280ed1586018407880ef012626943548acd05262b2411b8511044a2b7c176857915a90bb621086a501860bb456c4511846e03b456185db00c2024c2e285110d4908de0768ac3038a1aa4566829515a20a44565830905262b240fa8093046d1aa611186ec8bb7071405880ed1586007c012819b034a2b145688b5f053e1dac566458d93ce1ab2288c5771592030c286cad904462b3416fc225138507160e282af95a20b7c56741c581da2b0c0308093034a071418682af081e10d421b84310d5a2b5456e8ad70e6e12cc3d642af838a15dc56480f101de269428682af13b908de6d582368a1b009400f80a10166071418680ed158615dc564802d0a1a14442ed8ad68a23))) (q (q (ReplayFast.packedGroup 6 0xe0028ac1001e02d41118221159a2b1c06a80d115b22b140ce80250ee61a3c00f80030d0100960028ac1001e0344562819d0049007e00780b5013e1e3402d8ad307a6397456a400d95a2003c04c801f001a2b24019806300ca2b2c56b81ff00a22b4c8728ac713de007c0318acb03fe019456b800f01324394563811713d9014e2a3834480a300cc0038001000a2b040d4800f016a014456680d515b20f647c5805a80a300cc0308ac300ca2b5c0318acb001e027c4d2822b15be3e3c567857b0c6e0b6430984cd20bd00ce0028ac10352003c05a809d0ee636a436a8da71b3a014408b8033159a2b4c115822715be2b1c7ff8f8315aa15a411b4051800a2b040d4800f016a007c0508ad91ec603545628acd1b320d945bc8ac313620512019c00f0132025c00f89a5022e2b3456782d905c6162c0fb86c6801b00145608ad10352003c05a809f0442088c5638acd01aa2b6401287731b521a0434786e3000600343c6805b04322b4c1e9856907822b52012c00f01aa2b640028ac1016a018c0038acb02261f446908ad30d2a1e32002c6ed0dea0abc0028ad500a215dc56480250aea15bc5004025801e02d41108ac701a22b140cf8c4715a61f4412a8aca800b2524007800515b23d8c3be4005801e027c4d2803315c2009456680d1027e001417282db15923bbc2bf89dc806700cc0128acc80672b6c1ef801f001e02d404f8099012e26940688ac5027e14dc17282db13763bbc1cc868f043600c4019805a804b10e400782a5134e035a007c0250ed6009400782a119d20094029822b15bd014e0298e1b15a9014e029800f05422b8414c8acb053e2b4401280a5158a2b3c099811480a7003c14c907c801f014c01280c1014226940078ad91b462b5c032805515aa10641c5822b044e2b7c33e8ac7159e2b847c182dd05c20b6417182830ad215ec5688ac10c2606a46d48da707721e941ea83cd15ba2b6c56989b70c8a119a02ac00f15b2014c0508427016600a444a8adf0b0e391a007c00f15be08ac012400f804a03bc56a8413001e15a42c08ae10506089c56385030b7d003e0078025959a022456f802501ee2b6402a8ac90526161c0a5405581ee2b64566802500aa02840fc80d9082e10445708ad7052e01b405940d9959a022456f857d159a03640918acb050a03dc56c80c3037a048c56581f5159e2b3406c808915be0244093829506e2177c15d8ae1048a1a620fcc12315960a1456780f715b2030c566802501b2103c219843515ba2b840de886903562b020dec0631f6d048e5678221158e03dc56c80c3159a009402a80a11c2207e43e88433085a10d41bd837115a62b7456b8ae1158a2b441ec8065051a067c4e340f782462b32012c08915be178c01280a115b206f456b80f7159601ac7068ac91eca1f441108ac681ef2b5406c8ad9037a2b5c703872b042e03dc41d8ac881ef08bc0de802501122b7c050840701ee16e212ac9a90dc620ea0dec025014201b47068ac915aa088456381bd056a2dfc15841bd81122b7c2ef8ae115b2088456389a5037a197c1348212837b088456381f9159606f456e8413018603644208c4715a507e6148901e804b2b5406c808915be269420781f90cba095414385df0bc62b8456c828b1592101c8b9858505be2b5c2178add037a2b2c1cd80250c250b7e1e980c30142381c6d3873f087a0fcc2968ad3074e11ac27b8adb03da278a145c245081e0884563825f159607d434c4287856a095604480d915be177c57085e315b241a412a8117159109561e9840f051a2b3c1bd8371158a2b440cf868715ae10bc56e87af0cc638243a141f9934a09540fc906884ab091404480d9081e2b7c4d285df15c2197c130826915962b1c0f8869883f30dd456741238112270a06cc08915be1a8c0448adf0bbe2b8406c8ac90aea2b542b48f3903f103660448adf0d4615a40448adf1f1e2b2c05085df15c20a4c7ef80d915aa101c0de8add085e16da044c0890ad2095206cc29302960bb2044c0d9112a007c05089a5044a08a45648ac7159e38340fb82e305c2103c16c80890d8e2b4c0918c4715a9048e569842d084e048a100c20104390956112822915923e245634199850636a2005c413033a0f3c23f8199001645a20ccc3cf033a11fc0cc423788260f24724414b829610b40fccad707e6361c569414b829602847ef41c588660952052cacf038a2b34149828700c6273c05f805301420b840028ac115b202946cf83771eb601a471b879119ad029606a82930142103c1d78e0d014a2b820e2c28700c6273c05f8053003e02841158227159e2b7c56389d103ee103c0e2828b00b607e4569804f046d0a2e2078053003e00cc01d8ad3046f244c86e8ad708322b520e2c3650d1e071438883071d8d07e61e689cb15aa2b742c38e6c838b007c050868f0d2a1c4436d8e41028a26b4561414b81aa046656c8117959e001617082dd05c60b64560800515a1045621082830182045456580630ed62b6c1ea82dd15a20b84560847f035245a208acf8f0ed503de15085811fbd022644a80c1159a030c56c80a101ee1e4456a80bf158a2b04044847f15b604cc5674089912a030456680c315b2028407b808915ba389c06cc053137d0226560889501822b340618ad9014203dc3c88ad507ae0224042811501b227dc029856f1591) (ReplayFast.packedGroup 6 0x644595818c941b0cd41384a0b86723b9a504c64d2145280e24a85948d17124434584e91405281e0d081ca940b13ec3784a0389223272500c1df201527fe30889cd13fb090419349fb9e3e3c8a4fcc613063e44121a2c32b06923b241a249f7a1220b6a4cdc99b0b42256a3fac7f5215a337a14ec5b10b6e0a7488249f59f1e2b9a231c46305a217dc2fd8bdc93e713dc23b49ef8c6a27b2234c61d202e11a434c49ed86b23b824f5cd1b204927a689f890093cf01a45d449e591e20e9447a49e389da13cc22c49e19a0a17924efc99109fe265a4eec05f00ca2bfa4ecc4c7085e417a4ebc997130e25c47a0899e93a3050c7bd49cf88a611d2494c44b1251273622b84550061272e0d981ec9393105c21e45518cee154c0128550938f0c0c3188fc6938b01542188ef09387011c10a49bf888217a24ddc567047616ca4dbc32d047a09d24d8c61909d203fc5b649ad80d62c3a4d3c47d1fe526960dc831b182925ee66e899892f315942b3876a92eb0d24195832092c313ac45745b98aca0fbc2dc4949929206324afc18d032e13c48334949a00a05824a1c06304fa36a2496c06300be2c8247ccb9f09ca3c7246ec5bb11cd1cbe611852287cb123c69a872f07c922d6249844b09fa404244ac3351185224627f84e08c8f189c27f8d5a88d7050c235909f0a62191c37d48898b92330a443c61517cd21a6311859f0c791ff619e87fc90cf42d41b443158b920c54639486388620fc241dc2a306c11ff61b48dc91b811e36117878c8fa300b400d81108f5b08bc83e446b828603fc23547ab82863e5c6b347a58f4a1b6214fc0ef053e17ba3d2cd9d1fe51e466998a5282df137c0b786cf0d9634fc6a68b928f1f070c843478d854a09ca3c3c1c720a90e6630783988f07240445181c711d911ae6a0846a8eff059482a42d39f5a0b4a3bec8af11e2256c355895082eb05d4201853c880b0fe41fe84051699057e0af84d48ed7041c08680308d0f066c343402581a600923b3c19b21b50a1601d82848017031c005408f818e023a3a1c06318d91cde0f490fa8e6b13a477c472b84463dda38ac4130f551c4605b90fc831f0ad40c746f988f6400a37ac16521a50076014801c8d6318e435846f389de3c22376c05f21f105860db81608dcf033c76646e5885e41c2371c61912c1118e30b84628b3b13a42ce46e189523cda364c4f521051af6198908e89c313846b2401d802a0072358c6210ff91ab6198906089b7136c4a146ab89d23262354c0cb1d991a8e0658b8281ef132c07b4699809635a2343c0b922a919f6124910c835306a46de46058092442a2f9c1b91ebd17be30488868bb706b433186aa84df311413745d5998232aa2e6c5011e85171630886091d0e132458d45959b862dba2c5c4ff1e8516260a084d485330ccc14c453f9dc637dc21c853e8b0b18a419e8dd3204e356a2c0c4a91df515f626f81431b7d15de2248fb3096e03e47b7451d8c2a2e9a288c3390de1009621580248a1b13cc64d450b9d7a0e7c3c745038a2a330a06cc33101b113060fe8eca88d703fc274816e88cf147474a425d80e213ac37c825c880f175476243bd865e43121d7c61712790e860318d948737153c3d9439985ee0be414f8200872731041848c4c86fb13ec3e2437b8a0e42821bbc44b07ea0ff425a874719390dd630b8f1085b70b6c33b43518c2a371a1a2c34905b63a1a186c55b0bde3ef42d942f59f6a3c32176c49516dd0b960df852885c70cf433442e1a286084a16fcdcd0b6d0b760ce81ca85b70dfc1be8c4b0ce9057e0ad815f0376133a15dc3991a490abe065807e854313a45d0429985fe3e6a146c5c915190a2e20f853108f60edc89d84a0850f10941f8428587b643446d983ba84ff398c3738e5284ef03743584255832601140c8423786624482115c399078508a62dd88e0844b16dc2188ffa843716943c14217863a1f6a0ffc521038235620fcc23d065a09da0fac6191a0507160e2822917b607d4299901483eb089460941c5838a2f8461f8533187507160e2822117d614cc63a41c5844231ba0ded02520fa342480341998b8e42fa0a5c2b50bd505162e68e74823318944ba814509e618744bd81190c4a187c33a834f125a0d7419c86730a36219c311897910c617cc47c823111ba197c2b08ed318e50516312895f11f225ec08c86250c3e19d41a7892d06b20d7419c86730a36146443388630be608c40a588dd01fe05120a5c97b0232189430f8675069e24b41ae83390ce6146c43388630be60b4437e871b06ce0a947834145970e22d2093c3350321046608c897a824713cc2ac41198c4a188c2e78978822f161c79c411580da10bc7b4411386560dfa07bc1bb1e2903be304861105ed036615a837c814b0e4c2d840a1a12e4254059409989163bea049c0e31c9d02260e0852880ab08f42db4051865e3efa019c60f0c0e0bd2012c2a31ed9007e07390de801f03140cc400d818e3a72002c0491225000e0018005159209fc146822514050016001800f012e02842608ad10502279408c8acc8007000c0028ad5001e027c0068ac90a1a105c2088ae115ae0e541128e6115bd0036007800d158e27bc0028ad5082a105c56e8ae10b1e0712006c00f013a001456a81f7043a163c3028ae0800b104c210841f15b22b840498adc8007003400184c11591)) (q (ReplayFast.packedGroup 6 0x1954185912503b222bc4a881c7128a12542ca84fb148907661859125115e195448784f3095225140ec894f0286112c18a80f91ace1bec3808d4d0da212dc3c787c2862b0c2c254861d09e6197c84c84770c1a0c5255fc1eb157e2b0446b890f057e0c2c2378951128a0bb43cb86fd1cad2b0618581eb224a2afe4578abf12a21ede27287b6957f243c15f8615061607ac254894503b218944a784df0286112c5c88cfd045e156c8634a8d8b3e25622cac9510b2a2512507c5c90bc91d763ae84ba87f30fe44ba40a3869e2a3417f80a3070527fe31a82ff05b5134e7e6810d09a5268e0f589a306a115462a8867283b313cc22781d892a702746874947928e254c1fb83f31659254e65083ff165d251e5988cb507f6328a49dc51b0ced1f8e08584f703ba12a40cb8559208627ca364c953092a251a237c4f70d92160408584a903ba27cc2ac855300921f6c507430b88de0c2c1a491530fc60c1455c47e38fc624f2237c93d124a11bc3f1862d12760c2c47881eb147e3b8446b83390b760aac0fa4021804227fa234c02108d1273e01089ce935b00844d649e78042279a4fbc02113ed273601089cc868b00841a24551804215424bcc02112f11a6601086989573008475f4025804200922f9c0210be50b6e01082da85bf008416f41158042045210dc0210435028601080a0828b00840a24ab58042368a002c02100091b1e01086c681470084051491b8042246a559c02121d52abe010911e855b00841564aad8042424254bc02121352a4e0108da09523008478049138042244a547c0211e052a2e010903e951300847f342cd80420b32542c0211fa129ee0108e1094d700847b54a6980422d7a370c0210dc11c9e010872694cf008476741d580420752532c0211da5298e0108e2494ab008468b4a51804239f2158c021056102ce01080b28063008401844538042114a2bbc5c9047a15da51fc5c91de208f430786071d2634b407b86728fc711bc49d830b03d6256c4a88945147e2e34197876b8b76235c11e8df888df37c4237457792ea19ca237c46f0042256c422830b065e13d427381dd128a12444788bf316de03e43cb8bb303222eac3a4875f129e05342ff8fef0aed140e28a8c8e88df22bc2748a3e861724f44a2876b08de243c18585c90a06254447887e3218511be3b58a51060a0d3c2374a518616243c3b584f1124a18b430d865f1dc223c419a833904630afc11888d6948f03fc8614a418e763b623b5c76b1279280642a8d8b00fd1df668d859883bf008419984f10b923e7c32f85ff0c02119c77086730b62424426582b903be2f0c5009107222e17a23b5c76b14821df2522c5c91d512906517830a947f256c4a287e317591ede5c689448ed70c2c27883a7075e28bc49d8939095e17244ad8951128a18943b585bb11ae0cd432f8b6f0bfe2a6c3cf867307fa1eda517c5c90c6a28ba2f8ccc50be235ea51dc3e7204928ae24d86e2944f40942d34a258ac242324fdcd1b2119268e31289448c13008484b8ed318610fe614d82070c124402185c93d07f20ebc4ed84e712b2253c2e48cc312ea08bc185862b12890c2e2e48cc309f618b47708339121e11240f589fb13460c2c2ad870d0b621d5c7ee49fb857e23c24bace9312ea431a4edc0211fb235640e085cf0c661584812907d1846342430483f11ebe3004846912300360adc717865b1c0617a24d1c77b1d4a1c241f3830b045e3a4a203c5a721910fe64a7890f075e24f44ad844909ba17244d183f912b23f648128d59080e13ec1f383390b3612d47f18bbc87f31374311876b0b3e0fe24d1d17b12b50fe62e4844909ba3f5c3cb87490ebe1a0c1fc84b509f63aa23b5c5c9108a07ac3ba87970ed6166c4a5d0c90bca008431a8ff91cfa19ca3b5d17b0c75101e8a88d09080d1826304905f13b23a52329c32d13f507ae0f5864b12b90c4e248894a83d70c4c316876b144e07ac2e48a2f12a224f4246894483d72894189862d0ed6289c0f585c9077a28bc66184fb11e2254449e88af124a194c2fa80ff14550c4e3b583131272268c07c895b0bee17b47dd88f09347289c51289a30cba276c25f8e0e93b7323c51249a386261dac49c83130ed612bc4ed89a30cbe1dac512832f0fc50c4e5138313146b13b428a860d0c0e133c2d48a2e8627289c51284ed0a2a172433c90c7145e0c4c5dc476b944e113c277876b08ea28d41d58a27089e13bc3b58475146a0e3c2e480a4946b289c3b58f2d0956256c513844f09de1dac23a8049144a33dc0fc8f2d0916194c32888d711e208343714a059abe3f3c19c8a04946300846e644d3804213bc2278515095243c426986f318d2181c518476b946a00845138fab12f213bc2278a250ed6135418b85b68ed700845128a271f5625e43b54a35a242289a3b5c3ef0ed628c612090c689a7008428a84d30aa228be28a8672945711846b18fce944f19344a749758aca43b20f5ca2506923b840108a271456146428d8a250692454c195860b12ea08fc05981eb1a7928ae5138a251456182c303866b163628b607b85b094573b945124a27944a0d243784a258c9e243a0ecc51521e2403c0ec4a2389be36fa50ec64d19fd0dd6223837485eb082417a41e38666078a3dbc4fb0f6d286e3268350942f1a7403e4a1589de3caa509c32f206528462588146941f) (ReplayFast.packedGroup 6 0xe624c1cf4d194e3e3c4c14c3185fe03624abc2ff0216076c09f44979d02125c4ab498397f20bca2aac4f30aa9125e24b8982869f0fb42d842db869e18d416d4c2f8b7614725cac0ff1f622e5431d49cd8e9a32ba112c23d0449244e160804903f10c5e5d98913139a0c5c26a4ae98bda2ba2610c4eb195d30567c78c18982716ec4644c1189da1342600c5e720d632b408d4bfd8ade34248124bdd80ea30ca5edc3a51a852ec61af8ac29513020403f801717b527de2b285c917623a4a12bc2571f3a24fa2bbc23d17ba15da097c12f02b90d4e16d835308ce2a244fb4bed932e230c0e3893493370354221445388a64262494c92913352ef61518bbc930b18a4313898497d72e444ad4be78306267a5f0c909123e071c4544b55930e25c459c899695f718342b283ab08e9000e57d8b5500052f7630390c68cf3419c6c181bb0cf12f6e04d815a978716cc2da856507e12efe160804503f12e4e5c98314977b30e484284d0976700c41f782de976343b41f88679015e1c5a5d7c6250c4626125d4cfab17510c8e2e483230ce519de6b78676975b16ec4744ba994622b1a5d3c64d13252e267b38b590bc92e1e79c8b89005e2e1a5d0c15509e211541f784d4970f15945c34b9f8c962efa5c9c8dd093a2e325c8c3a512e12e362dd88da97130f1c8008f39016207a25c3d0450b612e0e48990450149223601684ef07de057a43bc64d0c9e247242fcddd1325213e427885f111a123443b4b7f9daa13425bdc64f12452de61d2896a96eb2de41f18b7496f32dd41ed83df19a5257e4af838096eb2dd41ec83dd19d5289627b83a68adf171c512435b8b8e0d6a012c025205d15b62798d268ad715ac2b6856f196515ae628856b18b92dde62883d318a92dd666c83e119a12dbe5b78221044630825b7cc11189100967d480248b07321c1e68c848577160c15d47f5806e00d400141cf817e073a1a1c3430fe92db624583db07aa32441138c2e96d7261c4c88507133d17562ea8cc120692da67368f6719850f961d283e496cf24ac248892e96cb13ac4544451821611423f0cfab0fc2137c43f4b5f8c4a12546b8477fa0de1dfc6b349f39cfe1c9c89480b29337263426f88bc92ff127c24b897e8a2b145430949279fea249a237c32f08dd11460ee84f5066a065c03b8581095211444f945f18b76139c1d285f08d0b18643424207840e266a4e4c0c9139119f605b867c839b031c0e645158c1614524eec06113b9089611285b286d713941b5437789ba0dda48dc067123526ae06289aa801b068400641cd834207325a6c64f1a3d2d0e2728d4e8d070e944c0868312ed259e2718d768a2b184428a90f086270c4c24b849d12cd24a626c84e51171249e4948926967f13ac462414f8136053a2bec44b0a0e15f257fc4eb15fd05c60a08170966303fc76c497b9b6a25ea596c4e709ba25a2594c4e712292c8665b8cca9637139c4b94b0f89ce13ac45845db8846176a56ac4eb115509c656a8270961313a407f8cd495a3032c13a467795a23cb228ac5150ced155671585548cef269433b4aff89ba22e22f8c5f10bea117a520d09f01fe29043804ae18fbe3952544c1e5151102862e9863509e624ec25480a095bf011c02581968ba70d742e98ff895bb13d469d413b85b20bac09d4adb89e610dc77e4ad9866e35f256bc21d207a365a41dc1b910752b567258274804b3f0c0a5802501b124ee31a835f12752b4e279861d02160774254846f13e615641978f052086065a562c5bd1589252e2e4894a93f727ec50940ef81de08024bdc97b13192a362718fea829f074c19984f1029e2b4a2b1c563040f168c54641e9840e16d2091c4a903d2048a569ce97220d2b4622784ef159f057c07384d4959b18342674071918a01c44744acb8cba057a293c09b013e149a564c09b1c612b1e30e844f0c252b1615285e695870d740594ac186aa0d5c0594abf94a217924f0c529037613522b1c5c70ac5270e13889c304e9164628088de8ac7278431b859b0ac627ac2c849e18b3618dc4f08ffc88e744642394ab3838202ca4ffc507108d27ee6678bb293b70b141a38bfd194d09762dd825c8f57137c3d54113868e044a4e7c4e9175d268e164908a92bb36ec7a78dd292830d645094845869e27fa3f1c34d01650b4e22380ff05a611822cbc501092a165a3e1c1c70f6f140450147a782823dea3b5c0f922291cbe26e894e8bb312a4279855286270c4c4a045958f762512286c05112b9134e27d81410f8904de2548136880f3cc44a843f98bae1764059413789ea07740c88161026d0d6e3be8ec4861743dc4e7405180a2271c18543238b920fe477040a38b923b84378860b0c0e28b4191405192b60144051832b0692454c4ff41d98b9218cc2b089fb2049028e05183150616014411b82b513b6101a051c90f108a185402881eb014625440ec88af09ca1e9c6a6835b129e18d47e982ff08ce147c1588ab286b742cc4a241d99f820c2a051c84500a20c2c27981e90a1a12a428d80a30ab101464ad81d900a21dac196831480a30d6c0ec830b03d6254402887b7115d12de27b8f2086b70c2c30e81d909e63c1442284d30952253c25b88af09be268c2ca859f12b218cc1ad80a08b2b146c80744b7865e1f8a0ecc1d9124907fe7ec81ff0e5d07664788abf03b20c562dd88d683b3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bfc0ac8b3f0c6a14520acc1e709d60c5c2b188b70c4a18f4587837d0c3a1f8457f81591f71079e2b1852d05da14741bd81e70c4a0d44326864f081a221c4e780f9069e11dc43f80a112d111de31a85630a061454248434f8a3a0d3c8778512881b241c47e850311d5079e2b1851d0c2a262443888fb0c6a221c28c80f901fe258c2548fcd03ce13cc41684770aa225dc2ac8445073e13ec32688b5087205a4206437b8ac6147445b88c50c4a0d44326864f1172140c454431780e223b42b18071125e18944558ad505da439c18b89370c6a145450d8930862f24ac5b38b9485db16ec038831705da0dec2bd82c50ac6290409785051dce2c84622457b91a228fc49b437b80e2158c162837b1b821e843908a350caa244c47187c311bd0dee49788d112663b9c24a85011e950bb618b80710caa158c1bd857b05da173431d868b0c4a273c31e87970f3e1e8438387630e421e3c3db88230c6a01c42e98b651dc2255c19c90769047189431e879f0ec626640e38495206e14323dbcbbf12451e3e5748b21140a25aa345c919131225f431a86ab038e3b844b1833916ca219c0a189768c7701c432a8563062e0dec2bd8c4b066e28ac5d645cd8ac622f445b88c50c6a17247708673067213ec56642ed91462edc176457b9b821e54678857b0b9a2b145f0891f0f6e24622e6c8eb067a2ff22bdc8bd08e722dc17188a886f724bc4998625092a18ec3cf876308e624dc52284fb06f511ce280837b8e6e249218bc37b0af629042b18dc10f2a33c43cb875f06f619542dd857b162e237c5618d7d09520564114844b0a0e393425a85bd07ce16c430689791059056625484f3089e056475e84731cb60c5a1bdc37b0b9a16ec2b1865500e21a2c56c878f0c12241c4c482bf0c4a31ac31e80f90f2e3f3484c87070ebe264c222860d028612ec18883e7045e16da3c7c60911891a2e2b186551586182457445cd98261824491437b8c42158c31e87a10e421e5467886550b760dec2e684f30d1612a43c7468b92321a2c283891d095219da345c8230c4218f43cb875f0caa23642de84a90cee247422584b507ce16c4306897921310df63ca8cf10f2e1c1c45188b7115241bc4ff884702820df445c45cd8c42158c31e87a10e421e5467886550b760dec2968491067a1ff44238dd30f360684062828308462b8456288fb11ea2794345437b8ac601c4455892f11a223b4304857b126e242415f862518d618f42e680f90f2e24ac3af8fcd213224c4222837a85db23ec1768900976f1e84390879f0ec62eda5fec8fb0f7624025dfc91f16f624625dbc8fb120e2e4e4808b7b892a2812562c7970f421bf438387210efd199e3ca87a119e21c843338ac506cd2ba64b9831318d1124624888ea9587244c5c688c7139e237a472c64b16f5144e7968992869f14744b988e5120d0b0628282c100263ee2160c5130582183c00d834e8a3324ec31a8a910ce63fe428c8ac28e3b185438d871d15d21dd25b2cfab0c6a158c2e985c91dc2119c19c835f0e4e02cc2f480cf04e619dc117848b1a912b3632a8625092a1a24654863e945718d4515457b858a144e0fc82c11e463b9c282857b002e06e40ae911b138a144c1f68acc948327bc5d646098c6a24ec2e48f9f0c1128d67738ccd0a09145630e844f146a1452304c5d30c1219ca515c61d22420c8a511c22f204527de07c909892af27dc86344d18c1a134248dc5bb11c5244e2dd889e91cb03fc443c8870bda17dc635488d889e223245ac64d1445026604c89388ebb137c3ae47fb89da1562371c64d1169176e14785da8dbf031c36f42538caa094a2e6c4e914810b4e27482d28b2318a42e6457b819a246a2b6c3cd1535155631c85a680e30a3403844919152245448c8491172904be11e82c112262efc00b801b142a0d3c307812f1e450d3e02a89c507e10abe17f8112828b18742b6407180e20bfc012c6ad031e0ad406c902f004a30640658a851f1e15ec5db4071828a2eb448388e9041a01c4157834f1a2a1b8c2458956869f05145d688e9120e0834038834f055f241c4b984e705fe28cc56e8a2b133101c60a288e9120e08345d68b3f00e2266474086e280e3051459f859100e223a4483820d055e0bfc58642af9f9621541578e0500fe28542aa4591918a241c2b1897306262e520a2c8e5028a31940a286370ac637043cb86fd0c42192c61785bb06a233ec57f8e57057a158456341458b221fec31b82ff03b630cc089814517f916462b18dc10f3e1d8c5b2863711ae164430e902509e63f6c2b7cd1b0add2d9644f84eb0ac631b4463863911b62e4c5ca48e591ca2d94632cfc118e52d964728c730c3a158c6e087970dfa188432586150b7631941a884f319f6412c7ed8b6498e7158c6e087970dfa30bc2dd851d165a44d4594904b09ce23d25c4c3470531239631c85a711c91646471849f0b223552472c8d711ca158c46f8b89076a0bfc6584c6f879a309a636d0e7113d30be5878c2e98cb348c3ba4737893e35521a7c10b0e6d0ac676b8f30829f31943d741458572053c85882b1028a18041a74c69918a2e544834c4b971a16ec47188c70d56227a09bc10b026d31261978df8935b34ac4d64c4586720a9428749f58c6a0cb41ac89f51bf11e3e423878f20a930ee4ec85b0986b02c46c04c3386660bfc71143998c1a) (ReplayFast.packedGroup 6 0x1a5c3498745017631540658be3019a310c2098485016a0fcc21e8c530a5a03dc5e480610336003c4a18ae085772b6c04f8a4d05762b445a1cb13019a322a59fc0bb07fe315215dc2bb1cd92b6e56d809b013a027c05d8c5518b214cc5f18a671626034459f8c5307fe313c1c786a718312cfe05d8c550a662f8c04d809d013e299c573c3f716252b6e05d8c5518b22b9c56d8b1295ff2bfc0688c430176315424283ff0b5a313c6208b3f15d32ba43774b3f871e3d543538c08966304845ce4b0f890a2ba257fcc5d161e310c0688be3090a02ec62a8aff0f5d2c3e05d8c55090a272457fc73f15d31a4c3884ae798b22b9c62980bb18aa31641f98c4f18a601940658be3019a310c05d8c55090a2ba42b78c4095d301240668de918312b9e05d8c55082a121405a843d01962f8c05d8c55090a02d400680cd18860a0c13e8ae181aa317256dc415090a02d474c84850e21003639f873d0d260034000805a95b302ec5e24ad587ee314a568c0bb18aa2b361fb872b9a36314a242c485013e1cac72e8c4e8e5702ec1ec8c548d8f0ffc58946a587e6314a242c0bb16ed11a60b181671792039c242426b96762f2206ac5ad188102ee05d8c5d01aa310c2ee872a83fb1e040928b9c8177033c5898035016a07f42348fc900b611a462884210176316406a8c430506033c589805f01a62f8c05a868f04d61dcc0cd8bc888d307f462780cf083a2c4a05dc0d317c606840678b130846035462181fd189e02ec34987111f92107668d831d87f6314a135c6910d361a3c0fe8c4f01aa310c14180cf1626017c0698be3016a09ac4d58773189a06745ce83fb18a6132c867816102c619f418e8c4084d7108420e8c511fda314a0fec0d518860a0c0678b13006a017c0698be3016a29341df8c51084209ac62b83d507761a3c4d58773189a06840cd819d18b22f245ce8c1901a604fc076809705d20bc43638de303fa347423484c91c8509ae1df8c510842035462182830b7a033c589805f01a62f8c05a826b0d4a1a6c60c804f075636141228b4915672d842bcc46d074d09ae0698be3013602740d0819f0336067462c8c4d17922e742a2857901ee2b2425f812506b23adc13581e895271cf43ea4257865e0b140aa8a13064e0ce411782568ca7055432949e78ac64132425c19f0ee51b7e42586e50b6907d630c864f0cae1c3c5a6820903ea3994152822f1419118e30b84628b1713642c5456f84fa1b7a1f6c0bf1ca90e0628a88ea857310a455941e580c63a3a0abc1e51e9a08fc653832b068e055c2d683810572279c15743818bd22a4c1c041e59712055c1a383ed0add055e1a3829906563d3412082c5204a1dec1a3815705fe00ca0abcf4d058a08fc83a8ca70b62172c566815703ca02ca566c3470adf0bfc2b741e583ca0aba561d11311cd2abe77a8734954b41ec3444a458cae336c1a841138c620c040898d6c85c70b8c4a24a41a17a0b8a515c20900e1288e2e48d5085bf0cac11e82b5031e26dc4e189a1069e011c0fe8d3105be27148044a1b9ea233e2501c3d30fe91dfe39087030e1e1dfa4ffc32d047a32023fac7f500b527b6280858492fb019420c8da892f7236c10688f490bf217c4bd89888bf30f744be430d8bf2288c18649db8f7e0b8a4e8c10b08de077476049cf821644724e6c5610b66097c10949838afe3d9a18dc31b1bd51e0635a87250906107c3c0497f8076016c43980bf17d1217e4bd885e84af0aac12b497d87ae2fea4bcc5e1155d244e6958e3891c732f41f848b5813a3a32443ce6d1ece19ca438cc6f184920b62788b7e9047314420f8c588fc3158c3cd47c39e16376413a425d855609723dbc99f17ce2744490478fa0b240f46a8477b9f1e4164190427195a209c23a3c3b517b51c762748b308d9316ec2748981074a2732263c4c70a450bb607f82ed0e8e40b2345c4930b7610ec2a846658c962e9a31dc50d09fe253a2ebc8c5120e03fc4b945cd8c2e186447a457b847a3b9c1b583390f7e19a22adc2bf0c52139432581430896199485985bd0ec21d943bd870f0ab642ea2b7c9830c6e276a2b6c33521890b6e19882da81df18c430d80ef05e515663258c8882270b141a39149022515463258cf48a2b0b147734499887612620a9c63502a5144e21f8adb0bd1134e27784d28a0b12ac6b64503858a0d6477344db8c6a27b419144d3889e2dfa248c1651bbd11de2b79024881b25fc364437d934220da0cacf170b6e175c82f415386b22b9a082c01702a604140ca437b8ada2a921a7c02f177500860aa84f11e3209540104317842601c2176c14309b5079e11e827082b301c40ac82ed1a460c5c2b1837b0c4a18f43cf876306a2193c326871d03ce0df41a78b7b13190d3e03881591a46158c1768317069e147438e837b0c4a18f43cf876306a2193c0f3837d139e1e3c44380f91e5a122c50282ed02b2348c2b1837b0c4a0d4432781e70c6a27b448f437d8c6a27b445441e780e205641768d23062e158c1bd862506a2193428e8ae9118a079c4c9437b85da01c40ac8d23062e158c45b871d12fa357c19c851d227a26221a7c56311f624043c18625092a2d7c3b88ba50c9e13ec4838c8f11d50c5e2b1892f126612545af8ba50c9e24dc4f7890883cf192c69182ed11ca266409781c7092a23a45018b8509a62d0a0acc1e7161e)) (q (ReplayFast.packedGroup 6 0x70c0a484a10eb21d6c35a86951fe61c448888ba302d9052623e8148829f029462880d7071a02d462a80e918ae14bc0a4ce6918b103ce0748c57016a31541ef80e918ae02d462a80a518a2052462c852f0216346c07941499cd63af469440f398a63164379894d17f2438a052c0e918ae02d462a83cf01f2251423d847f08f231645ce810d021604840df8be30a6e23bc45680f31d7a0144294842f086e0292079c521129a054c3d5890c813b1c4434a86db013a11ec23f8c59173a04845f185370d0e2f241fb82ef18a5027638886950eb61a3c35a809f0942314c29b852f17c6316409082ef013a2e72074c46d01af313c05a8c550002042c065ce850d8d02d605a8c4f0196314c000810b1d0a03461fd8b128197000471640bba276128a05ac001009a3bb445a8443156a10ac052409f87aa013a04ecff31791025e1ea847f009f38743884039848a093c1098c08803f0efc628400b82522e72000c00b16260334621803918b2013c5f180bb18aa121400f8c410002099c60c401f80c615ba000c00b16260334621803918b2013c5f181a10176315429984150002183c3058611016a02745268205048627e418c8bc9189a01841b28d8e801702ec62a83ff189e002c05d8c55013e0fdc00f404f8136027404f8a671626002c05d8c5507fe0fdc627801f9ff6314a005c0bb18aa12c4005801f1792013c589816916c2025c0268828812f0004258800b003e2f240278b1302d22d8407480390f8a3942027c039000212c400f87c51792002c0b180cb17c605945b080e90ba1007e00581630176315401c8c59082a000404d80f3134a056c626831f035a310400f8b13019a032c6218be30e8614cc1b286db039d007e000800b02c6269462680f30136056c18f8c41007231640d680bb18aa105405a8b0f1351002e05d8c550072316420a80b500162c4c0278be301a2310c04b852f18ae035c0948b9d0292442400f8bc8829300d402f86bb0d3e02541538072803f03446218485003e1e8a06bc03918b200040d581ad0291025e0278be300162c4c01c8c5915b22bfc629404f807231640d080bb18aa14cc05a81cb0072316405d8c55090a053a005c0bb18aa00e462c84150002121406680cb18862f8c00582e9189a0d940e683830da9002e05d8c55007231640658be30a6603346218485016a027c5ce82dd0db21b5436e86930f021d144bf800b18a2272462783c10afe317201cc001090a02ec62a80b500722f8c0b3804f189e25fc01d868f0d2a1b0436d82bb1792025c1ff90af03962c4c29680cd1a56310c2588365028e313407180d6812f025c589804f189e2b4405d823518a90aee0278c4f01760aec0008c5501e62cec3524097809e313c05d803917c6315404d80970d490aee15d8bc902c6013c627800100722f8c0b384850176315405a897f00760ffc3478695215e2c4c36086db019a072c621852d06ca34ac62684b105d2051c0718b9c8577013c627800100722f8c0b3860f0c16184424280bb18aa02d404e8a4d12fe0ffc3498b13019a2b4403a8c4313f23fb46208c530822250a0fdc3f7071e314a0b3c19f033a052662680d785d22e7204bc16b08d102263b38bc8809f00e45f18e6b18a2035c0668049000230640fd8214807300e46278097013e02745358c430136299c58980010c16184424280bb18aa2934388868f0dd60fdc629838f05de2f2402787a302d22d84074804d00621a641028c091eaa3102027c001013a025c122824f0492302462081fb009e0b341214039813e027404d8a671565007e000860f0c16184404e8a4d048a09244fc8c40801712143888b4280030c24627814918ae059c58980cb17c602ec62a8537019a310c56d8485016a026c04b8a4d05763144209808918ba0a0c4e4800b1d361cf45ce8001006e00e44d5877316c23024626819b01ca0bc45e48de30d32132400f40898176315415d8c510826059c589814918ae032c5f180cd18862b6c242809f06de0eec0008401189a19c41e887fb011110064d58a9286df02ec62a82bb18a2104c0b38b130292315c0658be30d2e1d143ea430982ce2c4c05d8c5515b62b4411ac3f30e55059e04b809f15b602740b38be314d6310c02f84fb090a02ec62a80b514960fdc200840307fe314c627838f05de2f2411a8c5d082e0a0c388868f0e661dcc2e085bf034a3cca11acadb017631541fb8c5307fe313c1c782ef1792440c4ec8841012e027c04e816717c629ac6218485149a16b42d48c410c2609f4124866b06122ba411a4309949a0c1c1848c4d06de2ef20b3c0350292315c56d84850176315429b83bb0d2a1b6c3438bc9167e313c1fb816688d311a45b04ab3967e2c4a414c3ff189d052656d88290176025c04f809d0576314406b8be314d63e4c71e40d7962602ec62a848503862c3c06b86c50db20a94388868f07fe313c0a4833b8d0e0fdc5e48167a072314a0a4c05f0176315420980b5149614b429a8d2b09620fdc2018c5309962f240b3819b039205243b9833b224d20a615d8adb090a02d45688c4f1052016c01b8ab2905302ec62a8adb057631445688c4f0826121405a868f0d2e1d1421e852d0092032c5f180cd188602ec62a8413090a0e0c6268829159218146294ac987ce0292414c67115910e0e19c836513560e0c4144ad198a2121405a803b00b6) (ReplayFast.packedGroup 6 0x1bc62883f718a601b41c7808f17c604441779103179212c40728a0282233154628841318ae1ec462c408f87ee314c05e8537011e1d0436d81cb0d0e06845e482ef18b103ae62a80bd006a2d841ff8c4f01d61c44347869707ee1b043a28c5300da346c6288413087a14b40888c5901ee440c5e484b10dea03945f141118f5e1e040058be281d731545668b7681d3032c1cd8be281cb00d45b0816901ba1a3c34886c10d3603940a340e7884a0e6a072c03516c205a400081a7034a3164626842f150a29a40a740e38002397c71c90a68197032c628803516c2000405f80e30d1e1a5436d80e502c605ac58990cb0dce21542658fc918b21e045ce81b71d6e2ad411e832d1a5d03962128001088614b42a281cb03423162071c0bf006a2d8401b8c5100b63f241eb838f18b61a9c0b640cb806a2d845e480dd02ca066c01b80bf01961b6436b86930d86016c0a3809d1f91032e05f803516c22f240cd8165084a00046fa81ca814b00d45b08165014a315a048c001156a109401a8b610d8a37840488c4314f60a541c94091806a2d8406e819b0d8a051c2588001156a024462e80cb01ab342462840cb83360184210800e81230a5c1518c4301223132052c03516c2066c7318c55017e434413b8c59189e39ac2928c5109620f543b3409d89621492049c1c3006a122c09c4091818a3882022c03516c206fc0da81bb173a2f8c5e4816505b900e63528c54806b00e401a8c4f0126011462884271a4a01146288035012200e405283971e7e1f42049c0cb18a901361f98c54807700ec1dd4045806a313c0488c570072029429683cb008a116c279847101d601345ce847f21fe1d6439286b50f0243547f98c5904d6314a026c0a5008a00d40488ebd189e315c1e580390a5a00040908bf917c62f2401d80bf00b61a5436d868701d1011601a8c4f007200047428b13063a000401c8e851626011462a83b30122315c052852d01262e7423f804d104615245f1809d22562f2204ec7a50d0d024e0488c57006a313c1e580390e221a3c39286f918b2433c06a404d8072024462b8035189e0f2c052852d08fe39dc3948d210eb63fcc2528bc902b2039c41b4045806a011462740358122315c01c80a50a5a000401a8c51012631543738b1300be01346298419013a1c4405b809f0d1e1a5423d847f0db631645ce84290a9206fc5f18687179201a479e80b3158209ec4258c4c813b00d4628809107aa315a026c03518a2024462b83d50122024c62a80390dce2c4c01a8c51009a315c388868f0d2a1ad436d875b013a116c08880e501ce2e745e4847f1fe502760488c570072029429690ff09422e7423d80e50242316459d80e2812700d404e809281c72f243438be2813b00e4000809d071e314c7668ae6813b116c628809118ae0f3c071809d162500d601a83bf18a900d60718b13006a0e340488c57014a14b41fb8c5300da10b46848e9b0002105420b8c5918ba145c1fc83c68123024409e8dfb189d04f60718b13027a0c720bbc5e3188504f668d809081c7000401c8e848123024462a8045189e11b40228c4f012700e40008ecd213a07ec589409180720244627846d0f210246052854f17c6151462c80bf18a20f3401d805b03fa1a3a022c0cb007329340528039162600040228a16807302940b1852d0072313c0488be301c6315404980b70e2204f434a8c590db6281a071c0e3179202445f18039189e02940bb857918ad05de03480b702c614b400083bf18a20f5438886910d2a1a6c36d81cb21a2067c62c8c4d085217cc528814f988219f462140e381222f8c01c8c4f009a029429686870db21a4c6ce87110126038c62b83d50a123142071c0a508da151484e8c59024a0e345ce8c5101c60842049cfd51cd62dda048c039189e058c052817717922cc40d180910a92153c62c8c57134e1adc3619109096212cc2928c528123024462a868f07ee1c446298d1b16ed024635a8d98807f31741418c42807302dc052809118ae024c5ce803f02c614b41ff8c550a9e2f8c0ce82dd17021b643498df318b6178c01c8c428127053c048c091173a024c06acbc9014a14b41ed87110d2a1b6c343812117c5024e0488b9d01ca058c00081b702ee05f45f183ff07f631546298ab5050a31642658d83047e34ba048c09108fe10746284091814a058c06a8729012231441fd8c531a1212c40d68bc90346024a0d6cd09014a29340be8fb881ab058c052852d1a421b6c7f982dd179205dc5f1409187120f2c01f852d21ae1be41db90d518aa3164048842118a6152462e8be317021784621824901a90626526865e82db178c60c414f824a315a09ec7110d2a1b6c19d400d8f5e0684063873f0e82003434986db0e2244440e78b13055230246d68c4281e70004007828118ba295462640cb8002032a074ce85162502d673d8c2c814b03cc00080e9016a02943e88125173a04f46828c511f9225142418e3918b104f60798001016a3a1462786c718a903ce07980b5189e04f462a814f0d8d04f6079813d029f06240c58e58827b02d409e8c4e8293397c7e4413d962600041fd8eed116a2ad462940f381d2029425740e998ae029449c86310c91035e68884291d5e38ec82040b5874e029607c845b016a31540748c57014a31440798b9d07be030c06b838d029e042c09e88ef115a))) (q (q (ReplayFast.packedGroup 6 0x342029c06902c6007c0008149010900e662b800b18a6019400f8c4f001a106c0d08029007100fe5b186f48053007c627802907ba00ea014c01f04f600d4627800d0386000401f8c51084e341401480b300a604d201fc03516c2010c043805b0d1e002c629841b0766311c3c08b9d007e310c2f0856b0075014e0058c53036e438c044403f80020a0413e8283189a310462e806b1c7d00ee62d85e30bba00fa00fc1c3006a04d4526803b1792007c2588bf902c20cbc512865e803f0efc6288053003e316c01d8bc900da002c629838b017e003420d81a100ca1632036c1b700d2000413d80b3085631741418176803f0f5c00f403b817e00d45b080370076002c629800d0836068403284b30dea1aec360869f012a1b5413d81c906c60aa462185e3195a02d412280731625014e01d8053179201a403681b7010b002c629800d0836068401a8b61000200dc05f805b0d1e1a543928723014e1b6c13d81cb0166109c628838b21aa13f41f4406d801a00d45b08b9d006e02fc02d868f0f02007a029c00d0016314c01a8b6109661d9a01dc03516c2058c0b586e7162500e61ed80bf1b1200ea006c00d038600d409f400d98b2003401c8b7718b20004866403998b20004866803516c200dc05f805b0d1e1ad401c8793173900e662c8039008a2c4c0248067128a0034628800b18a610641c5803516c200dc05f805b0d1e1c941dc862b0d26122c0328001149a292c52781bf00a6066c0b3819f179231340768a5505e231746f18571006207bc33d80df01c21de4226405380ce002c629841900ca00043b9827b01e602cc621843718ba07947ba8c40808b00d45b0816b011d00e600080390852110c627800b18a615140264039989e002c01c400d8016314c0008e6b189e0034026403d93c21482006c43316f9002e68d800d1626002c5f1803516c205ac04780cb007900360058be300a6313c0428c55018e0114216842f18a2316404e83c9034214cc0e5816300190116075808518aa104c0298c4f0712024c05284fb00162f8c063803516c2010c1f38a4b149e21cc623868f0e4a1b0438a862b008a14b429a80f71792018406e819b02ca04040a38de10cf6371422582bf0aba3512022c08518aa014c62788730d2a1b6c20980a500162f8c063806d006a2d840008045016609ec05c8bc909960bbc295802d00360e7454886791de201f205cc061033605941f640a580162f8c0428c55018e014c6278c59034214cc04e81cb02c60f64006409d80a6313c36c869310e5024e0298c4f079203aa005c03d01ce3154075803d0016104c01e809100a6313c439868f0d6a1a4c0618001042231642a380f7022a2f2413d8061034636a2048c03516c2036c005407f8422120c35f872d1ced014e01e803516c201fc5898d1b18a2021462a808f017a05ac0b48be317922ddc3fa868f02522e743c0805318b1021601e8d1b084a03a203fc049000201ec759838f224a0ea201ec07f18b200f45898c5707ce293409080a5018202fc62a8c4317c6346c73d8c5107aa061423d803516c21b9c0ac8c4f08ba02ec37c407f885e00d45b0809d1792037401e8b1318ae000405c8c4f012201fc03e81630036394c13b83f10d5e02142588e66812300d45b080b9189e010c217809d17920374030803d1626315c00082450122006c02383f1181212c41ed876717c6045413d8239188207c411986ef0cfe0e2407540918172313c01e8b13000201ec0b1809117c6061c06a4091806a2d8462b809d1792037472986b3033609fc62a8091037e024a06ac335031102e601e8b130002293475988411a023b3204ec03d1626000405c8c59013a058c75c8b3a813b027462a8c570172316421784cb1ff6313c01a8b6101ca2e7406d8e530d5e1c9486b80d481cb02e462c803d1626415c86740b987ce027462a80a58186048204ec03d16260f9c0008a4d013a316405284c50172058c42a8121018202fc6218be306f209b42a68b98817302942668a4d000200f4589809d18b2315c05c812d035e1b9c5f18285189d02e605284c5006a3cb4000803d1626315c5b080b900f621543738e4b002e313c0ac815b08ba22cc1968e5881732934000803d1626027462c83e702f22f8c05f8120814b2934000803d1626027462c842518ae00d45b090cb1ff634241f88179189e31441c38be308ba0f2c145409d80da132c0dd82ef219600b400d856502fe360c03e8ef11a0e2a446db403d98ae00d45b0800100de00f404e8be3017205ac09e808f18b202945e484cb0376149455a8c4f08ba03945ce8e8b0a5a03da072c4cb219e0584197823f1d8225d435c40a5813a2f8c09e8c59006a2d840b5808f18ae03740cd8093037e02443598e53014a313c36b85250d862842048c6d90121027662b806d006a2d8405b8d1b18a20f543888139179205a413b80e5011e0274627413987ce04e462c84cb0e260f9c09c8c590996315c68d8c5107aa10bc05b8c55011e058c8678d13173a14b40a78c5909962cec01690ec829f104c3c08e12827b0f9c09cc0b70243315c629803516c200dc09089b318a9022601a8b61036206dc0448be2824300d409085251e5a0e9a090cc57006a2d8401b8c4f07b6016c34787250df203aa088ce1d00b503ae68d8c50811f31544148c5515aa346c0758c5718aa02f401a8b61007a) (ReplayFast.packedGroup 6 0x23e286808700860ebc04481eb062a1dd43cb808f1be2256a047c5631b81021e02184e71279010e02189c712b5010e2b1850d1b821e6431086150112235c30e8087121e07ac18a804306a2282445784e3129e0cbc7dc89508113023c0448924811f021c0ab890e81130224043890f058a256c505808e811302244ac8087121e0b14196861b0122254483f8fb9058208f47918c7f012726840ae4091810e243c1968e59058a08f47738f23067202443df872106d60d9c45782a5030226da048c50d1ee2191c2de894f098a16d2044c0870332243a043c8f103d6186404380890c36024c04b8925060235b4048848b1b761c0469f876301320c543c440998a1a0ad481790b103c6070c203894e812f02243188093010e143419e905311ae0cd40fa90c5129e406c8928951127a18ec1818f470c922514436848b06ee162a049c0890a1a22bc04989250efe1efc2868df105c62542049c08901220afc6b6848b0a0a22bc49e82d3128902461048cbb0602169410688d7056a30540c740898a1a256c2b1900d04120564286895b0ac64034104808900e22492044c50d12b618842b1863d0f421c843cb8707201a082419e8c1d1ba62a9411782a50121021e2868087124a0cf4044895b0c42158c31e900d183a1a245628209045e0a9412388af0123283446b40898a1a021c492833d0462258419a90c50e5d021e26b808706623964044895a810f143446b808709ae186c32f833312c1023e2b1850d065a1e6c2de9133124a023c4a88091175618047784091865a14343cd85bd0c4218f43d0872106ce0a944df81e6811f165428640898a1a23c42b18a2b2019021e4ad8563041a4032042c30105b501fe1af872680f7171c2b085a5180101ce104815880db2aa41e68a9e80d330141e68bfe80b703fc2314053874a2512027ccad0bc9013628d85d314c9011668d8946808713ac83c403f91d20834483403b958628ca01cc4e9172900de0aa8e0e804718a42808447091a192c30b8c8906ea15443d48b9f0d1a067c063874f082e0a3c0118486806b141c498402981fe22f200fc07704e9003619e87e0801713c43294001806a315400f80291a4a006c0068c4f0016314c0008a4d07f600fc58940358016314c0068fc480530034627801f0016314c213804c801b00d45b08037003e0e341df8d2518aa103c2198c59001a1ec462b400d803e0e346928e351b0e00345f180910252007c2198c59077e31540618c5d081e15a40058c5300ca2e740d580390052310c14186808073030c62e800b18a601946208289075a3fc2014cc5d003e10cc62c80c30ad200345f1800b18a6019401485db189900a605783731d4609841318fd919921f0a00fc00d17c6007c62883d50072315a00fc01f0052002c6298c51001a2f8c526804f030a2c4a00fc02918a2002c629803516c2007c62a8b77006e030c088401f805200345f1801f0016314c628803516c200040948c57013e0f5458990d50dce1ca4627875b08ba128c7258158805300345f1801f036231440058035000200a401d8c5708f6316402281ed0086315421487131d5e3cb4688884f155a04740a9884516b62b2a021c00d17c600a4021404598a200ec62b847b18b200a40068be30a9231540068be30087002c62983f3189e0fdc3548b12807700345f180398252007a014c00d17c6007c0948163001a2f8c00f81b118a2315c1ea847b18b201140ee802916b6010a014c015001a2f8c00f81b1005200ec5898c55009200e4627404598a2315c23d8c59001a2f8c0ee8c5118ae0f540068be3003e06c4021801f01e200d45b0803702c600345f181b10016314c628838b00ca2d6c0148b1300ce05e401d8bc918aa0374061803900b6313c34783910cf607bc018404398ae058c0068be30132344406b8521011e20b40bc8b1280773abc1ae8a62805300345f1800b18a631441c58419011e1c44389868f09621c8c1f4401f806a2d845ce80db0016314c6288419001a2f8c000801f18aa00a46278fc900fe010c62c4029973a007c62a8c51005200ec58940438a9238e201dc00b18a600ec04b8c56807702dc01a8b6101b6002c6298419001a2f8c03280010a9e38e40718c59009e06ac1eb803b1b3500a65ce801f18aa00345f18a4d030a1b9a00fc00b18a600345f183f707e62c4c62780490d462f240618439006a2d845bb80371b4a016a006c001001a068400f8c55008a031c2998b130052313c766816303961b64021801f008a2c4c0148c4f00921422021c01f16ee1a4c00f8c55018e00d48108b608073002c35240298016314c026801f807200a40058c53003e313c01a8b61008600340d083fb1626014c62880bf12fa1a4c1d2805a80a700045268d05003600fe72f807b16562eaa01cc03516c2007c6278043001a002c6298039179203740b284b3007e040a01cc0bf00a601a45ce80390a9614b4014803516c2007c62780430016314c006841b034213ec03283ed1b52058c3498bf900b6133c7e484551a0901a6029852d005200d45b0801f189e010c0058c53001a106c0d080650002036c74583fb1b36058c589848318a2324c68240539dda00e4014803516c2007c62780430016314c006841b034201940298069017e36a4349805b1be63f2462d8427078a16942574069989e002c6298035000228540ae801700f6)) (q (ReplayFast.packedGroup 6 0xb405880af1dd210c41b080b7015637ac3c285af19d900b609681390ada00dc30d802d0dda02dc07b862d1736029c47140f78dda017c031883b163e018c02f86ed02c22b8c5928d09125a02f62418082816f00dc376812d02720cd466180b71bb609d205bc05f006e018c593812d19862c9409c856d027a2c7a016c631005902ae0968cc3027215b401b806100be2c14583813d15f100b62d6812d198604e42b68037066a186c02f8d091ff60fc4471802d027e058483381490106053c4de8aed168e2cf407b8481015602dc41940ab80ca138c055876d0a720f2405e888307fa287205ecfbf017a20f20a7c08300be04f45a5848315dd052602f8b3716662b94241886b10f213fc432413f825a330c09c856d006e018402f8b05160e04f457c82d715ed04f63318083111e13f4441412d8ada00dc030805f00c604b40dd81c113ba2bd42d68d510a4104b62b68139006e3c5468c861b13ba360c6f587db0056184c291805f00ca02c421b84330ac204b44494139847a00dc09bc05f00c60c0c58e412d9d76087458c410d8102204a05bc88f067a247a041c82f10f20cf440d40378ada00dc0308065104221f44078b110e1a44943ab8ed110b100de0418335006e15da041c083016e0b1479140b7866a4314892806100ca02dc413888310c23b443b2870f01d72c4440940b7866a431489280b710fa02f60308065168a1d9438780bd102a2c4440240bd80c201945a287650e1e018c79488191122205a05bc06100ca018c419887b123e25ac6078f28815b141c43540ab80c2018c6d880ab1062220c794881c815736c46a6806100ca018c5a284bb1e1e209a041c181076100ce019889700a712b46b6403380ba00cc4428053015a2094195884500662214029889d10ea22140198053016e0194030888101562174768875f0ede1d9436984d906c6020c045805f091a18a45f78f2f1bce204439a8489039102b603280610066221402988810156217476887650e1e02b205bc033110a014c44084fd10e902b65888810815700cc442805311020184032805f1f821f94055875d089621d2055c8850066014c4408065038602ac6778874815700cc442805310221d943878b11055e2092042c74d015502067928b1080a735b402e83050956014c4068865107a21440408ab9103a2c44384874b130102066b684ab10a220f443280bd1105014e6b684ab09160184032880f010221340298954810301741828d6d095602043b2870f1622208455c832b0ebe1dbc546848b00c2021443082b11ef5021627e844b00ba0c146b684ab01021d943878b1110422ae419586d30ec21d54546848b00c2017c39a862f112635cc3e788491f023d82040c06100ca3b44677884c8067018402f8085112e186c6b68033120212ac435883f12d642c43ee87351aa62602019c0330c36020465c90b1015a1f9c3eb80bd0f9d02b627884ef0fa502061959121010221642728d6d0916018402f80ff0e6a1b3c3a584651672014a040c8131012202c05e8806806732ec05b861b1ada191432190b100c2017c0318033163a2a245e54033a1622c5401980ad069a2d6c8824033962a018402f8081202600cc5ad815b220a2bdc42a90808103018402f91011a72115c00c815b01022bda05bc61b216235b419882b5197619142d2902f01b204340d98f8f1832018402f89a104ce056c57b408580c2017c09b8085102203ac4128b110e161c3439886d103be1f94272873502e6217407c8a15016e18742778d270ffd02de1cf8065016d03ae19583490b8a21d407587e502aa3b0c33783250b5a19d2075c81100c2017c890885d01fe31f439a408580ba03ac09680850fd104b630d90b10f9218b40328d6b10162024364880681d704e4096814909ca052409f813d0c5a35ac030805f103203fc39a8d5301d504fe316813e829318b409e87cb027f0c141a2413d96220afc3848d3f1cad04e6316861b00ba42c409c813d0f8d04e66bf84e500c2017c09f817302721b3a09fc62d00ba03fc3f7813d860a0cc41a941398e9634fc6b6848b00ba0b442fd8461010a1fba075c62d060a0d1440b881901d6206a09bc06100be222c480812d0fba04dc3fb833109d644844b580ff0e6a21ac41f86cf0e9603aa09bc901025a1f746b6848b041a35fc030805f151a25ac07f873517e21b3a096c61b216104864188839145e20ca08ec49f00a104561a587e2822300bc10a410d856a09c4817402f805e159c11d81078b66218c2db4101830e3e5207bcaed08fe2d1a079c20d227e232486188da81e31f047238ee281db0ccc7b040eb891e32fa074c98912320cf449740e7930e1edc4c840e5841a237a070c023093e0382071c635065a383c1ac8df9191e06ec4d6867481c3352c01140df889e285430284d481b736ec48f40d789223cba06ac5630c79034623582ec8197084c61340698bf201a2061c4e50ea21cec3a486d30f521dbc0ba40c1821a041c4468a8b1751007e19a801e817b0e9424c40978c0e025a05dc2c9131502e619a8bdc816f16ec61040b589ee273a053c1b90635029624e85f0813f11bc09b409d8666257a04cc64d0af9025e300839881230cd44f9408f81fe11240a187ab12da0bf2044c4e5049e09446f6408799ee0eaa021c6151489008e044850d010e010c49e8843062a023c4a880231289) (ReplayFast.packedGroup 6 0x203c5888820800f00cc00387f8806700cc106880e8067001c109889700ca017c1818f4718522c3479c8605005b21c40114007800e019401b802d00f600cc3ec87dd0f921f5c67787650e1e2c4407187ca806700b403d803700660204041887b10623b6c3658db11622038c40e4083806620d4016807b112e221426f806100ca3b6c0e386cb0da2353438f8f1309710206030806500be203440289011016071c225875c805b00b4442807b9be2225a016c037112e001c030806500c614b403d87e70fb2020c5a284ff0eca1c3c01682c5047a3b9c36f80b680f700cc01b806100ca017c03d88831072071c3ae844b10f101ee0308065014e3b6c3658d4d168a21f401bc03700f6204c03d8081112e001c0198a2f0f92200c4028901065a3b6c0e391210da2202438f8ef7017901ee01b808b0102209c19680331072021403d888f1db6448436788610e9603fc59c887880f7020401b8827065a01ec44b408b8102225c30d8a2f015a022c48f40ad912e271c0428081006602b440a88191db603fc367874b1672206a056c8970c36022e196808a810b020400387cb065a4484042408b9e0a383c25f8c8e810b001c01b87e7145e1f74032805f0fa61f5c3e78981074a10ec0424081811600dc44b80af015a020444784a701f20432040ca2f1202375c04040ad815e018402f80bb145e2404056896a817700dc030805f10c202ec38686d10e6a204a05dc03701d502be01b80af112e01840318edb0d9636c4588830f067202ec4048813017b3b6c3698777173613ec405848d1f9d02ee4e38896815f12c444b80070066018402f81210f9a13944028b110e1a1b4439a81731bae20aa056caaf162100de01b80a7806620d201bc037112e0184031808b1db61b2c6788db11e52208430d8f050332224c31382c5011b08f47918ee7098a0ce47de85b48117001c3ef4083800e0cb4041808b0f9600b43eb870f13b5022e44b806100c63b6c36586d31b621ddc794881b0a023f3c24689c71031020e44b80070066018402f87cd100a2054588870d0da21cd44e3882a806f225c30d80070066018402f80370f9a20cc2768f05102a2014588870d0da21cd441584a701f213ac0b94037912e00dc196888500f713b472c4037904201840318f290e1a1b4440780070fbe018402f8735112e001c4428859095a19da016c0070066018403187cb1e521f32004c4dd0975001e44b80331be2020c004861b0c620b140458037000e00b465e808c805b019402f802d06062cba016c009005a0cbc03d402d80c2019401680070c3600241628631197a00dc041808b011b16bc22c8cf2800f0024045800700c2019402f801702a20234306830317ae2bdc2d68e17014d02360a880ba806f00dc004408b8012001c0418303058a0cbc1938c490c62186c032805f00c631dc58e8cbd0dca05e463d808d182e0a1c04587f7041a2402046c06300be2c740238e170116223c056887a81070ef40044037865e13dc72c400980120c0c030806500be2cbc01b8bd6805b0c0c5eb4009801200b427d8007015e020c04640af800e1fb440a806100c602ba041c0bd000e020c58a8009005a10bc07b871b01ea24fa07bc06100c61c1c7948820817b001c0418b15001200b421788391002209c05e80f586720b9442b40bd80c2018c3824083801200b435c806100c6020a05bc30318f502be1018804811b018403187ed0fd620046e886290fe1022e0e88c7880f7060472c402d811600b403d408b80f6022c2d780070c363bb43c288b50c6227e2045c5af00f6001c2d6861b210217a41218d8d0f0a18c47c3407b811616b4045800700c2017c2d7807b160a02ac053407b8116001c58a808d00f60a44656407b8bce018402f807b01562bc40578b030a622212057c06100be191457b40ab884a38a203dc0070c36018402f807b030a224c79c8af3160e15d457e408d811616bc003806100be023458080a78bd242046f2408d811616bc003888500c2017c29985e9210237946a38af0811701840318bd30116029c5e8861b011a2212053c425178616cc27884d0811b1bb403080630a6606145e0408b80c2018c5e984310b7a1bb400480070c36018403181851782022c2998e2917a1022e03080631066223c48f8b970c4e01ec4494009911218b40048ee081070c0c5e540098012001c041808b0ce2018c0308bd50b66018403185610ace224c79c8bcd0aea41645e3408b9dd218b430d85ad1aa2070426391008107002431680070c3600b42d68cc31aa2085c880402d806e04da004c0070c3600240168a23000e01840328063179e0a6c2e481e8806f186c016c17f20b90026316861b00ca017c0318b2313ba00245cd8d510fb616ac14e40098c5a017c03280631646277430d9101053606e410b85c90e2d001e30d806500be018c01b856d027204b40168b2313ba001c5cd8cc320ce029c07a866c800f02ac01b802d13ba017c0328063164604e40038b35208e17ca003c065005a017c01b800716a215b409c812d027a2d3a003c03700be0194016813913ba20ec59a856d02c22bac0968b4f0106120c5a08f6700be01940048007011602342b4858f16323a9c10c40ab8ada04e401b802d025a2f6402f8065016227740b08aeb169e30e459a80ab086a02f45a040ab80ca017c5a7813d16a100b609c856d0c36)))) (q (q (q (ReplayFast.packedGroup 6 0x561a78d24802701e400a86010bfe009c2f18b59084e004c2f08593052632b418b8114804f004c30e861b004603341d38b75095e084c013806f02f62b0c0ac807d026d033603c8d1b0c36289a03ec6590cb6077476e8ec080f3008c30e807900fa0e9c61e407d80f2008c30e83d30b8501e62f180230c3a0e9c036c03b00d901ae1f183db153d019e54d83dd157500ee1eb824a804f009c011861d007626e41ec91748077186c2ef85a7007628f403385870442295a033c0230c3a26ba01dc0cd004618042ff83d307b20f7c01d8c3d0b3201e41498de514fe0dc414c403b819a186c30e8e0b153601f450084af003639a467040278046009c55b89c1229a382c08e40278c36166c08d8206802b019c00a806b004e3e9483682ff002a01ac01380671f4a41b47d080710075045632d82ff00760acc156811503ae0dfa01dc61b042600ea09bca8707c22a02096cbad0ee904761ec8a9e81eb076c81740cb80ea01dc28a82c515823c8c4e28151146100ce19682c5047a00ca05ec2df1fb50146028804d1be225c2028c04d12e2216c31a9029060616940288963110e174c4b783b5017a309c1a78f8319c600042ea8979203102f647a804d12e240a42d283030c6a221c4b7805112c60ed405e89f5122a0afc4b5885b0b9a3b842e4835f137632cc3c78001043e15cc64386e30e4e119c4b440bd92f6032a052c6350b923e7c2d380f4809b02ec3d087210f3e1d8c0268051017a021407b811d014a24044518a0511d9047607b804d017a02144b5892b140a22c2052c04d01761e5c37e808500a202f45468bf301fe029444f8503023322a405cc0731b75029605d87970e920292048c2cb13f9021631a804d023202142e4867309f63b8419c80bb0f421c843cf8763151a03dc048896b12560d9c1528f930872047429c40859dc20d7c7cf85c90ba613c42338085016602e403f409193de18d477083390ba602ec3cb8707009a03dc4ab822f0122126c4808e65123d02464f781190c6a172433984fb1dc20d7c2e980bb0f3e1d8c3cb86fd009a2a340968439085214e4048820901b504b64f780f70ba6255c09686350b9219cc77083391f3e02ec3cb87490ac601345468f9300fe0a94131842f0a1e249c202845e825b18d42e4867309f627bc7cf80f501761e7c3b1804d151a18e4096891f093614e421c807f1846169a08cc6350b9219cc27d89ef1dc20d7c7cf85d301761e7c3b187970e92158c0268a8d0c2a07a421780b3026e04643ba84cb0c9e17b42fa891f122a242c3b884610a72070c07c8439031a03347c94137809a27bc31a8ee106be0ce42e486730ba602ec3cf87630ac62a345c685c903d210bc07b84fb0a46132c48d849b0a7214ec21c81c31f260a946f2850f031a03e448488ed218624ba096c64f025902f624e80bc825b02ec3cb8a8d1dd5046605d87970c2a04da026c12d01761e5c02685d3127618d484b84f5066a024434e8fa7002607540598adf00ea0b82026ca2f0c2a01344298329103e2c5c3ba404d8ba624ec31a9097025a13d45178a8f03aa02cc02689ef1f26136c066865b023104de43b8774825b05643048212810302041a141218c9a43a208cc1931fca065a086cd370c8104264d08070820327a406d40f7862e3fdc8498554810f021c50a40f58bce19d455f867281d7260c2f440db81b6240206ac51f0de101fe7fc807f0bd1010e2b1804281370c0c4d1404f809e179a010c09b1b1a40ea00ec0bb0f421c843cb87490dfa158c18b821302b20cbc4a0801d14260ce407588d301aa231c4fd81e101f2070c16a803f0f6a13ec01040eb8426056401180bb0f2e1d2405285bb12f6095c49540d5919a233c4c088ca818302ec3cb85630c2a1dd428e8ba6817b127c4b540bb8176158c06a86251b82262205dc0bd13de02ea05ec5630c8218e449c85630c8202f47cf89ef09160354311861f081a11dc0ff912501823cb205ec5630c82370424b40bb8c7218247cf851903b211042d38a0e816f084c0ac40af82962a5c7e14043808617b42fb8dae800f001c1f640ad800e176a054c0070351003e003800e8023001c0084095800e0252053c56106b5024e054821c806b00d449b408b84c60402042c33509e240745dc8601145a19ca040c6450ba901ee6f8891319861774814406580a2264a031c63d0f2e1bf46dd88a500be2442030c093194d017e07f86ab05aa04647c8405da1820b5201bc99f145e265a019cc7f146a26844ff40098c960972003c00700121e5c03d4009801201ec0034009901e1c1c01980630ebe1bf437b803700be017410482d5059e03e42fd8a150102018403280090fe5017602f800700c61d7c37e815909ee30dc042832f00ba28540aa8ba1021e042416689fd0061017e01b800700c618741cf808b02b21ce4032805f0ff216ec205907f09c62212045c6f7041202043fc403780c60cb48908037000e018c3d087210dfa022c1048a3502b2184415e860f05a208943b5408b8dfa1d7c16785fb010b0184032800910f9020e19c913c80c71ce437b80070c2a019402f806310b2139c04187f90b7609642048775054a10e43258f931135020e407885900ca01843af8ed10e0e1b3402f873510fa00cc00587de8103017c031825a806f001c01b807b8ac601ec312886e80f718f40034037906a1e5c38381570067) (ReplayFast.packedGroup 6 0x3ac38d86fd00fa0b4446180f901fe3f344b840eb920a24841b1818320a6239c15f84ed20aa070c03e88c301d61efc4c386291ab613ec2a985d9091625c45f58b08820703fc17e40eb8efe2412073cc71130d037644a808a808312c449086fd1ace1bd436280dd1b76010427880f90282049c35986190c9e058c08184e711ba1dd2051c359065e010c05140c58c8a0312071c26f004503165b68b6e800f001c10040c1800e42c205fc007064502f60038cbc816b001c11540ad800e3ee2045c007203902160038adc80fb001c34e4079800e39c2039c0070d3101b60038cc680d7001c8914067800e405a032c0071755018e0038d1c80c3001c309404989ea12a42c089d103ba02d42378f9908a218343028049208606442db84530aae09043ed4051927e23a2009c5d50045003647e800d00a2044c48e800d00a235b4245802300c236ec380873b00261a0c4b44013800e004c855805080c3003402880130602082410688e1031e1ab40458c6080a324c402888fc80bb032c0fc405180a237c4006405180ba0034009898d10fe2384011897700c2264c892821b00a22a344c7843b076a16841f240618cc22634011800d12ee217c31484931e8e271c4c78a8d0e8e25a202ec20d055609140098061132619944ae891d065e0b14114806300ba259a031c20d0556186450d8d0280c3003431889ef1dc2247419c9052801b001c0098991001a264c042912509b501765698b2c801b264405d800d00c2001c009805d001a264405d87970c96185483f8a8d04521dd202ec00d132202ec02e80618f2e1bf4470891d209623f202ec007096e004a006c007001a3aac009400d80ba24c4006800700260cd434e89910ac625a44c6891d005e126c11e8515188a270a006c99101761e84390879519e21e5c38386fd0ac6004c0b180630ffa374c0068847018a06841528283084601841178a0d041236ec47e406380ba24c2030c33d20460c3c16181470d76025202fcdc10f421c843ca8cf10f2e1c1c8378c1d0ffa211c6e9800d034e0a24062842307410176003801300ba235418b899080bb264418b805d123a21fc00380bc80bb23f44c88317131a264407b8993002644944b4807109360bd2021c00720fd00f619782c515820c8485b823f029a02ca009c013007a37c44c8403d9172158c47e803d02b2082402f8968807b23f445c801309e6001c05d87970dfa05642758209008636ec1148f05123900ee0038f04802723f401d8013117226340e389c712d225dc07f805d21863234106891d1326038c470403b807624c2009c03b126226344c8803d00c2004c4c988b901761e7c3b184e5038e3c9c4bb406181761e84390879f0ec6229445381c7122e12545bd8bb5132500f601e88a111fe071c05d85630f3e1e843fe87630e42264c032849f140900f615f803d041236ec37e871b00c236ec38187a10175018645d81c70f0e1bfc0418992807b05644c8403b91fa00f401d899102ae238405d87970dfa412c48e403d807a329c01d899102b21af40d78060807b23f401d8991007a056410480f7132618842b1814500c500f601e89010076264407b89930ac630c41a3891f00e6403201ec03b132203dc4c98c67007a00ec4c880f71326279c19c8c30807b055c47e88e10a5a00ec4c880bb0f3e1d8c3cb870701ee264c2b18929123a22e44bb80c1057e30348068495176a05941268310807723f40898df1131a00ec4bb891d218603fc45c403b8a0a25a200ac0070cbd004e0ac804d042628fc2e48a2f1afa09a413285131785003e07388c2800f001c00789eb1cd9003e007802307b601aa007c0070076003c0098e6b1535004e003801305f6151401e400f8076001c009861b0c3a019c00a800f14e5005601d801500cf004c01ec0eb0bd5005630e861b00462e4402680070076005421986590c06346c2a2803c8077008c00384fb0c3618741d3803b00ce01ac1ec83cd17222a8c2a28a8d021a2de2035c0230c3a0e9c03380070c360454007c545095d001e30e8023000e003c1d3806786f60f6c1ea8a94801f001c011807d0bfe18741d3800f1c36029c5ac40158c3a0e9c011800f1c36088c52c400f80d6019a003c61d074e01f408d8133023a003c17d800700460f74514801314320f34510861b0b4e161c8a040078c3a186c0118b9107ba0f340098079000e179c5548223044e29748a58a42800f177401183cd07ba186c30e8b9100f2068421f84410a5a00545558283084604c4113800713aa28e40b1816b1c9626d200ac61b004618745c880150846106c55881170446297a00ac223002a0a0c13e8a5f00da29b200ac1a10a5a001c0b1801502b101e60d080bf0a5a122c009861b14ee29c42ee8a79084604ac04a86db00f2169c2878569015904ae0098a79225e0a245248a6100db161c7c7400f8c361874257800f087e004c5378227002a28da007c133143e06840098a6f004601b454a85dd083e2a840078d9d025627c4241813120c6274a08ec11d157a004c53a861b0446169c52d8587026e2a9a08ec0230c3a0f7408e41378c3a008c1e6811d874e2a7208dc07d0c36187408d893900fa046c30d861d095e2a0a08dc61d074e008c21f8a7d079a29fc4f583c4822b2a541e98a98819b0f4c011407d802617a42e380130bd6186c2d340798342073a013c0d31509)) (q (ReplayFast.packedGroup 6 0x15400887ad011501561968055047a01b2008c5610c6e018422280bb0f2e1d2437e87950ac615a404886210a02258c48c88fb08c2117c107868501fa40341d181f30021024602688e50e921bf42b4861512e6248c4c4890708c2117c15f820f0c4a03f46dd83a30f16082c008c55f0021023e05d85610c6e01842228085009a2a3459080890f3e1d8c3cb87490ac615a481284cd1e46239483e85c7045e022c29c84391dc62e3c047897307fa117a047c79f0ec614ec29c80c70f2a1d4c6788621205635e414790f50b7e03a43b480a9090d022e02680bb0f2e1c1c37e86391332247c48080db057e408c007893281131e5c3af800d10be28ec25a40858ac218dc030844501761e5c3af8ac7001a259c81281ff07ce020e42f84b480df2b1448a405b91a2412c4764041976203540594033866a022a018c37d02b1003e1048071001300c400780090109003e4618905008225c407f84e90066003c08d40418066230c0078921120a186402d899f0082003404c89868083230c02088e70062002449a8123087212a4482861900b6267c325850a808300c4004893511320cc40374033801224d40188033028a2372019c9051186003c490805b12e203fc019800d08922dac3d540338062002449a80ad06622372018c9970062003c097403180b600c40068997133e261c4828619001e24840198971224a156c4614033801224d417f800f1242241402d899f01a203d44614031930e265c482800f1242002449a8031118600cc11b8a4712e100ce01888bf130e016c4cb89050c32267c473868b0045003e004815712690026482800f11ce016c020800d0112230c30c836300122fb446e812101210026007805b010600244cf400f80660224047800f010608f4461805b008200341b1899f13be2fb40b7814122b500ce041805b0112230c020810d0e3600ca047c08300b6267c08a8041001a022446184df0c32039a044c083065e016c020800d133e261c5b586290112356c3df872106d2070c03281308113016c041832f133e019408e408380b601041b1899f12422f9c15f898716d618a42c28d5b054a1ee43df86fd0e0e1dfc6dd9023118608241178247141a239a02dc089132e016c04180a3124244940934083811224144f789210c9e0afc0478083051a2fb44618997120a24d462f8c9706d2003c78d408f8112265c62f89ef1242193c1468bed09c624d446e80831bdd016e02d88c30062003431a89710112265c77f84fb09c2008a02dc63512e20a340448997120a24d462f81c701fe016c3288eff09f6030c5aa405b92e2241407f828d126a02244cb84e300b6373c5f283ff0b3a261a044c08f118602544828a2f001a022449089710c9a15dc46e8ac31361025644c80a0811f028c330812b1241022648289710c6a023a037c2ff0dc10106020899f01d60c1c1b180311186265c5f688bf00de0ce41a0833f058a261c48280950112003c46e40958a0218a432584b10c32453c2ac8d61173e195c38d848b1272105c381836d1e5a03ec06480f9012a456447c40898062230c0448ee711cd024638d8dd480df00c41b18bed132e0da438c8cf11f5d01061b1899f006224845f389870082265c5f68a40808318a401888c3120a1dfc3df8d5b09f601bc6088141008101be01888c3120a1dfc3df82bf18be192c222844f0bfa25c484f86fb1b620c32020c10305fa27dc4b8403182c60374018403780c60852018c031006e04bc051899e8063010401880eb126901060188041126900c609b806f066613c444c8997024e24840aa8ba10122076c0828255006104be093892080df058c06e402b80560c2a007c3631186195444c80f901fe25c403789971f9a13cc01d80a1001d01be46180ff12e203e432a81c700de1bec3808d4d0ec604bc006898709fa33bc1fa853c825f1954796848b0a82037e21d802280df230c07f897101f2226409c8a1500de04bc87b8e5b047a33dc5d9406f81fe25c407c8f2d130e122c0e3865512420afc6dd8a410412267c03787770a7613ec3e281410a22219a037c92109de113c39086d30e1e0da41b68339054a01bc139822f1ff20c442d6858880df13bc32a806f02e2037a09cc8c3038e003409c8921028636ec1048987216613f4225876517161c84387806f06da1e3476f4139918603fc4b8812f0aee261c104899f1ce615ea044c65504a62f9436786d11a7e1c7c16a808906d904de1b18085810a24d2095c99f0a5a00dc31a807d060e02fa093c8dd09c624145618b4c8083265c08e89870cd21efc39087b90e0e1bf40b1890506ce0da40e18127124241bc7328dbb0082091c0068d9111ce22540954127932e04744c386690f7e1c841b481c3065e049c00681319b2204ae4c3844b132e19a43dc875f0a023dec6e28141025613dc6ae412b932e261c33487bd0ec61ee43a4850112e224e47a4845e824f04744c3812706ae265c33487bf0e4219840aa89fb09a603e44eb4127858a284c85b800d1b221e9a08ec9970cc2192c1b1833917ce0b1450990b7001a36440a08c5f130e377c3ab87a911ba0d8c330811517cd046e60f8920822f0ccc00a411586721452086c32d02c61bf41608d7d04122f7c4b8400998be239c56180430012230a075cc5f09da03ac01d88e711ba2b0c0048257118503ae48283631242060c15f905311ce) (ReplayFast.packedGroup 6 0x645c3862d1dfe3e7c1098023001600242f18a63015602fc01e83ef0996001c0c68c191aae031200ac00f0046002c00c8335224a43141d3807b16d20082007c0310032169a005c00b0ba618d42e489ef051a3bfc0f48337002a12f405f400b803200ac00a802f16b2172431a8eff00560054017803d00123b8448989ef0072002c567800f0b5e0b9c030403d8c1a30ea007c9ef0c6a3bfc005802b002a00e4132802f0062002477089130bc62b3c2d7806105ae3062005c02b002a18d4770802f1dfe10a400487b30b92002c2d889d900c201e416b8134801700ac00a803904ca00bc00486351dfe244c2e989ef003218342d7815f002e2bec00390f70062178c004809b1272003c257800b0442318a01cc02b002a00bc7cf8031001218d477f8ee11226174c15c80cf0bc6172400c90c704e616e43068f830d4e130423a803c805f18d477f8f9f0b923e4c03f8261085e3a4a015c6350cba174c7cf85c90062006401c8467224200ac017807f019e2d6413c8f83007b169c1d38023060600041118582807300c400c85a70012271c27c403597ee1914601403380d2008a018cf9f129500be31a84670ba60102015c2b70c6a119c5d880d50e4d008604080e28033173c3198d591fb240942b089d91a3601aa005c023074e002c60d8223181500266f88005800a0022007c00517d5002e5c88005801e006419a800b000a18e40108fa9056a03040388109005e04444e18077009608e404e81d30b4e02ba010c563004200340198039006a00c40028d750f3e1d8c27f802a8073006403e800e806b0064122800b000a265448f89331202167c60e900d03e2017a019c019004200c40078005133a21a403e879f13321d8c42f802b8e6e008a010c00f00660066018800b11ca006405d87990c2a00844648b2920f1008601880bb0f2e006400588e5062e00ac37e802100b500ae30a8b1b0259008605d87a10e421e5c37e856320e601d44634019801e00ac08780bb009200640028639001e00c42d38ad70046084c27b81170016239408787970dfa1854080802109c61dd45d68035001a3cb46168c07026641a44cd8529038900d63cf876309fe1cda015c02b001e18e401880bb0f2e1bf42b1800b000a008c2d38b87013e04044b385210d62038442f8ce707a618fa015c00f09ee002c7d5844f02162c2c57d802b1cb62e0a018c0050c720292005c00f065e002c7df804c8017003c1978163000a18e401185a30b4e02ec162915d0f3a1ba40188245001608f402e80cb0a2a08244db82a5045a016402b807d0dbe217c6418dff16a500c61628639000a169c01185a3001e0cbc1098065006a181c2b3877b0062416c0708542806300c400281570c72169c1aa804e806b055c31c80050b4e00c42d9823f009d00c6007832f02ae18e4032821322ba0b1400285a70046168c2de85cb007a00c419c90b90a4e217c46c803f187d00c605d87a10e421f840288936801f02ec3d087210f3e1d8c3cb86fd001e02dc281803101ee010c0ac820901b636ec484891916f622a2018c0b70c12003e0188043016e02ec0ab87970f3e1bf43af8763001e051401a8159041236ec16a80db046e246424a80d7001900d608c8042801f02ec3cb86fd0062055c0218639006a22a40078dba806b02ec3cb87490dfa055c01a80b9122900d638e909f123100c6021856300aa00c401a88c512e60c4c01c403181761e5c3a48043006201b4454871d123101b605d80310f2e1bf40218d67213e175c04188aa80ab02ec3cb86fd00860154036806f01722422037c0bb0f2e1bf402180b700de020c562891f09e60564104834f05aa03e400a8265010e42643068106810702ec3cb86fd0ac6010c05b8245115201d66dd820b00bd01be3ca8cf108e61e7c3b18ac509ca071c793891880db010c05c892280ab02ec3d080b7047a0b141968035118a24dc1b58d7d133100d605b851506720cb4162823d01761e84390879519e200145d787e113ce16f44dd89c3054a0d9c4978035011a0052021c8fb016e010c4518cfb120e02ec3cf876300aa003403684ed007602dc4518043120e015400680bb0f3e1d8c67d806d015a0cc447680051206188c31c88eb067a169c333406d920214042cb87bb092a3c9c2de83390a7e1e0a02ac0bb0f2e1d7c26f850713ce457c19c81430701010e05b80f701761e84390879f0ec6228c47688fb0c122e4a008c8b701fe258a002c011058a18dc23b800520fa171c812807d00aa01d40ac403192e624ac47a806f116100764bd80ff0d41001600882c7058a1584002907d048622d48404005802241f403690250b8e18dc00e8015014e010c2c38023006201d40ac8005144a178c2ea4075869e097c14385e8806318e42789121006212bc09d40438b8e06f42f384f1139a056200ed0250b8e004431b856105b21df2002d07d00da409473c801105920b1c0ac827900ea01dc0028a8b072a0fac22180128023004431b801d08ee084c0218158803b18dc2b08061204a276477f83e7088a02ec3cb875f003a2b1c00689670105007631b856100c240944ec8eff088a02ec5468089003a11da008c0110ac218dc0308085032a01b403e9025002a056405e89a113c5021602a907c80db099419a815880ab01f4056826502b100462b0863700c2111405d8085009a2a345908089011e))) (q (q (ReplayFast.packedGroup 4 0x140fb804b012618c4033402980420e9a012c005091600cc3228035002a2fd2010c4ab000900762568004802f40a40024009800a0c140028cbb000a00f4020802b1ada122c01c8021004a0074014839f1b0e34cc6138a5316ba005c00488c1054225ba014c021007a003a00ec0050056014c01c80e5003a044c079400f801e309200ec02b00720072010c005007a00e40298a8d000e010410989a11e6a0d3c41b80f10046005c010803f0bad003e1cf802d001e2d646154021804200ac01c801b805225aa00bc02b00720042001c0170036056c7238003002a2d5a020c00500820ccc0ed83850bc603b46b6864300720e9c3178e59002602d417481350026062c022404199760012015c005008200e41d3805312020c14003802b11e623dc06f850119463ac4652402b800a0c143178007008200e40298901151a35b4245802a808300e44f2402b91f6240c48389850a0200aa01fc0051ada122c81780d903860ce47a2403d8c5e001201cc505000900c63188004805f003c0668c9e8047008c5b8402b8012350a011c01516e500860298004803322dc45488bd118a27b44554015879a008a007c3d90045003625884588017130c0064009876a008a003c01513de003c0118019170e001c01089c7074d001e00a85c90ba627bc0f48031001e) (ReplayFast.packedGroup 3 0x8479a83c3002600bc00b8009024a008c09480250016011c2f1811f151a122c00f80410006175c00d8011006600641b28590801700b41a780311342008401b8e2f001a2d6c013821300760cb40058ea0804f00fc0228442803f011c1098335003e08f44a44009869e00c47d080170bc626841098097005604d406980490072018c01b804305e60114013801f0011010e10e8f8f003e010a024c29f1f0617ba015c097006201cc01585ee805b00c401640098012272a00cc009003101160048c34800b03bc00240438012254a020c0090f0500fe0049046807333cc002403586060012019c009115500b632480048057)) (q (ReplayFast.packedGroup 2 0x5c2f1800f000a2d6400a8227190d00161138c848003000c01880050012361c05a800f05d608840004009805a00a40094005805a00840048005078a0e9c0094005816201140024009805a008401882c5016a0be417b801312ca4162001c02d00423cd4109834f0786004c00b85e30016011c4db802d069e) (ReplayFast.packedGroup 0 0x35000e00b400e803d005a00841d380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28368 : (runProg 6 (evenMask 217) (s28368,get4 s28368 0) p28368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h38 h50 h64 h68 h76 h84 h90 h91 h100 h102 h107 h114 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4251,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z6238,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1939 38),Z7469,(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z298 u102 102),Z4643,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),(R Z6550 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,Z7672,Z2204,Z2204⟩,Z3324⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5397 u50 50) u90 90) u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1427 91),Z6927,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2407,Z3569⟩,⟨⟨Z687,(R Z5800 u107 107),Z687,Z687⟩,⟨(R Z1656 u128 128),Z7153,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2646,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4399 u50 50) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z973 4) 20),Z6322,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u7 Z1996 7),Z7518,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z324 71),(R Z4944 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z6626,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u12 12),(R Z7742 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3378⟩,⟨⟨(R u76 Z573 76),(R (R Z5575 u50 50) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1495 u125 125),Z6975,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2448 u107 107),Z3619⟩,⟨⟨(R u7 Z714 7),Z5868,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1713 38),Z7222,(R u38 Z1713 38),(R u38 Z1713 38)⟩,(R u20 Z2676 20),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4490 u50 50) u100 100) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u117 Z1067 117),Z6390,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2076 120),(R Z7568 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5042 u50 50) u114 114),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1245 57),Z6884,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2326,(R Z7767 u28 28),Z2326,Z2326⟩,Z3441⟩,⟨⟨Z599,(R Z5671 u100 100),Z599,Z599⟩,⟨Z1563,Z7016,Z1563,Z1563⟩,(R Z2480 u64 64),Z3692⟩,⟨⟨(R u71 Z751 71),Z6094,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u100 100),Z7295,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2849 u53 53) u56 56),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4587,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1104,Z6450,Z1104,Z1104⟩,⟨Z2159,Z7607,Z2159,Z2159⟩,Z3211⟩,⟨⟨(R u1 Z396 1),(R (R Z5286 u50 50) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1375 91),Z6900,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2360 62),Z7826,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3500⟩,⟨⟨Z651,(R Z5754 u107 107),Z651,Z651⟩,⟨Z1603,(R Z7097 u28 28),Z1603,Z1603⟩,(R u121 (R u117 Z2544 117) 121),Z3737⟩,⟨⟨Z799,Z6170,Z799,Z799⟩,⟨(R u4 Z1837 4),Z7409,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 Z2914 120),(R (R Z4100 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4275 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z6258,Z864,Z864⟩,⟨(R u38 Z1948 38),(R Z7491 u28 28),(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z306 7),Z4666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z6566 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,(R Z7693 u28 28),Z2213,Z2213⟩,Z3333⟩,⟨⟨Z473,(R (R Z5515 u50 50) u114 114),Z473,Z473⟩,⟨Z1461,Z6938,Z1461,Z1461⟩,Z2415,Z3593⟩,⟨⟨Z695,(R (R (R Z5806 u50 50) u107 107) u114 114),Z695,Z695⟩,⟨(R u1 Z1663 1),Z7158,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4423 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 (R u4 Z986 4) 20),Z6342,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R u71 Z2012 71),(R Z7525 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4973 u50 50) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1187 20),Z6646,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u76 Z2281 76),(R Z7747 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3386⟩,⟨⟨(R u76 Z579 76),Z5609,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1499 u125 125),Z6984,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2452 u107 107),Z3647⟩,⟨⟨(R u7 Z722 7),Z6038,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z7240,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u117 Z2757 117),Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4511 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z6406,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z7584,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5229 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6888,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2334,Z7798,Z2334,Z2334⟩,Z3449⟩,⟨⟨Z623,(R (R Z5678 u100 100) u107 107),Z623,Z623⟩,⟨Z1583,Z7020,Z1583,Z1583⟩,Z2489,Z3708⟩,⟨⟨(R Z779 u12 12),Z6114,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1819,(R Z7322 u28 28),Z1819,Z1819⟩,(R u120 (R u117 Z2853 117) 120),(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1113,Z6478,Z1113,Z1113⟩,⟨Z2171,Z7614,Z2171,Z2171⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5302 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1379 91),Z6910,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2367 62),Z7843,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3512⟩,⟨⟨Z657,(R (R Z5762 u50 50) u114 114),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7103,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2613,Z3756⟩,⟨⟨(R u76 Z803 76),Z6186,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1897 u53 53),Z7418,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4307 u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z911 u84 84) u90 90),Z6286,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z7497,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z4674 u50 50) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z6586,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z7708,Z2245,Z2245⟩,Z3352⟩,⟨⟨(R Z491 u90 90),Z5543,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),Z6954,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2427,Z3606⟩,⟨⟨Z701,(R (R Z5826 u50 50) u114 114),Z701,Z701⟩,⟨(R u65 Z1694 65),Z7189,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2660,Z3841⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4439,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z6358,Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z7541,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5015 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),Z6670,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2295,(R Z7752 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u76 Z588 76),(R (R Z5626 u50 50) u114 114),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1541 126),(R Z6996 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2461,Z3656⟩,⟨⟨(R u71 Z736 71),(R Z6062 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z7250 u28 28),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4559,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1089,Z6418,Z1089,Z1089⟩,⟨(R u121 Z2117 121),(R Z7590 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z5241 u50 50) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6892,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z7808,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3456⟩,⟨⟨Z631,(R (R (R Z5687 u50 50) u100 100) u114 114),Z631,Z631⟩,⟨Z1588,Z7026,Z1588,Z1588⟩,(R Z2501 u128 128),Z3715⟩,⟨⟨(R u76 Z785 76),Z6134,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1824,Z7338,Z1824,Z1824⟩,(R u120 Z2859 120),Z4082⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1124 u118 118),Z6506,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2183,Z7627,Z2183,Z2183⟩,Z3257⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5357 u50 50) u90 90) u100 100) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1386 91),Z6917,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u126 Z2384 126),Z3522⟩,⟨⟨(R Z676 u30 30),(R (R Z5777 u50 50) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1637,(R Z7129 u28 28),Z1637,Z1637⟩,Z2625,Z3760⟩,⟨⟨(R u1 Z817 1),Z6202,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),Z7436,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2940 57),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4383,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z943 u3 3) u27 27),Z6306,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1990 7),(R Z7512 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z319 71),(R (R Z4688 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z6610,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,Z7716,Z2253,Z2253⟩,Z3372⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R (R (R Z5553 u50 50) u107 107) u114 114),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1484,Z6965,Z1484,Z1484⟩,Z2435,Z3614⟩,⟨⟨Z705,(R (R Z5842 u50 50) u114 114),Z705,Z705⟩,⟨(R u65 Z1701 65),Z7202,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4467,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z6374,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,Z7557,Z2030,Z2030⟩,Z3071⟩,⟨⟨(R u7 Z336 7),(R (R Z5030 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1228 120),Z6686,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2319,(R Z7760 u28 28),Z2319,Z2319⟩,Z3425⟩,⟨⟨(R u76 Z595 76),(R (R Z5663 u100 100) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1553,Z7009,Z1553,Z1553⟩,(R Z2475 u64 64),Z3672⟩,⟨⟨(R u71 Z745 71),Z6082,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u3 3),Z7275,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R u117 Z2771 117) u125 125),Z3882⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z4567 u50 50) u114 114),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R Z1100 u30 30),Z6434,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2131 u107 107),(R Z7594 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z387,(R Z5268 u107 107),Z387,Z387⟩,⟨(R u91 Z1369 91),Z6896,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2351 62),Z7813,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3471⟩,⟨⟨Z644,(R (R (R Z5693 u50 50) u100 100) u114 114),Z644,Z644⟩,⟨(R u91 Z1592 91),Z7074,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2506 u128 128),Z3725⟩,⟨⟨(R u76 Z791 76),Z6154,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u4 Z1831 4),Z7378,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2864 117),Z4091⟩⟩,⟨⟨⟨Z294,(R Z4619 u107 107),Z294,Z294⟩,⟨(R Z1128 u118 118),Z6530,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2191,(R Z7647 u28 28),Z2191,Z2191⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z440,(R (R Z5382 u90 90) u107 107),Z440,Z440⟩,⟨(R u91 Z1391 91),Z6923,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2396 u102 102),Z3531⟩,⟨⟨Z680,(R Z5791 u107 107),Z680,Z680⟩,⟨Z1646,Z7147,Z1646,Z1646⟩,Z2642,Z3774⟩,⟨⟨(R u65 Z843 65),Z6222,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1930 38),Z7454,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 Z2946 57),(R (R Z4231 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4259 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z6242,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1940 38),Z7470,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z302 7),Z4647,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z6554 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z7685,Z2207,Z2207⟩,Z3326⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5403 u50 50) u90 90) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6928,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,Z2408,Z3570⟩,⟨⟨Z689,(R Z5801 u107 107),Z689,Z689⟩,⟨(R Z1657 u128 128),Z7154,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2647,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4400 u50 50) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 (R u4 Z976 4) 20),Z6326,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u7 Z1997 7),Z7520,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6634,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2266 u12 12),(R Z7743 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3382⟩,⟨⟨(R u76 Z575 76),(R (R Z5576 u50 50) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1496 u125 125),Z6976,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2449 u107 107),Z3620⟩,⟨⟨(R u7 Z716 7),Z5939,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1717 38),Z7223,(R u38 Z1717 38),(R u38 Z1717 38)⟩,(R u20 Z2686 20),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4491 u50 50) u100 100) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z6394,Z1070,Z1070⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7578 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3105⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z5045 u50 50) u114 114),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u57 Z1254 57),Z6885,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2328,Z7769,Z2328,Z2328⟩,Z3443⟩,⟨⟨Z609,(R (R Z5673 u100 100) u107 107),Z609,Z609⟩,⟨(R Z1574 u27 27),Z7017,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2482,Z3694⟩,⟨⟨Z758,Z6102,Z758,Z758⟩,⟨(R (R Z1815 u100 100) u107 107),Z7299,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R Z2850 u56 56),(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z6454 u28 28),Z1105,Z1105⟩,⟨Z2161,Z7608,Z2161,Z2161⟩,Z3231⟩,⟨⟨(R u1 Z398 1),(R (R Z5292 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1376 91),Z6905,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7827,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3501⟩,⟨⟨Z652,(R (R (R Z5755 u50 50) u107 107) u114 114),Z652,Z652⟩,⟨Z1606,Z7099,Z1606,Z1606⟩,(R u121 Z2547 121),Z3739⟩,⟨⟨Z800,Z6174,Z800,Z800⟩,⟨(R u4 Z1838 4),(R Z7413 u28 28),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 Z2923 120),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4279 u90 90) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z866 20),Z6262,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u38 Z1949 38),Z7493,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z308 7),Z4667,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z6570,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z7695 u28 28),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R u76 Z479 76),(R Z5522 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1469 u30 30),Z6939,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2423,Z3594⟩,⟨⟨Z696,(R Z5810 u107 107),Z696,Z696⟩,⟨(R u1 Z1672 1),Z7163,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4431,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z989 4) 20),Z6346,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R u71 Z2013 71),(R Z7526 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4985 u50 50) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),Z6650,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2284 76),(R Z7749 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨(R u76 Z582 76),(R (R Z5611 u50 50) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1530 126),Z6985,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2453 u107 107),Z3649⟩,⟨⟨(R u7 Z723 7),Z6042,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z7241,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u117 Z2758 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4554 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R Z6409 u28 28),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z7586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z362 71),(R Z5235 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),Z6889,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z7799,Z2336,Z2336⟩,Z3451⟩,⟨⟨Z625,(R (R Z5679 u100 100) u107 107),Z625,Z625⟩,⟨(R u91 Z1584 91),Z7021,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2491,Z3710⟩,⟨⟨(R Z780 u12 12),Z6118,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1820,(R Z7333 u28 28),Z1820,Z1820⟩,(R u120 (R u117 Z2854 117) 120),Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,Z6486,Z1114,Z1114⟩,⟨Z2173,Z7616,Z2173,Z2173⟩,Z3254⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5334 u50 50) u90 90) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1381 91),Z6911,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7844,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3517⟩,⟨⟨Z663,(R (R Z5768 u50 50) u114 114),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),Z7120,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2619,Z3757⟩,⟨⟨Z804,Z6190,Z804,Z804⟩,⟨(R u117 Z1909 117),Z7421,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R u120 (R Z2930 u118 118) 120) u128 128),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4311 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6294,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),Z7498,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z316 7),(R (R Z4675 u50 50) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z6594,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,Z7709,Z2247,Z2247⟩,Z3353⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),Z5544,(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨Z1475,(R Z6961 u28 28),Z1475,Z1475⟩,Z2429,Z3610⟩,⟨⟨Z702,(R (R Z5827 u50 50) u114 114),Z702,Z702⟩,⟨(R u65 Z1695 65),Z7191,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2661,Z3854⟩⟩,⟨⟨⟨Z35,Z4443,Z35,Z35⟩,⟨(R Z1046 u53 53),(R Z6362 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2021 71),Z7547,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z333 71),Z5019,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,Z6674,Z1222,Z1222⟩,⟨Z2310,(R Z7753 u28 28),Z2310,Z2310⟩,Z3415⟩,⟨⟨(R u76 Z591 76),(R (R Z5632 u50 50) u114 114),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1542 126),Z7002,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2463,Z3661⟩,⟨⟨(R u71 Z739 71),Z6070,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z7254 u28 28),Z1765,Z1765⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4560,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z6422,Z1092,Z1092⟩,⟨(R u121 Z2119 121),(R Z7591 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z369 71),(R Z5248 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1312 u28 28),Z6893,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2345 u125 125),Z7810,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3458⟩,⟨⟨Z632,(R Z5688 u100 100),Z632,Z632⟩,⟨Z1589,Z7034,Z1589,Z1589⟩,(R Z2503 u128 128),Z3716⟩,⟨⟨Z787,Z6138,Z787,Z787⟩,⟨(R u4 Z1825 4),Z7340,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2860 120),Z4083⟩⟩,⟨⟨⟨Z268,(R Z4614 u107 107),Z268,Z268⟩,⟨(R Z1125 u118 118),Z6518,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2185,Z7628,Z2185,Z2185⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z5373 u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1388 91),Z6919,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u126 Z2386 126),Z3524⟩,⟨⟨(R Z677 u30 30),(R (R Z5778 u50 50) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1640,(R Z7130 u28 28),Z1640,Z1640⟩,Z2626,Z3762⟩,⟨⟨(R u1 Z821 1),Z6206,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u38 Z1925 38),Z7437,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2941 57),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4387 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z958 91),(R Z6310 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1992 7),Z7514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4691 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z6614,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z7723,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R u76 Z520 76),Z5559,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1485,Z6966,Z1485,Z1485⟩,Z2437,Z3615⟩,⟨⟨(R u7 Z707 7),(R (R Z5855 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z7210,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,Z3861⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4478 u100 100) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z6378,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z2041 38),Z7559,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),Z6694,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R Z7763 u28 28),Z2320,Z2320⟩,Z3427⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5665 u100 100),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1555,Z7011,Z1555,Z1555⟩,(R Z2477 u64 64),Z3675⟩,⟨⟨(R u71 Z746 71),Z6086,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u3 3),Z7283,(R Z1790 u3 3),(R Z1790 u3 3)⟩,(R u62 (R u38 Z2792 38) 62),Z3883⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z4568 u50 50) u114 114),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R Z1101 u30 30),Z6438,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R Z7595 u28 28),Z2136,Z2136⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5271 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),Z6897,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2354 62),Z7815,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨Z646,(R (R (R Z5696 u50 50) u100 100) u114 114),Z646,Z646⟩,⟨Z1594,Z7075,Z1594,Z1594⟩,Z2507,Z3729⟩,⟨⟨(R u76 Z796 76),Z6155,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u4 Z1833 4),Z7398,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2865 117),Z4094⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4623,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R Z6534 u28 28),Z1129,Z1129⟩,⟨Z2194,(R Z7649 u28 28),Z2194,Z2194⟩,Z3317⟩,⟨⟨Z446,(R (R (R (R Z5384 u50 50) u90 90) u107 107) u114 114),Z446,Z446⟩,⟨(R u91 Z1392 91),Z6924,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2401,Z3563⟩,⟨⟨Z683,(R Z5795 u107 107),Z683,Z683⟩,⟨Z1649,Z7148,Z1649,Z1649⟩,Z2643,Z3818⟩,⟨⟨(R u65 Z845 65),Z6226,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1931 38),Z7461,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z2947 57),(R (R Z4232 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4263 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z6246,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1943 38),Z7472,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4651 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z6558 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z7689 u28 28),Z2210,Z2210⟩,Z3327⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5406 u50 50) u90 90) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),Z6929,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2412,Z3589⟩,⟨⟨Z692,(R (R (R Z5802 u50 50) u107 107) u114 114),Z692,Z692⟩,⟨(R Z1658 u128 128),Z7155,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2648,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 (R u4 Z980 4) 20),Z6330,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R u71 Z2007 71),(R Z7523 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z326 71),Z4971,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z6638,Z1182,Z1182⟩,⟨(R Z2267 u12 12),(R Z7745 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3384⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5592 u50 50) u100 100) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u125 125),Z6979,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2450 u107 107),Z3642⟩,⟨⟨(R u7 Z719 7),Z6030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1723 38),Z7224,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u120 Z2697 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4492 u50 50) u100 100) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6398,Z1076,Z1076⟩,⟨Z2083,Z7581,Z2083,Z2083⟩,Z3117⟩,⟨⟨(R u7 Z342 7),(R (R Z5046 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6886,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2330,Z7777,Z2330,Z2330⟩,Z3445⟩,⟨⟨Z620,(R (R (R (R Z5674 u50 50) u100 100) u107 107) u114 114),Z620,Z620⟩,⟨(R Z1579 u27 27),Z7018,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2485,Z3696⟩,⟨⟨Z773,Z6106,Z773,Z773⟩,⟨(R (R Z1816 u100 100) u107 107),Z7300,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R Z2851 u53 53),Z4054⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z6466,Z1107,Z1107⟩,⟨Z2162,Z7609,Z2162,Z2162⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5298 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1377 91),Z6908,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2364 62),Z7828,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3503⟩,⟨⟨Z653,(R Z5759 u107 107),Z653,Z653⟩,⟨Z1614,Z7100,Z1614,Z1614⟩,(R u121 (R u117 Z2550 117) 121),Z3741⟩,⟨⟨(R u76 Z801 76),Z6178,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1839,Z7415,Z1839,Z1839⟩,(R (R u120 (R Z2925 u118 118) 120) u128 128),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z875 20),Z6274,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u38 Z1950 38),Z7494,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z309 7),Z4668,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z6574,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z7705,Z2243,Z2243⟩,Z3341⟩,⟨⟨(R u76 Z481 76),(R Z5525 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1470 u30 30),(R Z6949 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2425,Z3595⟩,⟨⟨Z699,(R (R Z5817 u50 50) u114 114),Z699,Z699⟩,⟨(R u65 Z1689 65),Z7167,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2657,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4434 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z6350,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2016 71),(R Z7529 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z330 71),(R Z4995 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z6654,Z1210,Z1210⟩,⟨(R u76 Z2287 76),(R Z7750 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3390⟩,⟨⟨(R u76 Z584 76),(R Z5617 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z6993 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2454,Z3651⟩,⟨⟨(R u7 Z725 7),Z6046,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7244,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u117 Z2761 117),Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4555 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1083,(R Z6410 u28 28),Z1083,Z1083⟩,⟨(R u57 Z2099 57),(R Z7588 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z363 71),Z5237,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),Z6890,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z7800,Z2339,Z2339⟩,Z3452⟩,⟨⟨Z628,(R Z5680 u100 100),Z628,Z628⟩,⟨(R u91 Z1585 91),Z7022,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2495,Z3712⟩,⟨⟨Z782,Z6122,Z782,Z782⟩,⟨(R u4 Z1822 4),Z7336,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2855 117) 120),Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1116,Z6490,Z1116,Z1116⟩,⟨Z2177,Z7623,Z2177,Z2177⟩,Z3255⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5346 u50 50) u90 90) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z6914,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2377 126),Z7849,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R Z673 u30 30),Z5772,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7121,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2620,Z3758⟩,⟨⟨Z808,(R Z6194 u28 28),Z808,Z808⟩,⟨(R u117 Z1911 117),(R Z7424 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2938 57),Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4371,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6298,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1986 7),Z7499,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4676 u50 50) u114 114),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1163 71),Z6602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,Z7713,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5545 u50 50) u114 114),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1476,Z6963,Z1476,Z1476⟩,Z2430,Z3611⟩,⟨⟨Z703,(R (R Z5838 u50 50) u114 114),Z703,Z703⟩,⟨(R u65 Z1698 65),Z7195,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2662,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4447 u50 50) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1047 u53 53),Z6366,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2022 71),Z7548,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z334,(R Z5021 u107 107),Z334,Z334⟩,⟨(R u120 Z1223 120),Z6678,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2316,(R Z7754 u28 28),Z2316,Z2316⟩,Z3422⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5641 u50 50) u114 114),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u126 Z1546 126),Z7003,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2469,Z3663⟩,⟨⟨(R u71 Z740 71),Z6074,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,Z7265,Z1773,Z1773⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4562,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,Z6426,Z1095,Z1095⟩,⟨(R u121 Z2126 121),(R Z7592 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z5249 u100 100) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6894,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),Z7811,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3469⟩,⟨⟨Z635,(R Z5691 u100 100),Z635,Z635⟩,⟨(R u91 Z1590 91),Z7060,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2504 u128 128),Z3719⟩,⟨⟨Z788,Z6142,Z788,Z788⟩,⟨(R u4 Z1827 4),Z7342,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2862 117),(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4615 u107 107),Z287,Z287⟩,⟨(R Z1126 u118 118),Z6522,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,Z7630,Z2187,Z2187⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1389 91),Z6920,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u126 Z2390 126),Z3525⟩,⟨⟨(R Z678 u30 30),(R Z5789 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1643,(R Z7132 u28 28),Z1643,Z1643⟩,Z2632,Z3763⟩,⟨⟨(R u1 Z823 1),Z6214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1927 38),(R Z7445 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z2943 57),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4391,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z6314,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z7515,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),Z4731,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z6618,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z7727,Z2256,Z2256⟩,Z3375⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z5560 u50 50) u114 114),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1487,(R Z6972 u28 28),Z1487,Z1487⟩,Z2441,Z3616⟩,⟨⟨(R u7 Z710 7),(R (R Z5856 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z7217 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2674,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4483 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),Z6382,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u56 56),Z7562,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z5036 u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z6702,Z1235,Z1235⟩,⟨Z2323,(R Z7764 u28 28),Z2323,Z2323⟩,Z3428⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z5666 u50 50) u100 100) u114 114),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1557,Z7013,Z1557,Z1557⟩,(R Z2478 u64 64),Z3689⟩,⟨⟨(R u71 Z748 71),Z6089,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u3 3),Z7288,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2825,Z3885⟩⟩,⟨⟨⟨Z194,Z4583,Z194,Z194⟩,⟨(R Z1102 u30 30),Z6442,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,(R Z7596 u28 28),Z2151,Z2151⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z392 1),(R Z5277 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),Z6898,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7823,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3475⟩,⟨⟨Z647,(R (R (R Z5697 u50 50) u100 100) u114 114),Z647,Z647⟩,⟨(R u91 Z1597 91),(R Z7085 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u57 Z2522 57),Z3733⟩,⟨⟨(R u76 Z797 76),Z6162,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u4 Z1834 4),Z7404,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 Z2910 120),Z4095⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4627 u50 50) u114 114),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R Z6538 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z7668,Z2196,Z2196⟩,Z3319⟩,⟨⟨Z450,(R (R (R Z5391 u50 50) u90 90) u114 114),Z450,Z450⟩,⟨(R u91 Z1393 91),Z6925,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2402,Z3564⟩,⟨⟨Z684,(R (R (R Z5796 u50 50) u107 107) u114 114),Z684,Z684⟩,⟨(R Z1654 u128 128),Z7149,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2644,Z3821⟩,⟨⟨(R u65 Z847 65),Z6230,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1936 38),Z7463,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u57 Z2948 57),Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4267 u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z6254 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1946 38),Z7490,(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z305 7),Z4654,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z6562 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,(R Z7690 u28 28),Z2212,Z2212⟩,Z3328⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5407 u50 50) u90 90) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,Z6931,Z1447,Z1447⟩,Z2413,Z3591⟩,⟨⟨Z693,(R (R (R Z5805 u50 50) u107 107) u114 114),Z693,Z693⟩,⟨Z1659,Z7156,Z1659,Z1659⟩,Z2649,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4419,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 (R u4 Z982 4) 20),Z6338,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u71 Z2010 71),(R Z7524 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z327 71),Z4972,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1183 20),Z6642,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2280,(R Z7746 u28 28),Z2280,Z2280⟩,Z3385⟩,⟨⟨(R u76 Z578 76),(R Z5608 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1498 u125 125),Z6981,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2451,Z3645⟩,⟨⟨(R u7 Z720 7),Z6034,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z7231,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,(R (R (R Z2716 u84 84) u100 100) u114 114),Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4494 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z6402,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z7583,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5202 u50 50) u90 90) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6887,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2332,Z7797,Z2332,Z2332⟩,Z3446⟩,⟨⟨Z621,(R (R Z5675 u100 100) u107 107),Z621,Z621⟩,⟨(R u91 Z1580 91),Z7019,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2487,Z3707⟩,⟨⟨Z774,Z6110,Z774,Z774⟩,⟨(R Z1817 u107 107),Z7320,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u120 (R u117 Z2852 117) 120),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z6474,Z1108,Z1108⟩,⟨Z2164,Z7613,Z2164,Z2164⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5301 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1378 91),Z6909,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7830,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3505⟩,⟨⟨Z654,(R Z5760 u107 107),Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7102,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2551 117) 121),Z3754⟩,⟨⟨(R u76 Z802 76),Z6182,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,Z7416,Z1871,Z1871⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4291 u50 50) u90 90) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z878 20),Z6278,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1977,Z7496,Z1977,Z1977⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),Z4671,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z6582,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,Z7707,Z2244,Z2244⟩,Z3351⟩,⟨⟨Z484,(R (R (R Z5526 u50 50) u100 100) u114 114),Z484,Z484⟩,⟨(R Z1471 u30 30),Z6952,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2426,Z3596⟩,⟨⟨Z700,(R (R Z5823 u50 50) u114 114),Z700,Z700⟩,⟨(R u65 Z1692 65),Z7168,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4435 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z6354,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z7539,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4996 u50 50) u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),Z6666,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7751 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3412⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1536 126),(R Z6995 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2459,Z3653⟩,⟨⟨(R u71 Z733 71),Z6050,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7245,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u117 Z2764 117),Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4556 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z6411 u28 28),Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R Z7589 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z364 71),(R Z5238 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6891 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),Z7801,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3454⟩,⟨⟨Z629,(R (R (R Z5681 u50 50) u100 100) u114 114),Z629,Z629⟩,⟨(R u91 Z1586 91),Z7024,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2498,Z3713⟩,⟨⟨(R Z783 u12 12),(R Z6130 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1823,Z7337,Z1823,Z1823⟩,(R u120 Z2856 120),(R Z4075 u100 100)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4599 u50 50) u107 107) u114 114),Z247,Z247⟩,⟨Z1119,Z6502,Z1119,Z1119⟩,⟨Z2180,Z7625,Z2180,Z2180⟩,Z3256⟩,⟨⟨(R u65 Z427 65),(R (R Z5356 u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1385 91),Z6916,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u126 Z2380 126),Z3521⟩,⟨⟨(R Z675 u30 30),(R (R Z5774 u50 50) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1635,Z7124,Z1635,Z1635⟩,Z2623,Z3759⟩,⟨⟨Z811,Z6198,Z811,Z811⟩,⟨(R u117 Z1914 117),Z7427,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2939 57),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4375 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6302,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1987 7),(R Z7502 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z4687 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z6606,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z7714,Z2250,Z2250⟩,Z3359⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z5551 u107 107),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨Z1481,Z6964,Z1481,Z1481⟩,Z2431,Z3613⟩,⟨⟨Z704,(R (R Z5841 u50 50) u114 114),Z704,Z704⟩,⟨(R u65 Z1700 65),Z7200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2664,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4462,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1049 u53 53),Z6370,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2023 71),Z7550,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z5023 u50 50) u107 107) u114 114),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u120 Z1224 120),Z6682,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2318,(R Z7759 u28 28),Z2318,Z2318⟩,Z3424⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5642 u50 50) u114 114),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1547 u90 90),Z7006,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2472,Z3670⟩,⟨⟨(R u71 Z742 71),Z6078,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u3 3),Z7273,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3881⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z4564,(R u20 (R u4 Z157 4) 20),(R u20 (R u4 Z157 4) 20)⟩,⟨(R Z1098 u30 30),Z6430,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),(R Z7593 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z386 u68 68),(R (R (R Z5252 u50 50) u100 100) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1368 91),Z6895,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2348,Z7812,Z2348,Z2348⟩,Z3470⟩,⟨⟨Z641,(R Z5692 u100 100),Z641,Z641⟩,⟨(R u91 Z1591 91),Z7061,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2505 u128 128),Z3722⟩,⟨⟨(R u76 Z790 76),Z6150,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u4 Z1828 4),(R Z7356 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2863 117),(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z290,(R Z4616 u107 107),Z290,Z290⟩,⟨(R Z1127 u118 118),Z6526,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,(R Z7646 u28 28),Z2188,Z2188⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z436,(R Z5381 u90 90),Z436,Z436⟩,⟨(R u91 Z1390 91),(R Z6922 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u126 Z2393 126),Z3528⟩,⟨⟨Z679,(R (R (R Z5790 u50 50) u107 107) u114 114),Z679,Z679⟩,⟨Z1644,Z7145,Z1644,Z1644⟩,Z2640,Z3764⟩,⟨⟨(R u65 Z840 65),Z6218,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1928 38),(R Z7446 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u57 Z2944 57),Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),Z6318,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1995 7),Z7517,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3018⟩,⟨⟨(R u71 Z322 71),(R (R Z4931 u50 50) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z6622,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R Z7741 u28 28),Z2259,Z2259⟩,Z3376⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z5566 u50 50) u114 114),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1490,Z6973,Z1490,Z1490⟩,Z2443,Z3618⟩,⟨⟨(R u7 Z713 7),(R (R Z5862 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z7220,Z1712,Z1712⟩,(R u20 Z2675 20),Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4487 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1064 117),Z6386,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u120 Z2064 120),Z7564,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z5040,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1242 57),Z6710,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2325,(R Z7766 u28 28),Z2325,Z2325⟩,Z3430⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z5670 u100 100),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1562,Z7014,Z1562,Z1562⟩,(R Z2479 u64 64),Z3691⟩,⟨⟨(R u71 Z749 71),Z6090,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7290,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z2848 u53 53) u56 56),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4584,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,Z6446,Z1103,Z1103⟩,⟨Z2157,Z7605,Z2157,Z2157⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5279 u50 50) u107 107) u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1373 91),Z6899,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2358 62),Z7825,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3498⟩,⟨⟨Z650,(R Z5753 u107 107),Z650,Z650⟩,⟨(R u91 Z1598 91),Z7090,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2530 u50 50) u53 53),Z3735⟩,⟨⟨Z798,Z6166,Z798,Z798⟩,⟨(R u4 Z1836 4),Z7406,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 Z2911 120),(R (R Z4099 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4628 u50 50) u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R Z6542 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z7671,Z2198,Z2198⟩,Z3321⟩,⟨⟨Z459,(R Z5395 u90 90),Z459,Z459⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6926,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,Z2404,Z3566⟩,⟨⟨Z686,(R Z5797 u107 107),Z686,Z686⟩,⟨(R Z1655 u128 128),Z7150,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2645,Z3822⟩,⟨⟨(R u65 Z849 65),Z6234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1937 38),Z7466,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z2949 121),Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28368 ok28368)
