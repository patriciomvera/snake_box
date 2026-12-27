import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24589 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 426024) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 134699569741832) (lf 57727112241189) (lf 57727112241189)) (node (lf 12765570287955625001034) (lf 828753600967917590) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244321)) (node (node (lf 385035) (lf 8043600165833586163756) (lf 385035) (lf 385035)) (node (lf 35737416622121) (lf 1103475377126588436) (lf 35737416622121) (lf 35737416622121)) (node (lf 107598678076773038304280644) (lf 1071978769453793374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375461)) (node (node (lf 12282159251) (lf 1026937269984591924) (lf 12282159251) (lf 12282159251)) (node (lf 175926222913568) (lf 1130525562998865952) (lf 175926222913568) (lf 175926222913568)) (lf 1126030764498567338) (lf 1035922481624170540)) (node (node (lf 10805829783) (lf 125358553464916) (lf 10805829783) (lf 10805829783)) (node (lf 13624713357) (lf 134703731048522) (lf 13624713357) (lf 13624713357)) (lf 16712130791) (lf 819740897712701468))) (node (node (node (lf 1597587) (lf 12885426216) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 138000520839176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 761885) (lf 828753601639006240) (lf 761885) (lf 761885)) (lf 3522861)) (node (node (lf 1140957193) (lf 9150449846254446313516) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1130491477466808342) (lf 3691421747) (lf 3691421747)) (lf 65428391780391) (lf 3285391)) (node (node (lf 118759605141652) (lf 119858981978166) (lf 118759605141652) (lf 118759605141652)) (node (lf 1613893) (lf 134704671260708) (lf 1613893) (lf 1613893)) (lf 1076488969238724782) (lf 13422362631)) (node (node (lf 12953329821) (lf 128658296356966) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 138004280311912) (lf 16040714443) (lf 16040714443)) (lf 893021) (lf 8633895967397272535068))) (node (node (node (lf 13221666949) (lf 116554004594728) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1130484879725854732) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376087631) (lf 1044953871812460580) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1812127763) (lf 12214255668) (lf 1812127763) (lf 1812127763)) (node (lf 7986405415) (lf 1130531059885998102) (lf 7986405415) (lf 7986405415)) (lf 57731273498697) (lf 3391869)) (node (node (lf 18143888236565) (lf 954863182332723254) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543813) (lf 134704671277094) (lf 15369543813) (lf 15369543813)) (lf 2007267) (lf 15704612970)) (node (node (lf 15235113123) (lf 8486484168583169130568) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 1044926379994693640) (lf 14698569923) (lf 14698569923)) (lf 3514795) (lf 8633941003393546321948))) (node (node (node (lf 1269899) (lf 1117021358502264872) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 134699570298892) (lf 3288719399) (lf 3288719399)) (node (lf 15504023779) (lf 1071957877793341482) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 46732801187861) (lf 15704342580) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1103509462390210586) (lf 16711688377) (lf 16711688377)) (lf 15638241481) (lf 3489988619)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012101) (lf 138000521101360) (lf 15638012101) (lf 15638012101)) (lf 958565) (lf 1026906483658653724)) (node (node (lf 125355399856260) (lf 1026940568519524438) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834291348) (lf 7453178237092054122508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223) (lf 8634058096983858167836)))) (node (node (node (node (lf 286731) (lf 5771788328) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 134700240912392) (lf 26940786647049) (lf 26940786647049)) (node (lf 122610245001371) (lf 6272613645666841002010) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 1187979) (lf 105564659515436) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1103492969312894996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 107598678076771388835266596) (lf 999910174259544138) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 12416376981) (lf 125351037157428) (lf 12416376981) (lf 12416376981)) (node (lf 106115489988768) (lf 1130534359092019232) (lf 106115489988768) (lf 106115489988768)) (lf 7315693613) (lf 1138740)) (node (node (lf 14966579351) (lf 14630469718) (lf 14966579351) (lf 14966579351)) (node (lf 14765605004) (lf 1130531063375659082) (lf 14765605004) (lf 14765605004)) (lf 2039929) (lf 954848888547082268))) (node (node (node (lf 1409359877) (lf 14630469672) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 134703730999304) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832853149) (lf 972868789983297572) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 2214731785) (lf 8043735273822407524396) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1130494776001740822) (lf 12282388627) (lf 12282388627)) (lf 15638257891) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 136351656640566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940559313576148996) (lf 1130531060825522212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1949872) (lf 14228217940)) (node (node (lf 2617548835) (lf 954868679890862144) (lf 2617548835) (lf 2617548835)) (node (lf 5436465225) (lf 1130531064717836382) (lf 5436465225) (lf 5436465225)) (lf 2007261) (lf 116558702215196))) (node (node (node (lf 319495) (lf 1053958868151468072) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1130488178260787212) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610177917086) (lf 8560081975002093977638) (lf 122610177917086) (lf 122610177917086)) (lf 3457353)) (node (node (lf 10403094675) (lf 100061329932340) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1103472078994309146) (lf 101717107859607) (lf 101717107859607)) (lf 57731273269289) (lf 3506557)) (node (node (lf 10478164982626875818004) (lf 8634031089679745056822) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 126457663258818) (lf 1130500274902138922) (lf 126457663258818) (lf 126457663258818)) (lf 2023651) (lf 1026926274868150279)) (node (node (lf 55528894275619) (lf 9150620998433449492552) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734814781461) (lf 111063023042568) (lf 46734814781461) (lf 46734814781461)) (lf 3260681) (lf 8043735265026314502172))) (node (node (node (lf 80999653353768227677749252) (lf 900814488306352172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 385067) (lf 1130525561656688652) (lf 385067) (lf 385067)) (node (lf 15772475619) (lf 1044936280431722544) (lf 15772475619) (lf 15772475619)) (lf 3424599)) (node (node (lf 117108525670547) (lf 105558888153140) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 1103473178908606496) (lf 12684992669) (lf 12684992669)) (lf 1925227) (lf 109960491499560)) (node (node (lf 1302559) (lf 126456722931776) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 134703731900490) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 774704901304713244)) (node (node (lf 88858040197222780681601030) (lf 1117019159478976598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1540295950055694358) (lf 828753600296828940) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3227927) (lf 94561490010152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495333928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929636) (lf 137999446966280) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9224371956933029609626) (lf 8191120065332397817882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 1302667) (lf 119858310889516) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 1103503964429336596) (lf 11879702701) (lf 11879702701)) (lf 125909316706469) (lf 3457383)) (node (node (lf 14564139159) (lf 1035947767908483124) (lf 14564139159) (lf 14564139159)) (node (lf 5033730115) (lf 1130496975964553252) (lf 5033730115) (lf 5033730115)) (lf 61030076833871) (lf 126453166161972)) (node (node (lf 2214830097) (lf 16643981398) (lf 2214830097) (lf 2214830097)) (node (lf 5436465227) (lf 138003608223824) (lf 5436465227) (lf 5436465227)) (lf 136905775456441) (lf 100066027552796))) (node (node (node (lf 2483134469) (lf 16643981352) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 16443441160) (lf 59926672416811) (lf 59926672416811)) (node (lf 1826911) (lf 8560081973902582349860) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 5436088337) (lf 9150539918246993887276) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 134702523662358) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 16577798375) (lf 3424633)) (node (node (lf 120407194837147) (lf 8412580088802280210486) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369543875) (lf 1103478676869480486) (lf 15369543875) (lf 15369543875)) (lf 974931) (lf 14630469643)) (node (node (lf 11208532131) (lf 8634031095177303195712) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 747687700647411720) (lf 5839167571) (lf 5839167571)) (lf 909407) (lf 126454307012636))) (node (node (node (lf 9740205152082650513412) (lf 126450683002920) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 1130493675819008012) (lf 103915460010125) (lf 103915460010125)) (node (lf 193520355475536) (lf 118759605190694) (lf 193520355475536) (lf 193520355475536)) (lf 3178833)) (node (node (lf 14161207443) (lf 1116992771199516724) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685277862) (lf 1130500273828397082) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 66527500509225) (lf 3408255)) (node (node (lf 88521223397517) (lf 1116992771199778870) (lf 88521223397517) (lf 88521223397517)) (node (lf 1646665) (lf 138000118448170) (lf 1646665) (lf 1646665)) (lf 2056403) (lf 774704900767809564)) (node (node (lf 55528894341157) (lf 1117009263874195540) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544308438262509764628) (lf 127555697704968) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195149) (lf 9150539909450900865052))) (node (node (node (lf 10537279629) (lf 1026915279751774252) (lf 10537279629) (lf 10537279629)) (node (lf 909359) (lf 1130485979774369812) (lf 909359) (lf 909359)) (node (lf 15772442787) (lf 999906881764573252) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 117108525670533) (lf 1053947873035026484) (lf 117108525670533) (lf 117108525670533)) (node (lf 532535) (lf 1130500274231050272) (lf 532535) (lf 532535)) (lf 13355938164705535475786) (lf 119852807553035)) (node (node (lf 6375612447) (lf 13422477384) (lf 6375612447) (lf 6375612447)) (node (lf 12175328513094792527882) (lf 16443441336) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147479) (lf 7379472334386467536924)) (node (node (lf 127005875364007) (lf 9150639022727563657306) (lf 127005875364007) (lf 127005875364007)) (node (lf 16711885013) (lf 101164465651724) (lf 16711885013) (lf 16711885013)) (lf 3162395) (lf 954857684640038952)))) (node (node (node (node (lf 1597573) (lf 981884780365135912) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616842) (lf 137999849668616) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 761947) (lf 118759605092378) (lf 761947) (lf 761947)) (lf 3195179)) (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 1103512760522489876) (lf 11879686289) (lf 11879686289)) (lf 1099004218327990436) (lf 3457387)) (node (node (lf 14564139169) (lf 105565330604086) (lf 14564139169) (lf 14564139169)) (node (lf 13624713411) (lf 1103489671851704356) (lf 13624713411) (lf 13624713411)) (lf 16040943823) (lf 900819990360948790)) (node (node (lf 10805829789) (lf 136354072559706) (lf 10805829789) (lf 10805829789)) (node (lf 7449731147) (lf 138004682096720) (lf 7449731147) (lf 7449731147)) (lf 1121531563521802424) (lf 819740899860201500))) (node (node (node (lf 10000375941) (lf 954873077803057192) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 134705744510984) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376054815) (lf 999900283352629284) (lf 6376054815) (lf 6376054815)) (lf 3309887)) (node (node (lf 11879587985) (lf 9150566939844758159404) (lf 11879587985) (lf 11879587985)) (node (lf 3691405351) (lf 137998776270870) (lf 3691405351) (lf 3691405351)) (lf 16040911015) (lf 3539321)) (node (node (lf 981871590655615114) (lf 8412616117599299239990) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13490495621) (lf 138001058676774) (lf 13490495621) (lf 13490495621)) (lf 679987) (lf 15301959780)) (node (node (lf 11476983971) (lf 8486529200181396406336) (lf 11476983971) (lf 11476983971)) (node (lf 6107586627) (lf 1044925280483049480) (lf 6107586627) (lf 6107586627)) (lf 3195139) (lf 864776896133988380))) (node (node (node (lf 221195) (lf 1035953265466703912) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 1130496974353940492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6913040483) (lf 999917875672891430) (lf 6913040483) (lf 6913040483)) (lf 3375445)) (node (node (lf 1220629) (lf 704564) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 137999044706330) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16712016103) (lf 85765396856843)) (node (node (lf 88521223348365) (lf 8486529194683838267446) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 1130531061228175402) (lf 57729796874249) (lf 57729796874249)) (lf 1728691) (lf 900805692213231644)) (node (node (lf 125905692565637) (lf 9150566961834990714964) (lf 125905692565637) (lf 125905692565637)) (node (lf 9003002018649834406084) (lf 127557845188616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535) (lf 1053928081825906716))) (node (node (node (lf 11610988677) (lf 7084369473998944649260) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1103472078591655956) (lf 11745452199) (lf 11745452199)) (node (lf 59930430971973) (lf 122058139484240) (lf 59930430971973) (lf 59930430971973)) (lf 3440993)) (node (node (lf 10256777031044682629126) (lf 981894675969933364) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 450591) (lf 134700912476192) (lf 450591) (lf 450591)) (lf 131407411765419) (lf 11543085067)) (node (node (lf 253975) (lf 128656283091016) (lf 253975) (lf 253975)) (node (lf 14698504387) (lf 134706147819630) (lf 14698504387) (lf 14698504387)) (lf 974903) (lf 8412490002516081475612)) (node (node (lf 126456052433063) (lf 137999716098084) (lf 126456052433063) (lf 126456052433063)) (node (lf 52233044189259) (lf 8781559983183671934988) (lf 52233044189259) (lf 52233044189259)) (lf 3391773) (lf 1035922479140667432))))) (node (node (node (node (node (lf 286725) (lf 105557411659816) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 137998104625160) (lf 26940786663433) (lf 26940786663433)) (node (lf 12765570287955625000986) (lf 118759605059606) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3277089)) (node (node (lf 647199) (lf 8412535047308448284716) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1130496974890811412) (lf 35737416605737) (lf 35737416605737)) (node (lf 107598678076773038304280612) (lf 118760409792580) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391845)) (node (node (lf 12282224791) (lf 1035944469373550644) (lf 12282224791) (lf 12282224791)) (node (lf 106115288670369) (lf 1103509462792863776) (lf 106115288670369) (lf 106115288670369)) (lf 1126029114627145898) (lf 1053936880133685292)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (node (lf 14832722061) (lf 138002265931850) (lf 14832722061) (lf 14832722061)) (lf 16712130743) (lf 10469408796))) (node (node (node (lf 1597603) (lf 13422362664) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 16443179016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820701) (lf 118759605141536) (lf 6241820701) (lf 6241820701)) (lf 3178801)) (node (node (lf 2214731789) (lf 7822320301741961707564) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1103472078725873686) (lf 3557187619) (lf 3557187619)) (lf 13208400242012188368994) (lf 3482023)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 1103503965503078436) (lf 55530236715075) (lf 55530236715075)) (lf 16040927409) (lf 13422362635)) (node (node (lf 106113677893777) (lf 136354877866086) (lf 106113677893777) (lf 106113677893777)) (node (lf 1827023) (lf 134706148081774) (lf 1827023) (lf 1827023)) (lf 208914994790492) (lf 9150404801462079504412))) (node (node (node (lf 13221798021) (lf 981901273039798312) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 1103464381473275916) (lf 103915728511147) (lf 103915728511147)) (node (lf 14967062734) (lf 828755801064947750) (lf 14967062734) (lf 14967062734)) (lf 3178821)) (node (node (lf 3422773267) (lf 864791188308672564) (lf 3422773267) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 1103512760656707606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 57731273498665) (lf 3416479)) (node (node (lf 18143888236557) (lf 8043735279319965663286) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 1130525563401519142) (lf 125908377182341) (lf 125908377182341)) (lf 2007251) (lf 16643981323)) (node (node (lf 8338730055520019054755) (lf 8486529204579442917448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698569875) (lf 101166881308680) (lf 14698569875) (lf 14698569875)) (lf 3178761) (lf 7822320292945868685340))) (node (node (node (lf 1400971) (lf 819749693805723692) (lf 1400971) (lf 1400971)) (node (lf 401455) (lf 137998105182220) (lf 401455) (lf 401455)) (node (lf 15772459235) (lf 8560199070791429079082) (lf 15772459235) (lf 15772459235)) (lf 3539285)) (node (node (lf 10182981046450943836164) (lf 16643981364) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 1130534358689366042) (lf 136352328261814) (lf 136352328261814)) (lf 136904835899593) (lf 100059182333963)) (node (node (lf 8117414157133615939724) (lf 12885606464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638143177) (lf 1130525564072607792) (lf 15638143177) (lf 15638143177)) (lf 958549) (lf 1035913683047612444)) (node (node (lf 125355869642884) (lf 1035947767908483158) (lf 125355869642884) (lf 125355869642884)) (node (lf 1540295950055694418) (lf 693631313797922828) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3227925) (lf 9150566931048665137180)))) (node (node (node (node (lf 286739) (lf 119852807651368) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 137998775795720) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410684874907) (lf 828753601236353050) (lf 120410684874907) (lf 120410684874907)) (lf 3211559)) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 134700107169812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 107598678076773038304034852) (lf 122060286967888) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539301)) (node (node (lf 14563860629) (lf 126450683002932) (lf 14563860629) (lf 14563860629)) (node (lf 106115221553312) (lf 1103473179177041956) (lf 106115221553312) (lf 106115221553312)) (lf 1639370194860933164) (lf 116553870114827)) (node (node (lf 999887088878043286) (lf 15301640278) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 120959836651660) (lf 1130534361910591562) (lf 120959836651660) (lf 120959836651660)) (lf 1693419988264583272) (lf 981870486713958428))) (node (node (node (lf 2483101701) (lf 15301640232) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 138002265882632) (lf 1417261) (lf 1417261)) (node (lf 1810645) (lf 8560036937906308562980) (lf 1810645) (lf 1810645)) (lf 3424565)) (node (node (lf 3288473609) (lf 8412670155297269645356) (lf 3288473609) (lf 3288473609)) (node (lf 100067571941522) (lf 1103475377260806166) (lf 100067571941522) (lf 100067571941522)) (lf 128108608643239) (lf 3252619)) (node (node (lf 10404368998033204142090) (lf 7379562420672666271798) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13490495683) (lf 1103512761596231716) (lf 13490495683) (lf 13490495683)) (lf 15973810352) (lf 704519)) (node (node (lf 2885984291) (lf 8043735284817523802176) (lf 2885984291) (lf 2885984291)) (node (lf 5436416017) (lf 1130534363252768862) (lf 5436416017) (lf 5436416017)) (lf 2007229) (lf 10469687324))) (node (node (node (lf 9740061023700435124228) (lf 1117009263874179112) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 1103469879031496716) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966964382) (lf 882806693175001126) (lf 14966964382) (lf 14966964382)) (lf 3162443)) (node (node (lf 12013707411) (lf 981884780365135924) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1130493676758532122) (lf 135802102669479) (lf 135802102669479)) (lf 66527500738633) (lf 3539325)) (node (node (lf 10478164982626875817996) (lf 9150539923744552026166) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15436677314) (lf 134702523826218) (lf 15436677314) (lf 15436677314)) (lf 2023635) (lf 1116998270033264704)) (node (node (lf 29140078370853) (lf 981901273039814740) (lf 29140078370853) (lf 29140078370853)) (node (lf 12544308438262509879364) (lf 12348686344) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293449) (lf 8412670146501176623132))) (node (node (node (lf 9887580933094851559428) (lf 954857684640104492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468971) (lf 1103509461450686476) (lf 7449468971) (lf 7449468971)) (node (lf 15504007363) (lf 1071957878195994672) (lf 15504007363) (lf 15504007363)) (lf 3490135)) (node (node (lf 10537312389) (lf 981890277923356724) (lf 10537312389) (lf 10537312389)) (node (lf 105565801250972) (lf 1130494776672829472) (lf 105565801250972) (lf 105565801250972)) (lf 61030211084363) (lf 116553870016519)) (node (node (lf 2214846491) (lf 128655746220096) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 138002266783818) (lf 58829979639883) (lf 58829979639883)) (lf 2007253) (lf 6715389547731715719196)) (node (node (lf 88859811084653856798556166) (lf 8634103167064992415834) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672278) (lf 7453232280287582666764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277079) (lf 819749693805658152)))) (node (node (node (node (lf 1138821) (lf 12214255656) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 134701180551176) (lf 1400875) (lf 1400875)) (node (lf 9224362949183415074970) (lf 882806692369694746) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457321)) (node (node (lf 1433739) (lf 125355869110316) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 1130525562193559572) (lf 12953460911) (lf 12953460911)) (lf 128108474179749) (lf 3359083)) (node (node (lf 12416458901) (lf 1117012562409111604) (lf 12416458901) (lf 12416458901)) (node (lf 5570601027) (lf 1103478676735262756) (lf 5570601027) (lf 5570601027)) (lf 7449927759) (lf 12214255627)) (node (node (lf 4362346525) (lf 125358956118106) (lf 4362346525) (lf 4362346525)) (node (lf 6376005711) (lf 134705744511056) (lf 6376005711) (lf 6376005711)) (lf 136904835801273) (lf 7084369465202851627036))) (node (node (node (lf 4630618117) (lf 954868679756480552) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 16846094344) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376087639) (lf 882806693040783396) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 5436219409) (lf 981879282807259180) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1103489670912180246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15638257831) (lf 3449251)) (node (node (lf 120407060603027) (lf 7822320307239519846454) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 1130500274633703462) (lf 125908377182403) (lf 125908377182403)) (lf 974899) (lf 14630871130)) (node (node (lf 11476967587) (lf 1026926274868330560) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 792723697592205320) (lf 6107603027) (lf 6107603027)) (lf 210014640652382) (lf 128653330300956))) (node (node (node (lf 9740205152083120300038) (lf 136347495612456) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846773498580123812) (lf 1103473177566429196) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 193520355475488) (lf 999900283486847014) (lf 193520355475488) (lf 193520355475488)) (lf 3211601)) (node (node (lf 12013756563) (lf 12885426228) (lf 12013756563) (lf 12013756563)) (node (lf 1107986675685277846) (lf 134702523695130) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15638257893) (lf 3441023)) (node (node (lf 86322065875085) (lf 8412697182392592056374) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874309) (lf 134704671309866) (lf 57729796874309) (lf 57729796874309)) (lf 2056371) (lf 85765396955164)) (node (node (lf 55528894275589) (lf 8412697198885266473044) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311307530389) (lf 118760409694216) (lf 119311307530389) (lf 119311307530389)) (lf 3244301) (lf 981870486714236956))) (node (node (node (lf 11611021453) (lf 1035922479140732972) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 1130488178797658132) (lf 11879702699) (lf 11879702699)) (node (lf 1876069) (lf 1044942878038360132) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 954848892909928580) (lf 1116998268757737524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532527) (lf 134702523744288) (lf 532527) (lf 532527)) (lf 13355938164705535475754) (lf 125351036780555)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (node (lf 99740291233317385788735498) (lf 134705074077790) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147447) (lf 7822194192156302082076)) (node (node (lf 100067236438178) (lf 8634112179761805312100) (lf 100067236438178) (lf 100067236438178)) (node (lf 16711885001) (lf 1071957875780075532) (lf 16711885001) (lf 16711885001)) (lf 3195163) (lf 94563771711528)))) (node (node (node (node (lf 1204363) (lf 1026920777309929512) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 134701583253512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241869909) (lf 999900282681540634) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 1695919) (lf 7822284272944942678060) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 1130534358286712852) (lf 12953460881) (lf 12953460881)) (lf 1099005867796758692) (lf 3178861)) (node (node (lf 101165808402580) (lf 109963377180726) (lf 101165808402580) (lf 101165808402580)) (node (lf 1663171) (lf 1103492970386636836) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 12885426183)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449862223) (lf 134705074339934) (lf 7449862223) (lf 7449862223)) (lf 1121530463204868280) (lf 8043600157037493141532))) (node (node (node (lf 11074117765) (lf 1026930672914726952) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292748) (lf 134706147213320) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 778319) (lf 1044936279626416164) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 1204243) (lf 8486529189186280128556) (lf 1204243) (lf 1204243)) (node (lf 3691405335) (lf 134704671146006) (lf 3691405335) (lf 3691405335)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 981870491076804746) (lf 8486403093894271664182) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377215173) (lf 1130514568285077542) (lf 125908377215173) (lf 125908377215173)) (lf 13651122103079349665842) (lf 15435874315)) (node (node (lf 12013854883) (lf 8634103152771341254720) (lf 12013854883) (lf 12013854883)) (node (lf 14698586323) (lf 792724797103849480) (lf 14698586323) (lf 14698586323)) (lf 3227907) (lf 8043645193033766928412))) (node (node (node (lf 352267) (lf 1053967664244621352) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 1130500272888872972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7181475939) (lf 1044953871946678310) (lf 7181475939) (lf 7181475939)) (lf 3391829)) (node (node (lf 29139004465171) (lf 14630469684) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 134704671178778) (lf 12953526455) (lf 12953526455)) (lf 15638257865) (lf 10469212171)) (node (node (lf 103914654638221) (lf 8634103147273783115830) (lf 103914654638221) (lf 103914654638221)) (node (lf 1477237857751474244) (lf 1130534359763107882) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 9224480056518695862450) (lf 954848888546983964)) (node (node (lf 94569074278532) (lf 8486529211176512684116) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406036) (lf 7453160222693544607756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303) (lf 1116978477548617756))) (node (node (node (lf 11611119757) (lf 7379517379178834346028) (lf 11611119757) (lf 11611119757)) (node (lf 16040452267) (lf 1130493676355878932) (lf 16040452267) (lf 16040452267)) (node (lf 59930430971941) (lf 130854232637520) (lf 59930430971941) (lf 59930430971941)) (lf 3490145)) (node (node (lf 10256777044239291965446) (lf 1026930672914726964) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1432179869500162078) (lf 137999447359520) (lf 1432179869500162078) (lf 1432179869500162078)) (lf 129207851638955) (lf 11543863340)) (node (node (lf 6375596055) (lf 136352864600136) (lf 6375596055) (lf 6375596055)) (node (lf 15772246211) (lf 134703328395332) (lf 15772246211) (lf 15772246211)) (lf 7986798679) (lf 8486276978811053899804)) (node (node (lf 1035927981531652258) (lf 138000521404464) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398212635) (lf 828753600833699860) (lf 51133398212635) (lf 51133398212635)) (lf 3522845) (lf 1053936877918584872))))) (node (node (node (node (node (lf 548869) (lf 109955995041832) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 134700106678280) (lf 57727649128487) (lf 57727649128487)) (node (lf 12765570287955624935450) (lf 999900282413105174) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178789)) (node (node (lf 647215) (lf 8486322023603420708908) (lf 647215) (lf 647215)) (node (lf 35737416572945) (lf 134702523645972) (lf 35737416572945) (lf 35737416572945)) (node (lf 107598382910851810972958756) (lf 999917877686157380) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424613)) (node (node (lf 100066162565266) (lf 1117009263874179124) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115490054320) (lf 1130531060557086752) (lf 106115490054320) (lf 106115490054320)) (lf 7315742821) (lf 100059182432267)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (node (lf 14765605060) (lf 134704671572042) (lf 14765605060) (lf 14765605060)) (lf 16577781943) (lf 864776894657495068))) (node (node (node (lf 873787397950750852) (lf 14227767336) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1053937981860438154) (lf 16845832200) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832853205) (lf 6494001601647080685604) (lf 14832853205) (lf 14832853205)) (lf 3309873)) (node (node (lf 3288473613) (lf 8486403088396713525292) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1130493676490096662) (lf 3557187603) (lf 3557187603)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 50029859676187) (lf 126456051843126) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042054213) (lf 1130525563267301412) (lf 55531042054213) (lf 55531042054213)) (lf 1949928) (lf 13422911560)) (node (node (lf 864779649745649808) (lf 136355146301546) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1958095) (lf 138004682965102) (lf 1958095) (lf 1958095)) (lf 2056413) (lf 105563585773596))) (node (node (node (lf 73735) (lf 1026937269984591912) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 1130485979237498892) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610177917086) (lf 828759099599880230) (lf 122610177917086) (lf 122610177917086)) (lf 3195205)) (node (node (lf 5570256915) (lf 900819985864507444) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 1130534358420930582) (lf 101717107957927) (lf 101717107957927)) (lf 66527500755017) (lf 3441021)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 1130531060959739942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2007219) (lf 16644137080)) (node (node (lf 1351717) (lf 9150611991234194735176) (lf 1351717) (lf 1351717)) (node (lf 981901281160872082) (lf 118759067353096) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211529) (lf 8486403079600620503068))) (node (node (node (lf 1663115) (lf 11543150636) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 134704671064076) (lf 7449485359) (lf 7449485359)) (node (lf 15369789635) (lf 101166881570864) (lf 15369789635) (lf 15369789635)) (lf 3359063)) (node (node (lf 10537312403) (lf 900825483422728244) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 1103472079396962336) (lf 12953559213) (lf 12953559213)) (lf 16712016073) (lf 327691)) (node (node (lf 8117414155484147122316) (lf 119859653066816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668906181) (lf 1130531061630828592) (lf 128107668906181) (lf 128107668906181)) (lf 958517) (lf 1053928081825529884)) (node (node (lf 1368103) (lf 1035953265466703958) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672278) (lf 8191048000041778364428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162391) (lf 8486529180390187106332)))) (node (node (node (node (lf 548883) (lf 125351036878888) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 137999044263944) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675210) (lf 828755800259641370) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227943)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 137998642053140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 128108474425541) (lf 127557845188688) (lf 128108474425541) (lf 128108474425541)) (lf 3359079)) (node (node (lf 12416458903) (lf 136347495612468) (lf 12416458903) (lf 12416458903)) (node (lf 869298094524989600) (lf 1130494776941264932) (lf 869298094524989600) (lf 869298094524989600)) (lf 1957999) (lf 119852807651339)) (node (node (lf 1318945) (lf 15435874390) (lf 1318945) (lf 1318945)) (node (lf 14765555852) (lf 16443441232) (lf 14765555852) (lf 14765555852)) (lf 1693419988264583272) (lf 1026906483658752028))) (node (node (node (lf 4630585349) (lf 15435874344) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 16442327048) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832803997) (lf 828759099465662500) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 5435957257) (lf 8486457131592242069548) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 1130496975025029142) (lf 29140480991253) (lf 29140480991253)) (lf 16040927463) (lf 3375481)) (node (node (lf 10404368998033136959498) (lf 7822284278442500816950) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111478853827) (lf 1130534359360454692) (lf 117111478853827) (lf 117111478853827)) (lf 1900720) (lf 704523)) (node (node (lf 2886000675) (lf 8412670166292385923136) (lf 2886000675) (lf 2886000675)) (node (lf 1513254010252492816) (lf 1130534363923857512) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1810621) (lf 119857237147676))) (node (node (node (lf 9740205138888510980100) (lf 119852807929896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 1130491476795719692) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610177917086) (lf 909828290939273254) (lf 122610177917086) (lf 122610177917086)) (lf 3195211)) (node (node (lf 14161191059) (lf 1026920777309929524) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 1130494776270176282) (lf 135801968320663) (lf 135801968320663)) (lf 66527500738601) (lf 3359103)) (node (node (lf 10478164980977407000588) (lf 1026920777310191670) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15436726472) (lf 1130511270018580522) (lf 15436726472) (lf 15436726472)) (lf 2023603) (lf 1053952271081603079)) (node (node (lf 55528357437477) (lf 1026937269984608340) (lf 55528357437477) (lf 55528357437477)) (node (lf 12544308438262509879316) (lf 14497021960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326217) (lf 8486457122796149047324))) (node (node (node (lf 9887652990688889487364) (lf 94563771777068) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 385063) (lf 1103512759985618956) (lf 385063) (lf 385063)) (node (lf 15504007331) (lf 909834889216999492) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 14295474325) (lf 1026926274868150324) (lf 14295474325) (lf 14295474325)) (node (lf 4362526767) (lf 1103475377931894816) (lf 4362526767) (lf 4362526767)) (lf 61030076604459) (lf 116553870016523)) (node (node (lf 2214846487) (lf 136352327729216) (lf 2214846487) (lf 2214846487)) (node (lf 58829979607107) (lf 16443179088) (lf 58829979607107) (lf 58829979607107)) (lf 991351) (lf 94568469331996)) (node (node (lf 88859811120685952352403462) (lf 9150612001129799385178) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 136903762026697) (lf 8191120057635816423436) (lf 136903762026697) (lf 136903762026697)) (lf 3293463) (lf 11543085096)))) (node (node (node (node (lf 1204357) (lf 900819985864507432) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 137999715434504) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 9224371956382669815962) (lf 909828290133966874) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522857)) (node (node (lf 1695883) (lf 126455380754476) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1103509461987557396) (lf 106114751766673) (lf 106114751766673)) (lf 1099005867797004484) (lf 3391851)) (node (node (lf 14563942549) (lf 1035953265466703924) (lf 14563942549) (lf 14563942549)) (node (lf 6644342851) (lf 1130500274499485732) (lf 6644342851) (lf 6644342851)) (lf 7449927727) (lf 12214951990)) (node (node (lf 4362346513) (lf 126458467762266) (lf 4362346513) (lf 4362346513)) (node (lf 7449747535) (lf 138004279394384) (lf 7449747535) (lf 7449747535)) (lf 1121531563521933528) (lf 7379517370382741323804))) (node (node (node (lf 2483200005) (lf 1026926274868150312) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 134705073340424) (lf 26941055082509) (lf 26941055082509)) (node (lf 778331) (lf 101166076264484) (lf 778331) (lf 778331)) (lf 3244351)) (node (node (lf 10805715085) (lf 1116987273641639980) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461588500) (lf 1130514567211335702) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 16040911075) (lf 3473785)) (node (node (lf 711654513434574986) (lf 900819986804178998) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14295834821) (lf 101166210785318) (lf 14295834821) (lf 14295834821)) (lf 811091) (lf 15301640199)) (node (node (lf 12013838499) (lf 1053947873035206720) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 101166075904008) (lf 6107619411) (lf 6107619411)) (lf 3162371) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 1053962166686400552) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 1130494775330652172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 193520221159456) (lf 1044936279760633894) (lf 193520221159456) (lf 193520221159456)) (lf 3244369)) (node (node (lf 14161240211) (lf 13422362676) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 138001058578458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136904835916005) (lf 3473791)) (node (node (lf 103914386186381) (lf 8634058111277509328950) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120437257) (lf 1103503965905731626) (lf 44535120437257) (lf 44535120437257)) (lf 1859795) (lf 819740897712603164)) (node (node (lf 88255274378863047984037892) (lf 8486484175180238897236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117112149942421) (lf 14496169992) (lf 117112149942421) (lf 117112149942421)) (lf 3260685) (lf 1026906483659030556))) (node (node (node (lf 95118293049477) (lf 1116987273641361452) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 1103469879568367636) (lf 11879702695) (lf 11879702695)) (node (lf 57731139264581) (lf 111063023091786) (lf 57731139264581) (lf 57731139264581)) (lf 3318163)) (node (node (lf 1237015) (lf 954873077803057204) (lf 1237015) (lf 1237015)) (node (lf 532511) (lf 1103489671583268896) (lf 532511) (lf 532511)) (lf 13355929156955920744490) (lf 94561490010123)) (node (node (lf 253979) (lf 125357748158536) (lf 253979) (lf 253979)) (node (lf 14698537163) (lf 138003608961118) (lf 14698537163) (lf 14698537163)) (lf 974951) (lf 774704903586414620)) (node (node (lf 126455515504802) (lf 9150621013826612281444) (lf 126455515504802) (lf 126455515504802)) (node (lf 136354006204616) (lf 972888579582279692) (lf 136354006204616) (lf 136354006204616)) (lf 3244315) (lf 981879282806915112)))) (node (node (node (node (lf 1335435) (lf 1035927976698888232) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 138000118136840) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241869853) (lf 1071957876719599642) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 927837191354318986) (lf 864785692227010604) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 864788446912544912) (lf 1130488178931875862) (lf 864788446912544912) (lf 864788446912544912)) (lf 1892455) (lf 3195245)) (node (node (lf 118757994446996) (lf 116560447045686) (lf 118757994446996) (lf 118757994446996)) (node (lf 1728707) (lf 134701180911652) (lf 1728707) (lf 1728707)) (lf 16040911055) (lf 12885426187)) (node (node (lf 12953329823) (lf 128658162139236) (lf 12953329823) (lf 12953329823)) (node (lf 1695947) (lf 138003609223262) (lf 1695947) (lf 1695947)) (lf 2056427) (lf 8412535038512355262492))) (node (node (node (lf 13221601413) (lf 1035937872303685672) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 138004682096648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 778271) (lf 1071957877390688292) (lf 778271) (lf 778271)) (lf 3440961)) (node (node (lf 1543675923) (lf 9150611975841031946284) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1130525562327777302) (lf 30239992635415) (lf 30239992635415)) (lf 1908841) (lf 3219847)) (node (node (lf 981871590588432522) (lf 8633977046484216512566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369674949) (lf 134701315129382) (lf 15369674949) (lf 15369674949)) (lf 2023669) (lf 15436177510)) (node (node (lf 15235080355) (lf 8486457146985404858440) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 101166210138120) (lf 14295916739) (lf 14295916739)) (lf 3285391) (lf 8412580074508629049372))) (node (node (node (lf 614411) (lf 1117018059967332392) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 134702523580428) (lf 1433647) (lf 1433647)) (node (lf 6778806339) (lf 101166478917674) (lf 6778806339) (lf 6778806339)) (lf 3424597)) (node (node (lf 46731190509587) (lf 15301640244) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 138003206062106) (lf 136902151184567) (lf 136902151184567)) (lf 136904835915977) (lf 10470121500)) (node (node (lf 103914386137229) (lf 8634112154473037873206) (lf 103914386137229) (lf 103914386137229)) (node (lf 1477237857281671176) (lf 1130514568956166192) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 2007157) (lf 85767678656540)) (node (node (lf 125355869642914) (lf 8634103163766457532500) (lf 125355869642914) (lf 125355869642914)) (node (lf 9002984002601856041108) (lf 5903651734897633214476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687) (lf 8412697168098940895260))) (node (node (node (lf 6346382602072256233604) (lf 7822239236948668891180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1103473178103300116) (lf 16040452263) (lf 16040452263)) (node (lf 57731139018789) (lf 122060287705182) (lf 57731139018789) (lf 57731139018789)) (lf 3514795)) (node (node (lf 84023517546408279781031942) (lf 1035937872303685684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 134704671227936) (lf 1581121) (lf 1581121)) (lf 1126030764498763978) (lf 900814488306286599)) (node (node (lf 778271) (lf 14227783764) (lf 778271) (lf 778271)) (node (lf 15772377291) (lf 134704671522884) (lf 15772377291) (lf 15772377291)) (lf 7986798647) (lf 8633850931400998748188)) (node (node (lf 26940786663461) (lf 138001863581764) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232909840411) (lf 118759605043220) (lf 52232909840411) (lf 52232909840411)) (lf 3178785) (lf 1116987273641295912))))) (node (node (node (node (node (lf 155659) (lf 116553870114856) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 137998641561608) (lf 57727112241161) (lf 57727112241161)) (node (lf 12765561280206010400794) (lf 1071957876451164182) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195173)) (node (node (lf 81605370723245044590002182) (lf 8633895976193365557292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1103489670777962516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 107598678058756990325784612) (lf 1044953873959944260) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3457381)) (node (node (lf 10805764245) (lf 119852807929908) (lf 10805764245) (lf 10805764245)) (node (lf 106115490054304) (lf 1103512761327796256) (lf 106115490054304) (lf 106115490054304)) (lf 7315742765) (lf 425995)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (node (lf 13557596300) (lf 1130525565817438282) (lf 13557596300) (lf 13557596300)) (lf 136356019617974) (lf 900805692213329948))) (node (node (node (lf 872488965) (lf 704552) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 134703328296968) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1810651) (lf 828753601907441700) (lf 1810651) (lf 1810651)) (lf 3375413)) (node (node (lf 5435957261) (lf 8633977040986658373676) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1103473178237517846) (lf 12282388643) (lf 12282388643)) (lf 13208400238713586335782) (lf 3391859)) (node (node (lf 10404098780955983101962) (lf 128655075131446) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11953868501719538221060) (lf 1103509463061299236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15973810352) (lf 14227767307)) (node (node (lf 1335331) (lf 8486403099391829803072) (lf 1335331) (lf 1335331)) (node (lf 16040845519) (lf 1103509466953613406) (lf 16040845519) (lf 16040845519)) (lf 2056381) (lf 109961632350236))) (node (node (node (lf 188423) (lf 1035944469373550632) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1103466580496564236) (lf 103915460059301) (lf 103915460059301)) (node (lf 14967062686) (lf 972874287675736102) (lf 14967062686) (lf 14967062686)) (lf 3424585)) (node (node (lf 10134659219) (lf 954863182198259764) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 1130491477735243802) (lf 101717107957911) (lf 101717107957911)) (lf 66527500754985) (lf 3473789)) (node (node (lf 18143888187405) (lf 8486457137089800208438) (lf 18143888187405) (lf 18143888187405)) (node (lf 13826064578) (lf 1130534359494672422) (lf 13826064578) (lf 13826064578)) (lf 2056439) (lf 954868679756480523)) (node (node (lf 29139809902627) (lf 8634112164368642523208) (lf 29139809902627) (lf 29139809902627)) (node (lf 1744981) (lf 1044931877552914440) (lf 1744981) (lf 1744981)) (lf 3227913) (lf 8633977032190565351452))) (node (node (node (lf 1155085) (lf 864785690750517292) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1103503963892465676) (lf 3154468903) (lf 3154468903)) (node (lf 15369789603) (lf 118759605272624) (lf 15369789603) (lf 15369789603)) (lf 3408215)) (node (node (lf 14295408787) (lf 954868679756480564) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 1130493677161185312) (lf 12953559197) (lf 12953559197)) (lf 1117020816129425608) (lf 1138728)) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127557845983428) (lf 134703329247300) (lf 127557845983428) (lf 127557845983428)) (lf 2040053) (lf 1116978477548240924)) (node (node (lf 56628540153895) (lf 1117018059967332438) (lf 56628540153895) (lf 56628540153895)) (node (lf 1540295949585891350) (lf 8781343810401557757964) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211543) (lf 8634103132980131954716)))) (node (node (node (node (lf 548899) (lf 126450682724392) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 134700912082952) (lf 57727649128457) (lf 57727649128457)) (node (lf 9224371956933029675162) (lf 765696604417376282) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 1695889) (lf 11543429164) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 134704671129620) (lf 106114751783085) (lf 106114751783085)) (node (lf 128108474425509) (lf 1044957173837004894) (lf 128108474425509) (lf 128108474425509)) (lf 3408231)) (node (node (lf 14563942551) (lf 1026940568519524404) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 1103475378200330276) (lf 1597507) (lf 1597507)) (lf 7449960551) (lf 119856096297012)) (node (node (lf 2214846493) (lf 15704342614) (lf 2214846493) (lf 2214846493)) (node (lf 1695823) (lf 134705073340496) (lf 1695823) (lf 1695823)) (lf 206716307161204) (lf 1035913683047710748))) (node (node (node (lf 1409392645) (lf 15704342568) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 16844980232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810589) (lf 972874287541518372) (lf 1810589) (lf 1810589)) (lf 3506485)) (node (node (lf 3288604689) (lf 8634031084182186917932) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1130500273559961622) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407277777063) (lf 3408249)) (node (node (lf 87421711769747) (lf 864791189785149494) (lf 87421711769747) (lf 87421711769747)) (node (lf 14295802051) (lf 1130496976098770982) (lf 14295802051) (lf 14295802051)) (lf 974947) (lf 1138774)) (node (node (lf 3422871587) (lf 8486457142587358347328) (lf 3422871587) (lf 3422871587)) (node (lf 1728595) (lf 101165404733448) (lf 1728595) (lf 1728595)) (lf 137455329837244) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 125351037157416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1103472078054785036) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005665) (lf 101166210482214) (lf 6376005665) (lf 6376005665)) (lf 3342667)) (node (node (lf 10403111059) (lf 1035927976698888244) (lf 10403111059) (lf 10403111059)) (node (lf 828762948696850582) (lf 1130496975293464602) (lf 828762948696850582) (lf 828762948696850582)) (lf 57731139051561) (lf 3383707)) (node (node (lf 88521223397525) (lf 1053942375477067830) (lf 88521223397525) (lf 88521223397525)) (node (lf 15436726466) (lf 1130514568553513002) (lf 15436726466) (lf 15436726466)) (lf 2056419) (lf 116554004594699)) (node (node (lf 55528894308389) (lf 1035944469373567060) (lf 55528894308389) (lf 55528894308389)) (node (lf 102762974726246480931749908) (lf 122058139484168) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3178765) (lf 8634031075386093895708))) (node (node (node (lf 95118293082253) (lf 981879282806980652) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1130534357749841932) (lf 7449468967) (lf 7449468967)) (node (lf 15772442819) (lf 118760410644548) (lf 15772442819) (lf 15772442819)) (lf 3391835)) (node (node (lf 14295408773) (lf 1035933474257109044) (lf 14295408773) (lf 14295408773)) (node (lf 4362526751) (lf 1130496975696117792) (lf 4362526751) (lf 4362526751)) (lf 58830516477995) (lf 5771689995)) (node (node (lf 270367) (lf 116561655005256) (lf 270367) (lf 270367)) (node (lf 12175256455500754599946) (lf 16845832272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147495) (lf 7084324429206577840156)) (node (node (lf 127005875298467) (lf 9150621008329054142554) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564368585) (lf 909828289194442764) (lf 14564368585) (lf 14564368585)) (lf 3326231) (lf 864785690750451752)))) (node (node (node (node (lf 1335429) (lf 954863182198259752) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 134701314785288) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810525) (lf 101165405175834) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 1433759) (lf 128654404042796) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 1130531059751780372) (lf 12953460909) (lf 12953460909)) (lf 1099005867797004452) (lf 3441003)) (node (node (lf 14564139157) (lf 1117018059967332404) (lf 14564139157) (lf 14564139157)) (node (lf 1614019) (lf 134702523777060) (lf 1614019) (lf 1614019)) (lf 16040943847) (lf 864791188308672523)) (node (node (lf 10625612834976808796176) (lf 128657491050586) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6375989323) (lf 134706147213392) (lf 6375989323) (lf 6375989323)) (lf 1121531563521933496) (lf 7822239228152575868956))) (node (node (node (lf 4630814725) (lf 1053947873035026472) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 138003608223752) (lf 59926672416805) (lf 59926672416805)) (node (lf 778327) (lf 118759605174308) (lf 778327) (lf 778327)) (lf 3277119)) (node (node (lf 11879456909) (lf 8634058105779951190060) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 134700241387542) (lf 1499191) (lf 1499191)) (lf 16577847527) (lf 3506553)) (node (node (lf 8043492070650799079562) (lf 8043681236124437119030) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369576645) (lf 134702523793446) (lf 15369576645) (lf 15369576645)) (lf 811059) (lf 15301640203)) (node (node (lf 15235063971) (lf 8412697187890150195264) (lf 15235063971) (lf 15235063971)) (node (lf 5839151171) (lf 118758261948424) (lf 5839151171) (lf 5839151171)) (lf 3187075) (lf 7822284264148849655836))) (node (node (node (lf 106507) (lf 1117012562409111592) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 1103475376589717516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1859683) (lf 1071957877524906022) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 7748434236364146507923) (lf 14227767348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675685179542) (lf 1130514567479771162) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 128108608659657) (lf 774704900767711239)) (node (node (lf 121506572230797) (lf 9150566945342316298294) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 1130525563669954602) (lf 57729259970569) (lf 57729259970569)) (lf 1859763) (lf 10469310492)) (node (node (lf 125905692565667) (lf 8634058127770183745620) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307415701) (lf 122060286967816) (lf 119311307415701) (lf 119311307415701)) (lf 3162383) (lf 1035913683047989276))) (node (node (node (lf 10537246853) (lf 100067101294636) (lf 10537246853) (lf 10537246853)) (node (lf 16040468655) (lf 1130491477332590612) (lf 16040468655) (lf 16040468655)) (node (lf 59930162520101) (lf 999910180299456586) (lf 59930162520101) (lf 59930162520101)) (lf 3408225)) (node (node (lf 10256632915856606773254) (lf 109956934729780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 450607) (lf 1130514567882424352) (lf 450607) (lf 450607)) (lf 13355938164155175485482) (lf 819749693805658123)) (node (node (lf 6375596059) (lf 126457259802696) (lf 6375596059) (lf 6375596059)) (node (lf 15772278987) (lf 134705745166440) (lf 15772278987) (lf 15772278987)) (lf 974935) (lf 8043555121041219354652)) (node (node (lf 126456052375714) (lf 9150639028225121796196) (lf 126456052375714) (lf 126456052375714)) (node (lf 1794139) (lf 8191264172823892541452) (lf 1794139) (lf 1794139)) (lf 3277083) (lf 1026915279751708712)))) (node (node (node (node (lf 1335443) (lf 1053942375476805672) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 134701985955848) (lf 129204227498147) (lf 129204227498147)) (node (lf 761941) (lf 828752502127362080) (lf 761941) (lf 761941)) (lf 3391789)) (node (node (lf 1187857) (lf 8412580083304722071596) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1103469879702585366) (lf 1466419) (lf 1466419)) (lf 61029808365607) (lf 3342701)) (node (node (lf 118759605059732) (lf 12214517814) (lf 118759605059732) (lf 118759605059732)) (node (lf 1859779) (lf 137999715794980) (lf 1859779) (lf 1859779)) (lf 16040911023) (lf 12886040640)) (node (node (lf 10805813393) (lf 136354743648356) (lf 10805813393) (lf 10805813393)) (node (lf 14966972619) (lf 134705745428584) (lf 14966972619) (lf 14966972619)) (lf 2056411) (lf 8486322014807327686684))) (node (node (node (lf 11074183301) (lf 1117002666804314152) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786243596) (lf 1103463281961631756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376087639) (lf 999917875538673700) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 1812111379) (lf 9150638997438796218412) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 1103509462121775126) (lf 3691307031) (lf 3691307031)) (lf 66527500755045) (lf 3375485)) (node (node (lf 1286173) (lf 9150485880549023481910) (lf 1286173) (lf 1286173)) (node (lf 14295801989) (lf 137999850012710) (lf 14295801989) (lf 14295801989)) (lf 2056437) (lf 15704342539)) (node (node (lf 12013887651) (lf 8634031099575349706824) (lf 12013887651) (lf 12013887651)) (node (lf 14295916691) (lf 118758396182536) (lf 14295916691) (lf 14295916691)) (lf 3318163) (lf 8486367050803601473564))) (node (node (node (lf 1155211) (lf 1117019159478976552) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1103489670241091596) (lf 3288719403) (lf 3288719403)) (node (lf 7181492323) (lf 999900283755282474) (lf 7181492323) (lf 7181492323)) (lf 3473749)) (node (node (lf 29139004465157) (lf 15435874356) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 1130525562596212762) (lf 16711622839) (lf 16711622839)) (lf 16712016101) (lf 94567328481320)) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270277) (lf 134701986218032) (lf 14564270277) (lf 14564270277)) (lf 991349) (lf 981870486713860124)) (node (node (lf 1026915284114751620) (lf 9150611997831264501844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002017000365523092) (lf 6272586616372495335436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455) (lf 8486484144393913319452))) (node (node (node (lf 253963) (lf 819749695953223724) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 1130494775867523092) (lf 1450033) (lf 1450033)) (node (lf 59930162274341) (lf 127557845844072) (lf 59930162274341) (lf 59930162274341)) (lf 3539297)) (node (node (lf 10671546515) (lf 981901273039798324) (lf 10671546515) (lf 10671546515)) (node (lf 4362477601) (lf 1103503965234642976) (lf 4362477601) (lf 4362477601)) (lf 1126030764498763946) (lf 954857684640038919)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478159274122) (lf 1103509465208782916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986667575) (lf 9150359765465805717532)) (node (node (lf 22542605918217) (lf 138003608412254) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033349713947) (lf 828747003898052630) (lf 50033349713947) (lf 50033349713947)) (lf 3211553) (lf 100059182432296))))))
set_option maxRecDepth 524288 in
private def p24589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11044d082591b0e2a0a1adcd9d041a159464d81451a6a368c35886b30c7a1ab436786cd0d6a1a8c32486af0d8618a42b681cf0396071c10481c505b601140f18061056e14fc2cf85530a9e151c2ce82b101b204746b280a91b2605bc17982d9132e1cfc4ce849709320c841b2897913420d6c04385db0d5617a42208aad017a35da220c59d1b5d0d6e22085b3072a0d6a4d0c54f0a7e125c2ce873f0b3e265c10b86190d7a176426980871342110428985b29acb1674180896a9a6b078c56ec5530a8e0b4a300c045015205b40cb80f71a921802539c6a10c39051656e814514e6045c56a47c1816e093414e414595aa051408c8adc851702b456c4145958e05bc1458ad10b4e169406c816115aa326c16d87c1028a36cc56580b700be0adc6da82c904ea2a7469a829d008e35f45678d45045617ac13481ab0d4235926dacd9d159a07fc5064d658c3a085a3e0c59d0f650a2e2d385a501b205845638c9b15aa0b6c2ce828b05fe1f02145cac70b4a036464d8ad505b614fc2ce855105160f6c0c98db511e10a2e06c8145158e02bc64d8ad5056e36740888a9d1aca28340238d7d0412080c2f28acb159a1aec01d81b10c46076c13182ff04560a2a6dac0e1136136ce02f80b7049a35826d8cd990c7936be0dc8279045136b62cf84429b5716c45624da984ea07ca2c6c58d1b4f168c35786c30d81366e35186129a1b343402641078212041c1834c9b8b3a249c2bc87411b1e364c6cd82e111c226942b2859f0b3a265c4c7858f076a10fc357866f1935366e2d3859f15aa366c18345c18b8219826d2ccc508a536862d385a5012e022c0bf8da10539368e2b6858c9b4309340b3466f8d8619ba6cfcd490c3536762ce882e9b3705fc0d081389b331acc3584d9785b60c1a6cac6c30cb5363e2ce8d8e9b2716744b54d918b3a225a6c7c2f1124d363668982f10519362e030859d044e089400f809719f908ce10983031a5e294452d8233162936260bf8d2e83c706140f14d8780c2167c0648153027534fe05a8d3e9b0b2b3c2768ad6888f111c5064d83874e11226c0c3971add342e04580911a15290603e8019007a0dfc1c24145828a36045208141149136060a3814314e5051653b8ac7028a29326bfca11146e113c5174d659aca2a740b58aa09afb03dc06080bd14e535ee02485dd0c1e021c28981ec9ae7021c69486188c2f1aec30b4a519ae6294452c4d798b3e167465f8b4e9aef03dc55640a5815602945014d7583fa080c50a4d73846a08bc5884d718c02171e35585c69adf32fc59d4d6d8166021a6b5c319071935a62cf859d197d359e05780ab142135960b68173158d29461168a509ac71af42e84d0f9a1e0a2235fc53b0b461afc3524d198a7634643404d61807601f26afc6bd0c3135761d18d529ab7175c35d85ce9ab3176c0434d57834e08a26aac1ad03d5354e2cf844c9aa3007c1144d4f9a5e2bc20f1c06103c5353665f8ad69a97012c00080f68b7b16f40434d498d5617a26a3c5e90d56176a2dec5bd0bb9189604385df051616fe2df86249a8b016402d8ace9a8700ec0ed4d418a1e21ca69fc05f02b2342a69ec6bb0bc934ee023802b015234e602580871a1b34342e14d378d4217da69ac59d037208a2699c2fd032d346e30785bd8b7a17ac07b46099a361822698c17301ed34be0a88d269a5b1af42f94d2b836608a2694c6bd0bb1349e2cf8d2580c204e254dca9b0286017c5374d2381160a722dbc5b70b86012a690c5eb0d42183a68fc0f7009634762f28d1b8d76170a68cc6cf0d4932d60328cb49a2f16fc30846958d861a52688c611010e16fc2ef41e38b3e34420eec1dd002e078a68ac0611a21344e0d681e89a23033c09e4287850e343e04386231a1b1aec2eb4a9b827e05040a18a9b14de342e01c807c9a13167c2ce8397171732fc5c54d07965a34160d881f29a0732642c54d01862e0d2a67fc0190046076a67ec59f19f7018409e4cf9897a14920dec56b066a10ac1ec41bb837606f42ad45c18b821ada67bc2e70ad616ba67ac321071933ce3578cf18d8618a2677c5b70ca20eb2676c57b07c533ae2b382df0b3133a62c1856705ba166266cc56719b1339e0da80248c671b3c3194ce5885a16ba66ac3f319a9338e272852499c310a42d74cdf8cb61b0c33b462b856206de2d181b70c5533762af858e99b7109c2d7465d8d66197266cc4d90b29335e05c829c99ab159c272859499a70f8c32c86658d9e1992668c6b30c55333e14d82930139329e2a78541194d333617385ae999710ac19e83848c870c9c00886430d7616d2664c42706fa0e12663c451198b1ac43598678998715a424a4cc18ac60ec41e54cbf80ca0e7418d837e997b182435d862289631a842f544a9895212c42ad4cbb812a0092342c5a30d0a06de35986c4836b06d40db855a99730e741a34cb780ca167451b8cb5873e0dfa659c5950b020d3a658c5250a5a09dc1d3809c8b37159c2cd4caf812e0692223ca2b07fa28da221c4470132110a656c42f19570ba42d74ca98aa2150c653c2e7194b10bc2d7466d8802168c33686bf8d9e1afa651c27b044932860dc8220993f157c2c68483193b1abc341c6c30d05326e20c840299331ab464bc6cf0d9932562af85730b1d0efe1de83bf0049324e0dc827903f5324620c8433076a10022c5c55f0b15) (q (ReplayFast.packedGroup 6 0x12cc5ac4bad812e34120fdc2b7175a34ac0fd84b9056e025c68341fb8132025c2ce81fb0a4206c45964d2b80ba18a458a817f02d2026404b859d1a56352e25c85209a572c245ad82691a752eb604b81f303f206c425c8b2d096608345d64b1583c6061c55e817f1542113c55c4a718132025c2ce84af0a4129360bf818703c605a404c8097008a16745388a4d15422af4054826d1b3e2c546d180870bb61aac3068d2b03fe2a942f28aad035a07b424e85211b5534ae04b80910b3a344c0f48d5715592c560f18a4d04da05fc55080a914e2154c2a381e505b201142d38309155e080c17f87171b5d29360bf8a4d162a02a46b38af0962b293453881e30aa6151c0f282d9024604e40c381690132025c0228d4b040607fc5b18b151a561a846dd8dbe9a9729c40b4826d1a3d352604b80910b3a344c0f48d5715dd347e0228a770cea18440f4800b0006347a526ca71030e05a404b8091008a16746a4826d149a35f453b86750c22344c0f48d1b9aae2d5a53bc0450b9617b46a54a4d9a9209b4538817f02d2025c02280a9014229346c38cfd14ee2bbc05e8d1b1a2536d61cd8d089afb10d46a48a7103c6154c2a381e505b2167c40c40fb886e03ea6a4c0971b6a05fc0ff82071b7229c40f185530a8e079416c81230272061c0b48099008a35f469586a11b7e37046a485b10f822c926e0c1871b762eac6c8c52317512c166c88b049b7f167c4904d4983fe081c09181390132061c6be80910b4a167c2ce84ed0b6235245c34dbd997e2bda6ddc5eb02d2011421980fa9afb36ec5928d7d165136d60bf81ff040e36e417e8db51b7a2c4414b8d8a9b7b061c6ddc5e516ae2d6429185b116b52b9e57785e515cd36e60548db7815a2bea6daca71024604e40bf818702d2026404b80451a561a842f586031ad62c0458285b11b23148c5844d6b82d20244022859f01ee065c05d8d9094e30afc5384d499ad60dfa538c17f03c601142d38aa1015209b453883091a92080c17f871d1b5f078c0bf8aa105fe061c55e8d9f02d234ce04385d70d76188c1464a7183c634cc5228027030e2af46cf826d02fe2a840548169008a025c6d180870bae1aec2fe85cf011602442cf8a71027604fc0cb806905fa08ac14e4a7183c605fc55080c914e2051c0354d3383c6061c55e8d9f04da05fc55080a902d2011404b8da3010e175c35d85fd0b86361c5388029009607fc5528d331b65368e02d8057155a368667e8a449b3f167c2ce83971b3b32fc55a4d91827e04ea6a4c2bf155d34ce09f817f03c605a45528aa11a663682695c267035a016c2ce85dd0c1e021c0f6849d0a2214846848baa8beb03040b9805b057e049c1408d490be934a600880871a5216e258ac59d162a2d240318d2a8c7306b417d859d0c6a18e435586750c1a177c0f68087093a0e6c6848d8984ee14822f2c1b30bc935f62d88523165935960ee81e11a6b06cc12b4cfd80be1674122822495bb356c0434a838076092453dc1b303b529462ec8086934309dc29246b1815202845758d8914a9196e05f80bd159a078c554462980c6110230acdb10601184e05b829c8bcb16740318241044d163e09f81968a7f35c40cb4495852e095a1adc045014201a402682ad8b8e174a140c0c101ed08ce20c83b50866100a0e3c07b04b1051602d82148273154c2a38c9b028a078c16c8d9d1936071c0a2823306b61ac42f282ad1a6a0b6c09c82810c7a078429f854f092a15b42af81e50c2613442c786af0d8618a432d83210b3e16744cb88e112f20abc19d8539130a106c1e546138d9a08446cd86b48503083c58282ff1b2504e60a2835b0c7a326c35881e103c6154c2a384bd0272025c16c84d303e904e60a28c9b03c6154c2a382d904660d6c6ce8c9b028a071c35885e50b4e01842cf81390b4a33f40648167049202ec69a82db055a1b346c986b50d46184c11581e3056e01140f2821105020bfc5508aef00b605e407b8d9f043117960f180610b4e154c2a3859d02fe34bc16c81e50882095c13f80b904ea02740fa85e5097a136410886150c821ae44d286cd8abe368a2f2c51d0a490d6e119814500c217940bf8cfd1a5e007c1ad45e5838e27e40a281e3154a08cc0308c9b056e367402285a70aa6151c1568ae70ada02a40b682d903ca110412c82531b0e09fc53d8029017a163c07b86b50bca1a8c35d86130b860844268804c8467071c0a28c9b1b3a1b341198d3505b6078c2a985470b3a0b646c889a1162a0a0c4b549a180c2169c2d2859f04ea0a7404580b7027223c667e80c902cd08ce0a281e3038e1b346c580611936167c2a9854702fe04e469781a1033e0b646c88a5104662c52366c145193618f40ed86b183c6154c2a381b105b1192614183008c7b01842d385a50b3e005401f803b027604f40bf8166846709d414e41c7855a167411981c711c108ce6ce820d055a157c6d186b10d6618f410481c5028a078c0308c9b0b3a06340bf8add19fa34bc00f835b1b1619240e5830111e208cc1818b488c93051403081c502fe34bc67e801f1b220d6e2d3859d04b609641398228855b326c0a28d3505be16744d241c79b3a073c0e581c7041a08240e28c9b028a34d416d8565008a078c03085a70aa6151c2ce856d1b460d6c35686b1055a1b3c359896b112e2674366863d060202a40b782f305b2) (ReplayFast.packedGroup 6 0x4ac1fe8b8a8c4b0bec146859f0b3a16c45a18625073236ba312c62516ae06b407d8adf00b205a4022859f0b3a021c2ec86bd0c32086c31ac4ed1b5d189607d8adf00b205a404c8097012201142cf859d0452008c0d381b306fe2c945c381ff00560e642ef8087093a175c35d85c31b010b0616082b90d7d183e276899685f70a2c0c08db885170a3414580fb02d2025c04880450b3a2a745548abd00b218946cf82fb155a08a401181b3154a07fc3078ac504de18d42ef80ab014236845574635813212741a7460f851603ec54e828d157a024404c859d012e0bec5568229155206cc55281ff1b3e189402c8169008a148424e863504da177e68881ea85f70a2c1468abd1b3e2aa431280fb153a01640b48099012e01142ce826705f62b14290849d0c1e07ac30886750bbe021c31ac0ad1571183e1018207155e148c56042fb85160a342d88abc851b0a2c0c48aa9051a080c55782071582148c07d8a9d03fe2a942f28aad0c4a01641368183154202a40b4804505f62b142cf859d0436186435e8cbf0bb22ad41cc808685f706241458aa9051a080c55782071582148c56281ff154a1794556859f0b3a13b46ce428d8516062455481831542154c2a382d9051a363c52a862501f62a7402c826d015205a402282fb0c2219d42ef808706d635a455a42fb84da0bc40f4428d85160624554862501f62a7402c826d03062a8405481690132025c022859f0b3a183c0f5849d051a14845578ac5197e2ad41cc80870bae176435d86bd0b9e186417d8aad09da086a146c62501f62a7402c8aa1015205a402285a704fe0c246c9828d158a144465e4625812e02442ce81a7035a08a4556460f83120a2c0c18aa1015203ec54e8059155209b40b480450c2219d42ef80870b3e167455c8cbf07222ad217dc0fb03122a7402c8183154202a404b80910b3a089467e822b0cb6291207ec1690c2219d42f6843701f90a2e52686250c1e0afc07a85530a8e0b6440982bf04da03ec0b48099008a080c0ff82fb158e35bc56a8ad115960c0c2f2828b0e2e18e456742fb83fe080c15f826d02d2026404b80450b3a01646998af11b722b9c0d682fb0c6a18dc35586a10c1a35ec0f686b1161134ce10182bf030635846a48b7506062d8a48fc91f124132f61378045015634ca146c2610132025c2ce8521093a07ac65e828c9b7708a45774d8186920d440274d738d8635ae353853a8c1f0bf43128a4d01ea03ec2a98547057e0b646b58d6f0c1e204c6a4c05904da05a40458097008a080c0ff820716c62c945d4829d0bca1f04291822b16ae29a45d58b91035a02841ca861d9ae60852307c059057e09b40b4808b012e01140c182810bd61a84307861d1a92080c0ff8af115ce0a740d6822b042935be56f8183158d35ae15f8d619b7e247e21f891e8c4b293407a80fb0b3e154c2a3859d159a2bac0c182d91686189452a83fd1add34ae178891e94ab0bc46df4625949a2bac0c18b431aae025c07d8acd00b205a404c8091008a167c2ce8a55165e08a4112802304560dfc59d83fd161a0a5c59980ab04c61892586c59f12c929565268aeb03062d0c2cf8a5512ca10fc4b14a55949a2bac13481831686355c0cd8a5516660c0c59c4a5581f62b3402c81690116024402280ab0c4a08ac117822d14aa35845864bad9686113c59f4b15889e2d8253fc04503fe00ac0254a71852e0c22526c0fb031a03d46d6818a8cb7009c32d46b1893a148232dc14300d107ee5ad85e5165903ee0b48099012e02442cf85530a8e16740f1818702fe293458a81fb01f60b643588b4315d635f46c08b2f1b1608a4115801f004604ec1bf813f1676017432d82ff1b7e2ccc6dd8cfd0d4229542ea80688cb735f435881970c02180c32d86a114fe17546c3806914a903ee0bf8099012e16743148a71175a34ac07d4bad80b62eb207dca7102fe03ec3148bad95de113c5a840fb94e205a40228bad01f634ee134808681f707ec58a8169008a176c35585e901f52eb60bf8db894e318a40fd8b1502fe061c0b4808b012e0244022859f16022d5c054805b04d229c404385d70bb61aec35585cf0bfa17a46b580f705fa0bfc05d8001017a2d8c09d8a93053a04fc6c3822b00d229a2538c1870b3e16746d541fb962a29340bf818702d2167c2ce82b703f62d0c580862916ae016c1348bad164a29c469d8dab9b5636be65f8b869b57026404b859d0732352c5d54a7183f6061c15b8a4d16862eb4592862916ae048c09c8099012e02442cf859d041a07cc5d4802314e20dfc5d58da389da2e1a0fdca4d02fe05a404c8097012201142cf859d03f61ac45758d571afa36045978d8b045208ac00f8023036604ec1bf8b0d027e2cec02e8da30d7a17440348a5519fa2ccc17f826304120a1a6d1c5d90bfe021c17681969b0329346be8d570d62048c09c81690132025c022859d00b609a404385d70d76170c6b48b3b09da2d1c29084ad168a01341ac8b3e9afb009c0148a551b0e29fa6abc59f0b3a36020fdc099012e16740fd8d2b8736352c6844d0784e22d6a588c2ff051907ee0fd8629056e05fc0b48099012e0244022859f0b3a07cc00f802302760dfc09f8af7169e02a402d8269010e175c35d85fd05e2065a0fdc629056e2c54091813902fe05a404b805d03f613b45778271175a2c4469d820d03f2))) (q (q (ReplayFast.packedGroup 6 0x2bda187c351061e0d1a596c5d90d7a17cc2eb86bb0b8605d410cc06f00b2011410c812c8bbf09cc592400580de000c2cf859d04ee148465f8523093a2c9400285df16862ca621b89888bbf05d40378059008a09b404385d90d7a1934007835906de2e22007c045154100160ba8059008a00140078b4506b22cbc2ef8d3a964b16740318225158f0a6404e45df808a3432007c00f02ea0164022826d010e177c2ec820703fe1af45c48b290be6186417d85e516b100361c7806f00b201142cf859d02ea0e9431280870bb21af43268cbf162a003457b837386e62b1a57bc5a506de2bdc6bc400d808a01bc1d2838f00b205d431280870bb21af42f9800c962b176435e86190be605d402c8ab903f60bec2ec86bd0c9a0e3c037805906de2ae2580cbab089e2c2257bc21b07110036006812c95e3167c2ce8aeb80ca0dfa573c275013929a6531821b16a118d613e863493ff09f41b646b1808a12742ef8203040e1ac2146c0450b3a1484291849d051a2e5231ac521095e14b2250c3a7173101be6d6806e8883000c6a941fb8bae1aec2e18b5b00c611045a38a7f03f5127e15f8d1e87ff098c1368b3287f7167413d82b98a4212b429642378b3e000c6c1406f8b3a167c65f843500de02b45c8421b84e633f2037c435170e01bc21a8bab07320164022817504e2021c2ec86bd0be61864326821b0c5218d45ab421b80de10d45d5839900b205d40228271010e176435e8619168608dc5ab84ed035a086a11bc435168601bc5d5839900b205d40228271010e0fec1ff8a6916c6080c0318271010e176c355860d13fe1674687822b044e069c0d985df03d22c94250849f057208dc35f4a6980c6175c35d85cf086a01642ce827319fa0894534822b15492b062d88b98955f0c6405b838c954b009c03642c185b20434168412584ea14a2037c59f0b3a32fc21a8b8707f60ffc4ff8059008a2e44056839100de097413b827d04f62d8c5a18b57040606b40ba80870bb2176c35e86ab0c321834687821b1a2608c427782c080df10d45c38b9107220e940378b5702ea10d40928b86851b081c2ef41258b3a148424e8391015a01640228269010e176c355860d06da12b45a1828d175101be2ce8435172202b402c8003008a169c0318441044a08a45a1822b03660274592829903fe2d8c12d82611a1e01bc09287569543021c67785d694b702ac0508a5a8c6f113c57b428d840e355210cc001009903ee2d28388800703ec10c80ad15b2000c04c80970b3e167431b81831ad22a841b6828d154a2e1c3078baa954b16c404b809900060864056836d17310a3604b809900060db431b81830c520a32550c0991ad218dc0c18003012e0db45608ac70c6e0ff410c80ad03062e4254dcb99152716c45c846379b7208660018099012e167c2ce8219197e0db4550421981f6000c3148d4502d2026404b804504322a6c0c081830c6e2a4c04385d90d7a17cc30c864d06da16742cf8cbf051a2b545578aa495ab2b14557c0c102592a9655a82fb06e52a6e6d680031536025c04c863695372abc0018a93043203ec3148d4502d2011404385d90d7a18642f98d4502d204ac0b4808b051a2a6c2cf859d132e32fc2d88da295372c2454d822b025a002c10a45e18bc2021a10cc0fb000618a46a281690132025c022859f0b3a08640c18637154a2a4c04385d90d7a17cc30c864d155e32fc5608635158f16c45c34ac197560ff455c46378c520db432d42199b5a086231ac2fb0c6d08660018a930c522a9407d8d4502d201142cf859d04d2021c10c85d90d7a17cc30c8aaf024e002c10d8ac10c6a2eaa549c099012e167c2ce836d1b6a36aa10cc13f000618a4552826901f635140b480450b3e167404385d90d7a18645578ac117562c0465f814102862e1c5498a6909da342c115821895830ff42d88ab98b3e16745c54aaf8006026404b836c954b35e41fe8b569483026404580910b4a167c2ce8a40851b0a345ad4aa1800618a407d8a4d82723614571437389da0dca32dc2691a0d18e62e386548c6f13b41b8436d8b3a352a17dc269001a003c096836d04350a362d88b568517175c04340038516060431b86390132025c2ce82fb0a4212741458181051a03ec022800315be2c0402c80a9149a196c2ce859f17222a7665f8391170d293600182fb051a080c1038d9116c5196e0b480870bb61aac3068097012216742ef8d551a35000e31c8099012e167417d8521093a0a2c0c080fb02d20244022859f0cb6000c56380a9148a29341148023034e0dfc2ef805d15ad29366a28acf035a177a522c59f0b3a0e5c6a640038cb618e404c80970b3a0bec290849d051606040b480450b3e01640018a451b6e177c1cb8dbc948b025c048859d034e06b46dd400380b2196c31c8099012e167417d8521093a05a404880450b3e02a465f8a45034e000c0d682291af20e5c69c4a458bbe0e4c38bc39717051ac62568b648cb7080c10382fb05160604286865b160a2bc232dc2fb162a148c2278b948c7309b414581810c6f0a345d68aea85f70bec312c27104da2d1a17dc2fb0516060414680fb02d2025c04880450b3a18945a38ae316122eac6848059010e175c35d85c30c6e2d6c11481b314fe2cb231bc0fb15c601640b480451a12021c2ec86bd0c3217cc045859f0b3a06b410a822b1536) (ReplayFast.packedGroup 6 0xa5c52040c38006030c0c4813c851b00046bf4237800228f2118c5b1146d000e001821b01f507ee56e806c82731e4417887a4818b154c2a382d90002167c50c8a0b088e0312001c003027200042cf859d145628f427689971aba111a09cc277027202e41d2809d1aba00042cf84470e6504e60008a0d1aba04e409ec001146d04e632683fd0c6e2e0a061c3fd0c9900360008a11016228ba001ca1d000316742cf8cbf000200342944001801a0e9414683a502720e94001859f089a00341d2800100c2000c061859f027a08dc13d802107fe01140fd8b33165e35f45a1805b069e355c2568087168a175c10785b683f700341d2800100c2078c00180c30b3e04f411b827b00420ffc0fd820304620d3c15c849f15690ae60d6805b008a12743588d55072e184455e8675057e29da0fdc00d16ba01740fd834e846f167415c4231893e2ab20fdcb4903f606b4358400187fe0004001859f15ae2b34226800107f62b3c02e8ad1015608dc56f8a45046104e600080030b3e113411b40c3800602a40558d4f14b5003e13482631691003600680030b4a167c2ce82fb018618a413a800f06da01941bf8aaf15cd030e2cf859d197e003431282fb0006167c220800f089a09cc0008237061e04e42d880c28273167c0308003027a02ec0f180010272011402e839909da2cbc55682bf01ee17ac35085dd010e02a40508aef1a5e2962187c001046e167c0308003027a02ec0f1804516b62eac277805b1b6a17ac35085dd061e021a220c0030bbe0db2187c0a901420c3a007c5a70b4a167c007436d8002293217dc2fb06da026c04a80010272000c2cf859d09420e7c56c8b83027a13b400f822916a10db60068a9b05f7026c04a800d0002000c2cf83a3046e0db4314865b090a04f400f82fb03e90db600083a3046e003431280ad01360254001859f0b3a12140f1813d003e02ec1148cbf071e000409c804506da016c04385db0d5617a427784ed1676110455a44ef808a2b142208b4686db0e3c04d8095008a0db45978aad00ba0afc0438d471aed1216056838f013602540008139008a167c2ce8ae3197e361456b85e50436089402e8acb149208ac043802b1ab601b2220c2bf01ed0c3e5848d2f14dd01be21b89e2801b09dc00080030b4e16942cf83a5001a2b64007c0611a4e04f4064806f013900362ce85a50b3e32fc006805f0711003622083a504ee003c134805b0002000c0228d5d013a08dc18780b9010e175c35d86510a46110428683ad06b200345d444418002000c05480a1015a2bec5318d2f15b1003e00080030b4e16942cf800f0c522b3c0308d27027a03241d28ae700df02dc05c8166801f01bc13b8001000616741d28521095a2c946bc8b51165e2d6402e839104da0d646ae8237001d0db600080030b3e167456b8b4f1aa204f211bc17902fa2af40f18ade80df02840568a688003000c03780010156028405682370b3e16745b08b9914d216c44cb8b9109da2e0c1cf860e846f000405680a10156027c0018b6114c609dc02f809d15ee01bc32641fb96ba0e5c5b1400585fe2592000c0050002000c2cf81fa8433295458640c38b3e16746d7400b871e0fea002c237000205d402c80450432030c13180870bb21af430c85f30e2e0004002806f00b2167c399812d0256002c05f813f042a08ac117822d151a298c58f828d007e023c03e4237800a14a2118c045010e176c355860d0bae1aec31182031b19030e10c800100de167c0618b3e843300040028b60800300041ca8391061e08dc55c40c5857e2482061c203105100060028529000a00041d2828c800305d41b6850d000a01bc02c80450b3e167413180870bae176435d86bd0b8617cc30c852d097a00044cb8219025a0d5400580c501860854118822d095a265422f857509461a3434786cf0d861a0435384850a76264c4fc849313f90006002852d06da098c1d283fb000212b41a8835506920c5c5a6436d8a1a00140378059008a167c2ce89fb02ea32fc1d283fb16ba27fc5a48b3307fe06b44cb86b1010e13bc4ca85d90a5a15d435e84bd094617cc347812d0d8603140618d6a851b167431a400180b2011404385d90d7a17cc2eb86bb0b8601bc5978203009e000409640058006001413a8441071e0a341b68db50c1f167c2248b908883110400282750c5201bc307836d15822b52307c3a3074a2c042d8860e96030e945cc4af7874e2e4238bc62916a1110622080050e2e27fc56ac62900de000c2cf844d0c1f167c2ce8b57175632fc3078b868e2f1c5c22089ff00091c5e220800504ea01bc001859f0e2e10c42d88b009527017c03283888e2f02e4399809c8c9b167c594444182ea001431483a50cb60164022808700de167c2ce8b15132e143c4ca82fb89661492146c38f1aa60c3a006c44f1609001600280030b3e00340fdc38f089a167c2ce8cbf0e2e2e42006c00d07461102006c17500b20014006828d0c4a2a4c0ba8059008a021c2ec86bd0c9a18642f9806f03f60bec55c428d800609dc5928b3f16a209b40d6828c85f70bec1b74a9d8d7a19321b9c06304e60272002cdad000a0c3e2cf859d07262a72002c00d000a18942ce859f197e01640ba8045010e176435e864d00de2cb41878af706e605d402c806f0bb21af42f98b0115aa043c5d24af78bb21af4326806f00b2)) (q (ReplayFast.packedGroup 6 0x28c03480fb1a7a173a034c14700d11a8e2b481e08d4311a422344b7830a033c09a4033814e00cc03644b58056013a0f1c47103c511161fb8444863f008406580cd069e12d425b855a83d30c7c18e855a81fb0afc07e8d2103d11a7e69080f68d3b06a453f869b8c1207a234cc36106911a4e1c9828a8d2306dc159468d88c6330a343c4190b2d05d61ca8aa0824f05d4093467d8a32027233dc0c7020919d61d1834e8ce70e8c1a6466b88c6126a2f1c5e30ba519a618b866187460d1a32dc0270095195e21583da8ca3008c0f0464f895a0d3a326c5670b5d192e18b834e8c8f10ac2d74645874a190618b83488c7f0c5c1b083448c7700ec05a825102b7056c03e4637866e329c661463587c618c62f4853a8c530c5c1a2462582ee0a2a311cd1d09fd18861ca83ac8a9b16dc2f8845085af10bc0ad85ae859f0b3c2a682d683f7015c0fd461f84c62c421adc05706b518662b38cb281f705b407d461180ae2a92307c59f196d013e022804e809701140254051808a0142026c0450099014e0228052890f158424344898ac21222093c059024d07a602481e880db015c036421780b6085a094c059025104b602c812c80d3015c034437180ba0dc2095c059025507b602481ec83d701240f540f9808e03e207bc04701ed0dbe02e836e80d7015c03542b38aca0aca158c56505610ad62b282b487a3158c1e843cf8ac60f3a1e6c56307990abe2b282ae8797158c1e5448b8ac2122a240c5610901120e2b084828c1b1acc33446078d66191a2dac6c30b69180e361861e8bf31b0c2fc40118d5600422f1c6ab0bc50a2e35d828a8a071aec28145fd8d76192a2fdc6410c7d17de32086308beb190431045f38c8217ea2f8c67d0cf517ae33e86728bd319f433545e58cfa19822efc6a30d31177635186908bb71a8c34345958d9e16522ecc6cf0d25175e367868c8b1f18ec2c745d18c76195a2a9c6bd0aa514fe35e853e8b771af432245b98d7a181a2d1c6cb0b4516de36485a28b6b1b042d145998d8e168a2cbc6c50b4514ee354853a8b2b1a9429d450b8d36142a2c7c69f0a15154e34e850a802316ec008453f8b720042281c5b50021086e054804504351406022816b0156080c0148141043513fe06080471a6108660b58218892f15a424b44fd8b3a13fa114c0630451088603182208447018c111422580c60892277c0631941089e03182268943159c2ca43db8ad60f6a207c59f081d126e2ce85028823167c20844138b3e104a206c59f081901f602f807c893315a424d44858ad212621f0c56b07c10f762b583dc87b315ac1ec43df8ad60f7a226c59d0a01111e2ce84fc8883159c2cb44158ace166209bc061026d04d603081348277018409d43ff8b3e10521fdc58119b10dfe18d8cb886db0004519436b800228ba17dc00114310a360008a1485030004501421b8a7e012a10cc059017e050409341e388de00920a7c2e504a503f60ba8049057e0a02052ca730bed021e2d68304801f10dc459400d8c76193a002c6bb0be1000e002800300020034515805d02fe349c0a7813f1a5e078c0008a21141602945018a0704c6011c0bc802f001e01a42e886bd0bb20bec517400f800208ac1178d8b143900360008a2b000a0034314800f0b4e0c24001805d03c600045108d6714162844023817905fe03f450380bd0436061c51b8397010e176c35585e901ee03e415b84330431086e00081e31416011c02e859f1a4e04fc0cb86030d421774043838f072e113451b40fd8002287451085a71b0e280c12b822f111100360008a2b000600140f185530a8e0b642d383090432048c64d836b00ba0ffc0f1800d00c200042cf8a191442359c5058a11057e05e417f80870bae176c35d86ab0bfa17a407d8a070192163c09d40fb817a03da002c0050006000407e8a3d000216c451b81871ab90016001800502fe34bc07d421580022892002c00303c6154c2a382d9000906b60e78c9e801b011c0248aa8800b048c64d81e300c2000450c8a2b1422282c024826d00ba05bc15f8005147a0e642768a1d1b16179410d822b142a280c051803103f5001602e80490002167413b8a2f001a0e4404385db0d56183400281ed034e06b41148a1c800b09dc2ce849d074a1482001c2150006000451e800503063572001c0fd00050a1e0c0809c8463040406b42159b5a0a3207ec3a513fd000e00182b8818b018c651400b84f61482002c0010461000e0018529018a000c2ce800500c609ec11481b30016069c1ff80990a4212741b681830302000450c8a371aea282c02481eb01820afc07e40c58b4e000c2ce800500c609ec11282290366096c00580b5074a0272005c003000a1674031827b044a08a40d9822b07fe05d402c8001001628840008a191422359c6ba804905fe0a1a002c215000a06040c180c4800b36b42d380030612001210ac001042a28aa1b6c00114410c3e2ee8086800b00042cf8a211422111c00242158006085217dc3911ad908561ff817500b2000450c8a2f143a288402480b3072206b404385d90d7a17cc30c8215045608bc1168a03142a017c01d82fb1a7e02d4503807d017e04fc09342fb8b3e360c146400380060ae60008a0c827b070c01240038002000c51540c3809217d2001cdad0aa6151c06182d9000600040c580fb027a111c10c413d8336) (ReplayFast.packedGroup 6 0x327a6dac0e11b5f0f445a382b48293064c0a44dad837209e41144dab96062e9c2278b92946715842828a329b4f0f346d1c539056128ce22d8a329afb2e6c5c64d6f84f614a25cdcafd089e2e6a6aec2e316e103f613680fc863f0e9418f4b918ae235f25adc505172101a62138b5a805f00bc03444058832101230fc269028902be057861e86b7009c1ad436f87220dba224c187089135360c38d5c948b10bc5224ad78a0a2b5a308c41f157103ee02380fa8c1f028430840018002183a692c0590b3a167c02e8d4c8277167c09d80210b3a349404c8aeb000512ae2558d6e89df09e42774da1874e367e13d809c9b3b0e8c3544d9383a208f26c8cd990b15363e0e686e09b1b130c0e685091579361e13a81f89b0b007c00a81e082b707e413e8124816b02d40ad4d83836207da6c0cd1d009935fe01f80f29afb0ec41f34d7b8776103a556c187155907ee053839503f535e623680249a0715b468185b286df0c441b74d77895a32ca06ac0d5081633ea194c03706a611f41944449873e10242244d7588de0dec22347699aea35dc3b481cf0ef135de0e581cd0f1935d63a8876103a21d4a6b7c5490a82153c2aa81bb04ea07d26b6c03d00f93486690858a9ad710bc0b34d6788560f7a6b0c41b07660f2a64cc5b3193233726aec409026d356e2b583f49903076c2424c77990231dc2768c5e9aaf109c1c440e3805e028c0714d559986354e2aa83de9a9f0cf46a74d51885e0f7a6a7c4611985352e08c81669a9317043664d478bee0ad26a2c57119b934fe2c58cf305611a760ff869c9a772bc40014d3388362d3a698c1ff186934be29982b09a4f1abc6788b5c9a4316543564d1f88b614142414bc788c2125a5e0cbc71781346e22c8480893f09b424f4d1399e20ad2071c14701c5344629c853307c5326e64d86cc9a1b15b42d94d0b86fa111a684c6af1a0f33c415745e383a2142424540e380d6178c0714cfd8d06199a67bcd950cee107c2294cf5853a14b25d6c509175933be1d88cec99b7160c16e8440978b07f40ff8bc499b32d8c1574cbd85ce32ee2cf8cda978f07f45e34cb985d201ec12d4ac185d22b02616c20303fe30b2318c57b0c6233b259fc5ab167d07ae0d4826f03d532de65d834899670e941a44cab811e023429040d181a20412651c5990bbe13c223ac5610c4e17dc2ca86b908ea162a64dc6af0d0612025d4c53705652e461928b4d88b61202298c5310a662d325adc37d07152b562308c9a8e83106421a84008e5f0ba403d825687ff125400941df81b20aca009c0130e8a157c38a86fb16b632546d3841f08321ca45a287328127157c21086c880271bec38a8ad5002600745d480930882136439e84df0e72077c37381cd03ce309a049c095012616041ff8b9108861cbc39e84370e8214842878c80994319941f24b9180ca018c5c84c9b89ae330a5d6c1cd09152eae2c084409753024c00e81f287ff0254048806500c2152c22583fe95a32b44229453b8a762e962f283ca973310b467b4b95885e0e225c8c549093528be2da8a2e9717145c2934b89866e330a5c3c5b50d5e1b325c1c05f0026018c00e81e104b12d962418b638bb618b256acad50df61256172849496bb0a841584ad585c21d1438a8ad505ce32545b086af16ba1ca25b0c05f00c210b4076816496bb2d6c2af841f0b692b565ad855f0dba108456a4b5b80ca018c28385090e8219ac39c4b598ad216ba5a8c45b09052d3e1d983cc968b0194030842516892d361e68b4985622d1e2fb8662968b0eec2094b43802600740ed4b3f8d46096259dc5990bb61202599c259165f004c00e81e0892b017c0318494820f16b40834b158bee2c52596c027009a0ab43084b2983420c1a592c0e10e11281e5038596963f29bc1e54b158d72162a588c279037207d2586c357041a11f441d4b099a3a03da582c52f0a6a0f8a580c1bf0382156a281c0490352140a34cc3170d310e5e02e839705152bee1078c5495ef02e4577c18301392b8e1d2834c95bf09cc1208add8366088256ccc9d0b152b5e22d848895ab369c64a46398c720eb2568c5f10b6d2b3e0698cfa959b11ac565c5850ab52b1e14a82e500e6095a562c185019e0412552c39d15492b06217807b02cd2af622c848295730ec41e64ab58bae1a02557c58309be1102556c0c9026906f61dd81bc95530eec1ec4aa586360d2254dc59f0b5d2a362b38caa94ef153c2d74a73854217dc1574a6f8bca16da534c43514c7106422946cb8a0a1b2a52dc55f0b6929561dd83de949b16742d74a4989c2330a522c07b071929061dd833d07bd28f621b8452946f0cec1f04a338b32177c27a4a2f8d5e280a515c33d09092896218840e9443282c1e64a1d88c6111a50cc42706fa103250ac467004928462d98a0d8a1a1492202c4350809282e2f286b719b9281e32e83cc940715b466e49ff8d5e33724fec321090127ee07883de93f3119c23280248d8f108436349e399ea0f2a4cac3bb081922ce1488ac68d77106c35d414d81c205323d2c11702c11c5e23184968d9f0a5c29446cb80ba016c35e46c99b4e3372363c05900ae052e0c9814a8d8b08cc360c6c10ce11b0e0c683068d83366466e46bd88b613d235dc3b3080d1ace02f80b501391ac600a81da8d57109c20946a9862e0d7c1a346a7807e0782352c02f008e)))) (q (q (ReplayFast.packedGroup 6 0x143c4d14c7b8b6231ea788c20903fa2ef2787c13103320582634cbd118d2080c62a4f0d876a10fc676491f923e16ca402c4c510093c2e0b38165033233ea784c4311a053c1e17181030239247e178891e831706640c54f0580f62e52066c0cd0d993c0e36686af1b2a35844b242ff98ce0bfc6114bc3988a30b45e14f0185e224a2066c2f10d5e365448e8d611241032e06580cd0ab537be1f984a092a315b44a84d4b885a352c1ed419f833e37ba77ccef9188a081c5e14eff885e0e2a77ec42908193bee2b482e9194b16746524ef9840a083c5de4ef791d20bc44644ef583a23a7a27ac21306d213d2278c45b09e13bce2c284ba8beb17d411f49518aee15e44a84ef189ba128274ec68f094539d61d98e749af33a74241446b88d635e2777c335070911d62b984749ddb0cbc1ef4eeb9dbe08ca736c45b0a0a39b2774c0b11541336620f8842994332843564ad799b22b5a773c5051dcd39b62668e6c96a3142428288be8b2b2d4436644758ac20a842ca853b08ea1ab4157847d0b1527fe2b989fe9dcf162c5a8cc9d16a13b9633286ac9dc7160426c84409dc301dc6b54e89839e3a22759c4e51d653b7e091816096530b845944e378b0238da76ec42f0c9939ee20f8e7a801f10d400744f388b613ca76ac1cf1da917d62fa868a9db7107c20c89d29db3107c20c88fe9daf0c946b04ed59c562d8c5a84ed383ce1292758c3351d6138462b08e108d8b15c43624ed18b6a28463688a109d9f19c432e8d60942315dc21b8a109d670fcc7594ebd9d7a104a3d2c1190f493b36047844a9d9716d436885b29d930a84315461b8356004430d81449d6f06cc75b4cc7998e3372565c56908c22b2a41ccec9098a131c41c4ec9937a13444234ec788ce076a6dcc42f00ee36e2762c37507093b0e2218c7c9d83107c1e84ebf88322762640c023003211946404ebd873e112a6e6cdcd0cf13aee21b8435120d2e1e2af8b869d73018402f81648c5715943154eb784e6088a75ac3f11d670b842cd4eb1885a03b41f783e09ce703b47394df7875e14e46fb4eaf8ae2385a756c29f055d3aae0e582ae87f30fe47374ea989763a9e1d283469d4b10dc6814df79bee0f7a751c1cf0ff53a860e58e2a9d3f1b3464f86af0a6e341a74ec53319b13a6e01c807c9bb7376c3664e9981da0f820a4c421029129ce2848a729b1336242924e978b060fc46754ba999a22ea2539c1d114e53a562c2846d0ab53a4e04d808f053a14a2748c1d1039e1ff2747c41908421f8a746c42b00ee37fa3c5c41908421e2a364c55f0d913a2e29c87409d1307443fa47bb88321eea743c42b1d0b03b41ef458d8abe16326d8c1931b613a0e6d28cdc9d0303645ae4a2f8abe28ba73fc46109a6330a733c5051ccd396e04d8e5a9cfb010c01f83de9be337c43a04a738aca29ca73dc41911511f2620c84210f9139e666386cc9cef141456c8b4c9c7b09fc71e4e75876a27425d2c5090b691a263448b4c96b70c945ad8689974a1a223f7c1d1039e1fba342c685169939ce0d081669ce30c941e54e6f8a1e15d42d949ff854235cc4ff4e6d839a327a735c1a102c139a6272859a9ccf141c44f4e6595d6398e1d085249cc3072c4224e5f89ca0fcc2cd4b4996920f4272ec4370b65396e047829d0a5539662628cdd0d6a17742514e57854215f42ca4e558a0a141c4384e5388be143c2514a158932125c1a08a149ca310842da49a1934214b26c4cd890a59393e2f48e4d8aee392e1d88e49886e0f8a723cdc30c212abe16f8aae963f158c58f4e458b0638d2706ce0d192934262b681d10542342466e4e43883e3782720c1d10a12038415a84231c7f158c0db4e3d831a0c0271dc193060138e62658b5a9c6f136471ac2df088138ce07084231bc138c628685289c5f136c2924e2d83a238ae15082ae9a8f351c2d14e2989be1492713c1c51c31389622f850f09e129ce53985a29c470a746e94e2181c2378270fcb63056537862988de09c3b32743664e1b87ea314270cc46109a6125a55ec1cf1579368e6d183ce9c2f15943644cf7886e33dc3084a6f94de0f4270ac43715a1384e28285b49c23116c2828e0f8d0a120a706c2a11a110b5608c82d49947116c2828ca297cf2f9c2d88be49c17134426288589c13376c66e4cc588a633142c54e0784920e32702c02115d527ee215833f13f5380e172864c9c03157c2b089169bff0cfc1c64dfd803e0084114809b15d5379e04b80991bcd37ee4f186cc9bf306841844df781b20ac26fac2a1056537ce19b8a448c2b185466e46bd8a0a1af26f8c539055d37be0cc809c93c710bc3578d9513c5348622f856f1a4137b61d0827b1bcd37ae0e081b3092d37a6172829705b60c126f3c22900462baa360c56d0d8237626f2c33715a9378e1908cc29bc333746d3c6af19e236546d34d919a121b3234bc56d1b221a5a697c5b50b2e1abc6688d2f0b15377e53783ce8c4f189c1574ddd886a10dc4e54ddb9a261aba6ecc3b30e8106b626681ac9b630c046d8858a9baf00640f04dd58a7a16ba6e9c3a10a5128861d88a209ba3137c24b4dcf88be143c27b4dcd8c1a0f8a6e5c0e10c2137261928cc09b8f0cdc2424a218ae228826e2c0430719349e6938c949b87198c2fb8b5c9b830d046dfc1d9090936f62af8563120936ee0bf809c9b730d041c64db78ada) (q (ReplayFast.packedGroup 6 0x73c6bc4bc188560cf41ec43a7874e3cf25dccc2b17822ee2615cc2b040607fc6184c2b985608246244ef58ada142477a4f8b8ad6167c21285ae9a1b10d46864f89912638e643281cf0fd934ee69d831900052b6656c8e389f0f3304669c3b119a53c962348f249f0b145c35041618b5616a40b04f838142013a2f0c16f016217827c0c42b07c12c962b184230b691ca659287289eff217440881d10ff9245e0e581cd122d3df67be88cd0396220a7bec1cf039a218a7bac02b1ee93dee015804c8d4f030407c41b5836a1a9a7bcc2e702c533ce2b884d10b1633cc7554f7782da35c209bc3f7026d3dd6104804a857304ec15c4e1f804e0132696c36908192f7e0c381348bff016c02c8bde8bc734b42ff42799c3e178a035c143006201aa0dcc1b904f207ca7b9c39d06360d3a7b8c39b072a1142161c04700920b0a74fc37d0d5509f613e81f89af33a7c2978d7894c710cc53145c18b8235124ffc56513fd3dbe1c883ac9edb07bc0ed4f6b88422b427b4c56f0a1e16ca7a8c59f1ea13d9e2ce864c9ecb11a425d45199ba6146422346d58bba1b522efc50d0d9d13ce22d85db0bbe13cc2414a7185ca29c27b1c04314ed3d167a28a029ec306ec0fb4f31805202fc0a080a902523cc402641c1844a08840e084469ebf118c27e4d7b884a35ea7aec2bf18a13d6e5a386109b0302a407d80291b013d6605983009eaf0da42234f5581c22d727a9c3b107c535c605481971ae201327a8c4290c993d3e17381349d07107c7414f4d88460f427a5c1c51bb513ce27981c50426094a7a4c2970a593d1e14b85269e8b1abc6ca8cc09aa7354c2424f438b8e013256ac33b15a93d0658082289e7f12e460e4eff80f63bfa278c50509e113ce28284f29ddf10ac77747c9883e1f226f6c4f91bd92d362828b4c805f028c0174aa9884a2aa2700c5651c0116f602385bc974b0d54016804c94df15845d242958ac629ba147c295051e027279ec27715ed3cee0c9842108a53ce602f806507153cde030806508253cd628f852a9e6711941998cc29e6334b42e24f178ada3c5a797c46703ae125a796cdad1e5a12ea6f5cdeb04513cb628b851f0451316e0bf8cfa988331045ec81ff18b53b3e12c825b052208a22a6c4370a9937667678dd89e57146c74285289e530ccc1de83de9e4f0cf473f4f258a2e13f272dc3a11cb53c8e19e838c9e43107c4c34f1f995614aa53bc06514ed3c7617888769e37107c22a4f19885e2d62061c42f01863c461bf83889e0f09cc11248f18b5e23c40b14e9988961042603c09b180d3a16139827709f939ae2318e190a2e2b7c27e4e2384e608821e2c463092e0f146fcc0431985348e2698b8a9833025c6914c07811e0a72541c2971bf11ac600f86b094ef0c64012421b83fe086a0afc29704b5030e061815f085e0b9c2b485af0a9e0bfe24282cb8702000a0afc0c305ce15a4165815f0b5e085408b836c8597030c217803b05ce15a42d782cb00f6076a165c2e71cd60336011801f0b3e33ec04c8d3a81870bfc0668e230596030c2ac8e86859710b42b48a770909030e03d803b05fe03340ed801f03622bc4061842d02a2054c67d83df07c206142a58c190235030e2b480cd05fe00ec0ed8e2308ce330c01d81db15e210b401182cb03622a0c216813f08863a1407687a502c2043c60385b101853a162168e9895e310b41dd8e848597148c16585af1ba62bc2711c2ff085a033473f815d07be0ef41a54c1998320b8a6dec1570b5d33d62b28dbc85a30b4460cc11105b10bfe17f80cd1cfe2a9460c4c81886e25c260cc429070918ee09781610302035a17fc2ff183201ec0668071085e0e14575809b1c450bfe03d80cd0ad2118c2428cc3184610bc03883770076167402f81db150613f428d85230b5e02740aa815d0c7606c41fa8f0705fd308e2318a1d093606cc3004c1980f603346404bfd86f20e12280ccb30a550bfe5fe8c19179a319c6288c2305fe1402066c07b019a134c70c803d03b601c467a80231e03026c1a34d6f8a963aa24d0c585059a156a163cf0112d90336066822b058e14b44d0861298f710dc4c84c5f80520132163c0cd04560b1c05b829d0662317a616cf1910252f0e5e18bb5185a309a63bc1cb050608e262fc09b06911a666598a1c819b01ec34c80b7053a09dc0668524917f31ec63c40cd80f600f434c80b707020a7413a800304e619ac13b809b012e0cc419e842f0ad212f424684930b5e05540ae80b5070210bc2258411007a0c8402f8f11004a070c15382e3019a22fc45c843518ed1a66163852c8c03126c28d8220878b118c24d8a7b092d0b1e1c082c6859b0a9c62f42cb800616ba163c52900f635bc34c8493091a15a45158331007a10bc09f82c701360e9c00185af02aa057405a84111e36007c1fa83c51e3a07e40dd82b7059a0b2c6018bfd05fe2f3461180bd0c013c761fa81c3054e0b8c0904f1b807a017c0128f1187ea048478182e2858f00f4217805f0a4209f400185af02ba02d41fa811d02420b8c163813d1e07040408e40cd819a3c0c44d4d6f8d3201ec6b782249a43157c6904699943a146434c4bc39e222f0a62fc2a90049030e62f8c53180a030c60d4f1985e2208260ec27d03e9301e60e8c6118ae030c6034f178aea268a64cc56d19313bf62188efc9e2b04cc2094f13934a) (ReplayFast.packedGroup 6 0x4fc0a38a79010b0104079403d8066093458c83810066093458c803d005e15ac58d8085009a00a453c807b01e502161c8863880670a4414b822b064200b40198085049a2c741aa804d0b8e19540678f6f1635033e126804d0b86001458e802f0ad6113c5918a4500f203cc6a68a7904322b22042c3211f2900ce0168ae515f21f041aa8a4b010a00ca063c5690b560a64459837300be2cca042cf430ba500be2b48d85010a033c08b8b21005e033c0428113018e02b40548af8818f0a5c2b380cf05c60adc04281170192031c0178adb04522aec3118f7a819f021406380c915a615a46c28b17005e007c14880ce81f305cc2588d3701f210cc09440cf956214f42a282d303e62cdc0ff81a901f9021601785691b0a033c53c80290109033e017802b010b033c2a2854301fe035c14b8567005e05fc08d82e3056e05a410580bb0ad60d941fa8351010a01345848ab6810b0a4400f80cf0a8a150c07f80d70a7a0a5c2b3802f02fe046c17182d903ea061c2d585a90c760d4426d8a0d0109033e105802f0ad2361400f85670ad60a441cb8101021e044406781f315e605845698b17150a2cdc0a081ff0ec21d6c3a9875d0ece1d541d8857f083e385c23b8474872f15a46c2802f0416006c4598365071e0e5c58e8a79005217bc2b38d5a872f00bc105801b11660d942b3856b072e0fd4017802b071e17be1a8863900990e5e017820b003622cc1b28021002a2adc2f785c3072e0e941b18524872f01142b485670ad60d145bd8b0d1726148c2738b97073a0e8c2598b81171e2cf40bd826f072d17be01785690ace3dec53f835117762cf42f6c4b309cd0d9605680a915f204645b6420b805e15a46c280bb052e2c84015820b056e040455d817901ee12c42e48229009a02b45c64229805e008400a85690ad60d441a28b7d06aa2e32105c5671ab908061d2834e814f27a42668850805f28b400a80210ad215ac1008345005e0d94518402f845200bc14b82990ca6040450482b70176006c29283a7146a0e4c0bd80f70bde17441d680a7140228c403d81151d31080601782970ca6040450482b70ad2361450980bb0036007c148822b144e00dc1058a390a4a11f41d38a3502f603dc2f38d630b7200cc5008245143606ac0ea82011e7e285a105c6530202007c29e85450416136c0fa82d88417194c2b4856709ce040429e854504150b5608c8a30845300bc14b8653020215a429e85450ace0d4411484e7041728c425982d4805f0a5c329810114120adc2b48d85142602ec2b38a0f005e0d4411484e70a4605b407b849d147617b468b84b3142e09bc0d481ec805f082c01746538ace0b8c511420b9462045c511402f941e02c42b48d8514260a64148820b1da6148c51d8395005e194c1d6402f94762814010801b0a8215142a1822b1abe358c0178a01048a13f450d826b0356085c2768a29073e32d404e840901fe035a105ca0f089e28d2042c5691b0a02140158c68810b02b42b48d850ad615741158a91009a170c2e285cd0c2e358c2dc85d11df22e9c57f8b23005e0834533824516aa06ac1d681d5010a0e441058ca3042d3be61c983ac952329d42278a909da7006c2a28543196206240c380d69d3315142a181a5030205fc06b4c69805229e25ddce9918d208a41a885a90b5614945168b7b1f1e309412c8bbb07113a661148b9298d308a46348357172531a61148a2c9877159c1718b76967f008c00c8b3e9773358c307422984520d4c1aa8a3884530d441148bb9184b00f476942298a4a0d442d485690b5615ac1488bb917660e2412c84f906320d1400b8228977713e42a0853d062e3b4c65980171e592ee65bf8359144d2ece2d485690ad6010c1c4831906892ec62c088358a2e3d9239ec73d187631540ff8bd08e7b1cf4103820117691cf6613820d177906e66c381b91e49083e77c8c688417107c210875a81a7034c09a42059772082c10782051772082c1078bb28e730bc448d472590061fbc41a420b9772082c1068201177508161028bb08dd30ed41f146e785be0b3a1ffc6e707fe1ce437484d10e491c0e2c48c2501851ba61ff84c70e72131461286e88e03018c28285090e063c94380473987fe1ce426686e68e4b1c946f2873c8c5703843154e3588560cf479c4c2580ca017c19b83868e8b0254048806500c23a6238ac2690b790ffe3a283ff0b0638d21ffc715097a336c1ff420f840e083c1068c249f6f0284596471f99e238aa38ac71f05e21c527dac06500c6126a7d9c3d7068938d625e8e348557008c01082aa9f6310ac19e8d529dab141476a4faf8842107c3d44fad80420f045efc6ab17be10327d5c4210f6d2b662658ad89f531684615c4cd18553e9e20c84210f591eee21087ba9f4b0cbc1bc838a9f47018c032866a9b7f0d0c6df4fa188ce075c5154f9f854a036c15844ab962212ac27e42ad855a183a7c7c35706b23e3c5bd4f9d993a121a7cdc377088d3e6607087549f2f1a0c683cd070a6e121a7cac5a907192d7e05680ab16bd2b9e57384ba835f06a40d782ae962b15cc58a8e2a8ca3010c32883449f27121c7c8c537055d16ce71885b29a3334642404f8f80863b4a7c6c45916753cf60568ba48d0b14143424ed38ad215ac3144ce5813232c2624c57d1da518ae211862a986315ac1748ce4955b1aac556840c9857))) (q (q (ReplayFast.packedGroup 6 0x111619b849883d307a41a34409803e008c50a834487bb108c6da43ad871a109c57583868123138438b4089811202440d2439785ca3e2a1b2c1e906950d6e0118221044e09ec6ba422d839e08b415a434f88e207ea184c5f509050b56487880b10de363448842878a3619f2133c33f1acd097e28b8e2e845b2d8c243422984aa096c2d68ded0711088e032839f15dd085e14b8304841b0cd47c0420b86760f742aa8a48836f06dc75042079bca030a0fdc37d093507ce03e808d1992088a0f5c41f1d7d05f61c9817d051506ee666829c83570b9c184419781621a4a07bc0f71a3a3dd20bfc1bb03e905662318484819f0c5c0674151872a09c46ac414781563dd20a2c4b303e904a612f822d0511049e02d82691ab10436222836e81fb0e9429240fb881232fa067c3611aed031e4b380bf85e2248a052c96905e22492041cf1d1111014e054819680a310bc1c2402f805e014450782d5005e288a028c02f052e014415b865280a300bc11580831412014c50286a501f628042f38245049a357c50d80511425014e14b802f0106194c029853d0a8a045c169408380a600bc01e4053805e28c2028c1ab0c3d012e1d28f3f0972008c1a7403d8222288a01cc26f03f500ce05e85bc805f020c14b856700960b8c15b8033005600bc0888117007229d454f8179017a03dc25885c9007a2eec581820d00a100f6041804b0ace0a5c017811100722a7c08b8a75017a05e402982e3056e148c57c8365160e0e54052403980a6016c025802f022200f4019802b008a02a401c816f04d202fc2918ab715860e546ac85c7009a2e941a88c25156502fe02980a9006606ac1158bbb1ef6170c30b861e807302a401980530356012c0178117007a08ac0b6803904d202fc5dd8f7b0b86185c0a240bf80b601142918a8b15320e545288d591abe171c10b8ba509da2a1c1c08a88807302a401985450a7a0a5c2b3804b05c600bc08882d9056e00ac2b4803901f5014e2a2853d052e159c02582e3005e044416c811701060adc01e8245006600ac2b48aab15022bb407d80a9007312c42e4804d06a217b45dd402f807a09145a9803d0ace0a5c02580830066091417180c7017e00cc0d5803d0ace0a5c0258083023a15ac017803902a60b8c15b822b1576014c56d40bf856e04241648a75150202fc53e40c781060a5c2b3804b05c60adc01e82450066036408e82c915fa2d4c5a080bf8152099c34e40a580b61c52029c05309fd020e025811902262a3c0258567052e043408c82e3056e00f4122803304562d4c55d81ab017a05e407b80538bce357c30f404b8ad600bc01e804b00a60914019822b169606ac5428083027e054456980bf0c3e0294093408380960a6414b808303020692041c56b005e00f40258053048a2d2c0198299052e047c0d5805b008a08ac5b68365034a05a40c18b73072609a430e405382b200e2025caf3015200cc01e8245169606ac022804b041a2ddc2918b6d16f20e5402985c31ef62e941a88c2516cd014e135805b0456185c145821702d205c427680c716e60e7c5b4404b95e602a4019803d048a2d2c0d5802b0456012c2e285cd0b7217440ea805316ce0e045b48b6d07220eb41a88c2480a711f45bb852316da2de41aa8620807b00cc0158297007a014c056804d0b8634f40418a5d0ace0b8c06782b7147e299408c8111149603ec52140cf822e2992041c053015a00f40a34053819e00f601985690ace08ac1a88bbb0a46139c24e803d14c22e5c02984b31679014e0ff81eb1772182a01ec5670ad20d445dd84e70a4600cc14b822b015a00f402985670ad2139c53f84b30ace2cdc5a082e3022e044408c82b714fa2a9c3528ae880a708ac156403d893a29b42598a5303fe29fc30481ea806700f4041805301fa02b401e80830ad22cbc0198291025205fc52f8ba50b9a17441d6838f07262bdc533417f810604a42b4856b008605fc31f852482ff00f40418569008607840d88a5301fa16a41c480ad165e00cc14c82910a460e845358287018e081c5218169093d04a607e822b015a2cb207ec12901f9051e1158b2c8253020c01e805281fb00f4067ca6104563eda041c03d0456293c0508b2d007a293c05080570b56096402285a90ad2159c14c822b06a22eec2738523163a2cac1ca84b307122c2c307839d04de173c1b98169051500f61268083007a0d441aa80ce807b01e4041803d049a0914587805b006601142d485690ad60a4407e8b270a4618fc5958385072a09ac1ce8aa102d21aca07ec083007a093402f8033005e12f407e852507260e9c5914039807203ca07ec56b00f60eb4079865514f2171c62f4083849a2c7201ec24d015a2c72019c291052e00cc05480a115ca1f045254033806600f41a88083049a033e6128b1881070d442d48f1080a70d442d48bb3071900f61488297045600f458e87c1165a298201ec033005e15ac115803d019e014c57a8a5f06b604fc0a38d7f150d014e2d4822b0712014c5968a4a80a715a402181e10362069c2b58241167e00bc11580531afe2cb452b8a53147e099c014804d0b86173430b85d1042e113c1d680fd09d2299c0418a47196a0fdc79840538ad215ac2d485ab045604fc0b1835b14a603f432a85c700a6081c31f8a6a81fb113c1d68a67071e061c06340cf8ad62b9458c8a4f06b6) (ReplayFast.packedGroup 6 0x3aa25d8c41f08421e221a1c5b9066e11945d8433386660d0a5dfc33d19852eee22b8de2977338942188d2c868711841a18b689767118c2dc4a0b938e141c452451f822e0d9a100ca0b079507be0f7820116a507c62c2851f03e212ea5d8c3871cb60eb25d3c07d1b663c7a100c5b908ca12f46f282010a492e961d68b979cc60e1a50ac499066228525c9c54b05b107be5c981ef1a012e4e0f78b53097a0d946614b81886e3cea459c8b308952df61ff84bd06db3ccc19e8ab31986119c51d41ef8b0a16245a98e7f067a0fd470c84bd08c20cc4754836d0ad2010c1ff81ef004a032c5be80c31e062e045c7c08f013206925c0cb531cfe0cc41a34b7d9cfe386402184610b0a12f41988ea903de3d240ed4b7b96e62a1a41dc9e50c22276a053c83b167a029a41dcb3d1075270e1738e729077213c26389e4814f162425f80a68f83066c18345a38f82168c3e089c3107507060e0844c969f2d3c4114aad877610945564b799d12202a5b9c08b1d99187e172861e96db15ac2cf83bb0ab52da62b583bf13412d9e23485171a152d8e1908cc096a733e42868b3d16a52d5628b852496a7262c266882687c310ac1de83bf14760cfc1f044138896061c2094b5183261e9a5a7c4cb10552d2e0178c18968f39544704b3f8ada106421a8cc695ef106457b40d78266035a59ec43719311f0e20f84210f852cee0d6897a926b167461841ad835a2c0449a8a030d6e17c43578975161a29bc445839712e62cce5348b2f831a29c257dc2e5149906b658081ad126924e62a88646835b0b9c216856b149a25d44bc845b0a0a15b40d64935960224d42b98975127229c457d493992de06346408e8289e714142794935960224e44998a03083e1abc537887b14e206342b689331d0610dc49a4b018e72257a350c37f0d41089e5808226965b158459d4b27853614a20d6c1ad11a92c6e1728646961f10842c642eb85d616ba4e1c4c713852c3621087a6961302346574b07838a1652582ce2b16ba071406c859495ff0c846fb89fe95f7246c4458d0911a916565608e3d19710aae2ca88e0838f0ba40e341e9855607a257cc55903d12bde219862095eb0b9c76e4627839e11641508e570c4d2bce23f84791b212bbe7c284e69483142428288a6907b10bc7b345a3899a12fc41e4411884a290209ac42706fa28642088ca9078604d20d6c1ad10450dde19785a281ef02ac07b429980f632e41488299085e2b040b2839b1e0a0ddc1ba8ecf003e316a576c1ef1de52ba61d884ec95a707147064ac9987e2f5c0ff8c58942f038472341fd83fa285a304c41f086a182252ac42514a929e61508a788b8317042118cc095873d7460149f58b0210524e4cd0b0aaa28624e2c209177d217e3068b04907f20fc42f89f5099e272242fc4c90986271241fc83f10ba130442f4ab7897a3d22559c33d08563552558ce3f056214e46ef420b87de082a1cdc0611b750e661ca839b07323222555cbc706892a9e02b805d17c12a7e058815095330efc1ef4a918b3e156c1e0c3c307820092547cd7f010a1212545cc9309f9035e1e180d69513018c6d0462580b21892540c459039e2a02323c56b0c8d249648b883086570cac49243098a120a0c0e68308950f0e246b6838493ef2d4445e850713ed2a161be86a09503130c2434631876a10cc3184231855208c253fc3ef041929f65a38d328d0b15843424a798ae634fa53ac55f1a5d08a6114852881e703cc47e84d1101d29b62b784c70b1520162658d49146d1d663e284c70eb1095622f8c4881e7131c402405f80be095200cc021003203ca535c56d1a7d299e460879101c2247232dc043092618fa050c0a10cb5299617888c094c310843da4a5f883e3eaa52ec82b0a0a20ba52bc8e10f66294e0708984949713ec2ad426984da09a46214a2582462892523c5050b19290e2b883b50866162c77283e2947f0ed421f83e29477039c0778024894b15d4252416b82d63cc251bc41f1ce128d62bb8e5c86f310947d240a386f23eb2029c16d00a501ae051806a940b1554502414d884605320a5c421029528b61018afa86cb15041b24a298b3a380a511c4d91761286e2158eec941f028470f414f852e053a503c0271f05265621289948bff015c2ff4185830a345229dc5630a751a262828688940b0f046b74a0181da352a4f4c5091b2524962138bfc82bf0b940af491388523c3a459c4271d8921461538e948f83132c7054715888e126c1d28d9e8d4f157c2b289128d4b00fc673469d82e61a9a1b2c5490aae153c1b2469381e203a4235467d885a03b406183ef146d19ee200836900a1138e2718337198615246f7465589be336a329c29b09c214b231dc4d905c22eaa311c4371f0d18866d28d448c3f0a5c6b2815e8c3b10842cb461785ce3e2a307c1ef03850346068867b07b5182e650858a8c130ecc5a7840301b23b7a2fac4591891085e17282168bdf03847a645ed98c22fcc1178c6a8bcf109c1bc83310715129622f850f0949173e23180c30b730cdc52445a388560f622ccc0411f65146e210877089db158c50344b1839e120e2b285990b46176c2fb8482893f14240e8868319e2120e7c8848288fb107c70b41898312112a23acccf035511c60f1849a83e70eec1be8aad07bd06ce23181fb02b201a40d9803b049207ca13ec4af04f9)) (q (ReplayFast.packedGroup 6 0x15cc2c586af1b2a2c540e28534841700d447082a10e3e15cc05386c90b1634fc3578cf104161e1c07089dc8f0f1f9c2b980a70b161abc678878711c1082e2b980a711c20a8469f80d914fe1edc47082a10ae6029c2c586ad0c660b0c3578cf10bf208ac2c48b3b133a187410547b7814e15cc2c586af19e21f9c3c3c61d0ec91b2647089bb0ae6029c2c586af19e2187441b45358d921f621e7c535079d1c7e01a8573014e1c7c2c586af0d7233c42fd8b0511c11b261d886c919811e167d8833d1f421d1e0ec8a988e3f00d44da80350ae6029c2c5807b0e3e26c41d889e28e3f03b414c8ad311c11b264ff832108ae121235ec58b0d5e1a54341861b88b639dc6668d1e8c0b141c5c344f188be143c624426b8d9613c435e826b0c350d0e27085b919f2119c6a183428a3f1624204c4090185111620f886a881316e467c84671b7234740ed41499e7628940a4403585e200d21f0c41f11ad0ede2108768857b0edc694429588421e1a105c6c7052906be1908a5481b738d47d083e1178100d61058409014e111428f8a5f0ae6162c35686650d6a17743578d95006a23a447386c9198100d623985730b161ab433286b50bba1abc678855f16ba38ac2da81c5006a141c70c82bd1eaa036c4d48747135e117c0d78c98857b1ee43db82bd0f7d147e22280a70ae6162c35a85dd0a060cf473f88ef1a1e200a281c0a703ab15cc2c58d090d5d06be25383b703ce140c0d7860503a9111605385730b161abc22289ad11ca23b456c88e6888b029c2b984450f0a23b42108a46888b029c2158aff12cd082e2048573014e157c5dd84e10416162c3578a5f088a071438f88e911ce3484475420b89c20fbc19d820b0a3e31fa5ddc4090ae6029c0de858b0d5e26b43c288ed198e239a4d6ca5f135a157c70941bd87de06f24d6c9ad1c661ef2475cd95076233045dd8d728d930c8415e8e7f11dd102620488eb0b12030a204c8eb014e15cc3648caf081237cc2838888995f33e40e28e0d11cd23ae05385730d92162c35788eb195d337603d8ca2995f029c2b9858b0d5e33c465789ad11da10247158e67038a0a62657c5730b161abc34a8cf10a0a33742048ce691d7365406c8d2711ce184447446c98d92029c2b9858b0d5e19bc076833d1f623a1c52a81c5075e383447588e9086619ea364c0a701da031c21685730a0a2bfc73b86c9064210646574d218542234a68ac82f1d42225a4eec9dd109218760e78e2a85df1b346cc855f0c3a2e1c1778d1510ce1d5268ecdf30185345e22d8db7199a2d3268ac45b0a0a073c6db4d0f88be079c2534d0999e238ac41f8b5c99f3138422240e981e203a44fc4a77948a29dc782486788422e1a3f7c7ef0e4a07344334b49814e157c1d485b505de2d2477a861c99cf26b444d8e2d11cd33762828cdc99cb231c4a28ef510f90af61d8857305793376773845b1cee33360e2832108b9331e2828b24857b117c69084a7057a2e4230ec61d0f0132d62838e50995f2954475451188be1444251483f838a03647d8429985d20a622d1c5a3107d28fe2bb8a3e83e700740f94aed88da2bb2051c427014531860478c6097fb11945fe4aa780b22a9a50dc3bd143519ee20c867a9947107c6fd49e3883e278a650c0451a71102620f858c81f3030407c41f3802e10220cbc42703e505c60b881969933159472b4c61812a339227acef510ed11760e384f51dfd0c8e191845d09012bfe36686af19e21a0c22d8aff16992e9e660888e96c736545b14b7d8a962be25a9c0c70a12020a5a7c41f12892d26210876a92b7107c20c897e927b036452a419d928a2334710879c83170674538412f897e029207fc12f01fe062a3b1ce2b1245029e3b180a7097a3d240f780a5098e30b2079c445066e16e42968db308ca0eb2037c43500dd029e5a980a701e612f422288f79b723b1c2dc4883910620ac25f882c91071334263899a8f873dcc77740a78ec603cc25e852d1b1214941d0850d0f86029a41cc03b174d1f0e22283371b660e1a3b1c0f31bca2d4a3acc5691999068e045808f034611d2262c41f08421e5a1d4c3a91106141444343a98a0e14244ad42ef88421e720deceef037a32fa100c93d0a0e21ea079c0f316fa0ea2079c4c501e608041774615884603845a440f381e613162c480c3075308042d140f3840203cc1008839040207bc26884c5103a15cc66e86af19e23d543b142ef81e620e43e18e210eb10a5664a86b70be215cc0c9842105da0bbc30a845507560ea46874201897a2d3c6a78b4f1c32071410081ef18c2280c26886af19e223da100c295169e38640e28e7f0642162406181ef193213443e1856d14060804357853919e20abc47282f1118932660f7841f0ada280c10086af0a7233c41578c8990060bc43ff4c69925a1e5c5c0894098c3201c706881698bf3834434429598be2adc14a896e91ef24cc71588f4852b2d3c70c8e7f18be07141908589018607bc3e182951c1a3d1447b4c5f98be13444124c5f956e317a14ac295124d317e26881ef169e16240618e7f064238640e28c6118bd0a5643b850714ce0a52630ce0d1001317e40f87eb0eaa141c211829501c21ffa62dccf11d412d3e0f781ad09a22d3a601c115022e0c1a24cc33d09312ff61988cc297c301cc1c44167807600fc0b3419f833e059a5e3c461062e) (ReplayFast.packedGroup 6 0x29e458a82a10586037c0e484771ae6259468683b914d22cfc17c871d0021052e53288d281a704e42d88f3a8177098c2c4803508e6109c1be8f850ada162c35786830bf213341dd8335032e265474f8bdf035a0c842188123030e02ec2c3844b01a60e3c22b83890902121c03385a10b82074c0e4856d0b161ab433286af0bf2340c05286bd027209c473c814b198a33b41d5871d0e3605bc15e45c191a6052c09c44cd84c6162401a8cc9064217021dbc86b1dae21ba131c3b7097a3d241db80a7099611cc13181ad097f097c3e14263876e098c1db80a7097a0df4213852d05362a1a131c0a7099a12f42398b550fee098c25f48e9884e0df465d85430a8210343558d0b030e2f8414344f38ac216d21dbc6cd076e23a417284f30d6926be17284f3852e13ca1dbc3b711c21b343578cf1124e187441748e9876e23a436686af0ac226bc44b85051ca126be36686af0ac2142472848e9876e1b34357868308e61da468f88e11dea1df2459c079067201a23a0cd0d11d21d023dbc4210f6d0cd61be83bb066a265474f8187116524be20c84210eed1ede20c879a876f0edc17287b70b3a191c36686af19e224bc4d7861d104a3d543ab49af852e1b343568c9711d626a24d6c6ad192e23aa4d4c9431c661e6a497c2e50f6e0a5c36686ad192e23ac46d47b79976150c2a0893c876f1b34357856108e624bc2da87b7076e35e23dbc6cd0d5e1a0c3c58bb1077624f43db8196925f142449788771c722c52497c509125e218a4a0c3bb127b342c50c850d1e1124be71c8b1510c914c628685308e3f0da43a0401180222a7a23fc0e1056a11fc6d1467d901221b46c6890a8beb038453a4531898617d2236c46d0a6111be2b5871e877b11bc33e4377877a0dda496c5611a31067e75c819e8c4f159431348ef8542204a279c6cf0a1a13ca475ce311a191e1e3c3858c897f12fc4078a7310391fde3fb84bf0ff106ae0d081aa91d314347ab40e98aaa03a46a840d3877610940698b6c81e310b400a80f11e1521ee21689c28c1f032c5474531854e183a112c585044a089c04d8af8855b03842988da70b15060661b8bcd0412319a069c0d3081d028615680a0823f048408f8181020921e63b8887b1eaa21a241bcdc70185200e1d8875c8ffb3a1430947e796222f0a3ecc41f0fe1182e2b8860a89af2a94659844c88bf135c22f47d1839a0d22208c0d904e71044139426384c6107421188428f7f12f434680a68f7315dc2ba89e48f6f115c4fe435b83c60d6c01247638ec63ed23c9c5710ade27923c3c52f06911d8e2aa8f368e8f107c4b046998ac23e322e0c1390d321af42e082c68c8b2a9432284468e3f10ac526470595c61492300caa50382008c30046f78b3e3382364c46f06b70d6c33e460188de180235ecd2b12c50bbe17789d9083a1f4234cc96105e224721a4c5611c1d07061a48cb3154a026c0e046018c02111a0bdc17b183519f61bd849a881f3af420745bd8b4a34ec1c645958a0e16321accaa50d310d5e010834486a70d641ab835306aa2f621abcbd506ae323229ac37f1f0914461bf8ae3143913d63fe8b3d0fe513167928f5f09cd117e1bf84ad143910e627e844d00ca078a1accc8719060d645e9441b88362f145db8203185d106e62389c518510f4e02083448753090475b434389aa2eaa177c42308361f8a139cfb11c6a0cf42158f29071a00ec54c8fa100fa023c5758cca84c71d7c20d875a8403028c16641c7959a11ac4d041af9972071c1398f40829316847128e6f06d23bf206ec1330049036e2b8858c806b036c01a892681b7036c01a80dd0292067620f891c8293029c01a833d0292039c0e2842108321e043cd80ef927a376a073ce351f6228ac07380ef13f1052619e80ed14aa106449040dd81ba036c01a80a70d9a1abc6cc8b490832052420f8ce4829303b4491868309ea2d340d788ca81bb036c01a80a70b420bbc0a480dd0d9a1ae42fd86af19e21684076856d0b2a1af40e287631199052636686af0d2a1a0c2d084c51a2e2d3a06ec6cd0d5e1a5434185a11262108422d8db7169a33343c940db81b6052401a80a7170e0374283803510ed037636686b90bf61adc2f886ad0cca1abc6ca819d0a3e080438288c711921e0455c81931e76037478d8301072610e413180b30b7a2e42100c51f0402250471987988403147c36686b70be231a45338a20833b230c496892f1c660ec466e87928293036c01a80a70abe1b3435786b919e216d42fd8505075224c4466819d128a33746f0853901b22c1c15740db814e00d436686b70be21ab433286b50bba1abc6788535170e141c19e842b0b12036c431887f10f21bdc33e8e7f1bee15c41a1876b110a36c410081931f3e3cec22f85111cb2099422a843907ce0eac2de40db814e00d436686b70be21abc2fc8e35067a10ac7d080db0d921c7c1e980d901ce03bc0a489f911923d2c51543d38e8e354a0a4c5711c6a10ac06c80e701de0f4c4fc8a2b038a38243c0819302922bdc465471f806a2462364c33d148914d601a80a7170e14141d48931129a1b3435b85f10a6a2e043ce453580f603b41748d6b031a28f2105c77d01c222ba01ac035041623842b980a70b161abc6788d148a073a843b2420b8ae600d405388e1054234fc105850314a600d438f88e10416140c3e7841f014e))))) (q (q (q (ReplayFast.packedGroup 6 0x63477540f3831a133201dc4e1066e03cc01d8b968d43020c063469387ee110a19ac33510e908d661e8c6b046a2fca2abc5571efd059e0b381da8aaf155c48b8e9110e9155e42e8917117915461b6893289ab118426a85811d523c04682447f9b2a33c4592846d884611fa235c1ef1de90d062c2846117fa353c66183411d523db455543bf8ac2159447d432f89e223820ecc1d903ae0092195cadf0a4d03c6078872511da072c44f42ab9156398448040d78d5601d603a81730b0a035a112cd79055505ce009803481af01d42b581730b3e0eec30b8b4513f600d406b832b1341035e0b98b4500ea185c01a83bb13f6155c235869301ad05ce24e82250aaa115c0b986931ace0c841978299038a3e74366432f80ea0cbc2848c9a865f38745a684871d4623820b9c42d1e722d8419082e90e0205cc596432b865e3a1a112c22506560efc001432b885a2a4c11289fb08e601d4041832b0ad6156c4d0829f0552286c53b80d90d9a1abc3418cf1056223845a38d1f170e106411943bf8b4e3a1c1c08a0104290cae2b58851197e000a112c07508e6020c65f8eef1d1a10b454983bf0aa215ac782822503ba11b20b9c1731dea30ac36f40758106145c03a84db0d4101d67c2837b08d2145c6858fb50b3a0cac57682e900ea2da2355c1ef010519ee5e48bcf07fa2eba323c9ef12ae079c42b463f814e2e1a292ccb30a49018e0eb842b00c628ec3c2463386fe34041c241e983d20d1a304c5651a8d178e35786ad0cde325c3a04357802a0d5a290c4f90a4117061a68ae31d25161e19d80e9198514ee797802503b2285228ec5551b7e0efa279c59f084e380a266ca6919be34ca23bc43708ed0f1635889f880fb0df41e2403b80fa005401d8a14863b19cc7b9834b063a1032028cf731a020142265c50f0a0e3b2a24fc42706fa2f7a240c5851cfe134c70c8bc700863db223bc5771cde1b547294475864219ea225c4631a15111e1b28d01198511161ce8714877b10bc47843b786620d04166438f876a19b21c5c2870a490d6e1908068868b03844254335916203843bf432b8b0a3c942778834816714240594307948a3c1419083691bb10b5620c8cd885870ba47a842bd839e3842131c6c31c2908ee20f8824843b107c11d81cd043908ee3ec81cf088908ce5bc8e89039a21ba10ec1d1100d01de19c807700d1086e17387c084270c940d141c18a1207020e1c3b116b507060e88348835b0ec42bd853a834715d4311419b876210dc6764101884a04020bdca191a1607ec74f8b73030e2a22080c3bb081d035e08080d682e71064387412b828208ca059c1d10ac202ca091c41f025503c623987ee80eb01d407840ff850e1b3a031c42b077a0cbc1bd82490715017e031805e8107004c0418011006a167423980ff00f60ba465c81731ac903fe0178cac810703fc041410985e22072041c109002600d404186c906fa3e140e0410980223ac409180130d9a1abc01a84690a2e342c0844123802600d436686af0d06020c2398cc9064202945a98d1a8107004c2398b5301062e1c77a81228213004c2398b53021105ce21780771b8904f610e872e82630dfc028412f86f60092095c4191355048e20c88da821313cc73d8ef51db1004e00980ff814e132c23981ad04be220a059c59717520d22055ce0519f5004e009801105ce191c654800301da21ec1c08d6680cf019c0bd8bfe80cf05cc0bb8c0480a702cc0558bca802700440d08a710022014c653801280a70684008401380220b9c03380130132048c07f84730356014c0848523085e32fc00180510b5e18a41af8b9e82130044217810908e638bc0958da900462bac1a28384825704f425d41098a8e3752029c01105ce0c1c0b482fd027e0fdc65e8913026204246018adb15762bf4518812b0bc6014a009c01100ce048c239801305ce03fc654858908ea14742928e2f025e04f665f863f00a104be1ba8d570d562b141fa81530239048e0088067085e0b9c2c48473025e32f417380ff03ba0bf409f81ab1b0e048c0b489131806086a091c1dd002606ac23a8f071b0e048a097c56d0b161abc341819b025e04f2091cca9085e0dd4091840d09ce31820cdcd1f11c23bd444b412f839e04bc76c8b86827b19bc6ca801110521824412412399520dd43558cbd065604cc2a2813c81ff03ac77040678022329c7da81a300ce06ac14980ff04460e9c22340ff8022329c0338fb5034632a415e81871d3e110a033c011194e3ed40d181ab033600446538263035606e413f807700ce3ed40d1847303ba10bc1738a4d0a8a32a418382bd01fe0d6c0e18213143200442178d7d02461b343578d950cde127c44886091119048e36686af0d0628642398011085e1e94091823b04be0b54362867c847736543018473035a0edc284823a857b329c7da82871f3611d2131c011195228646538fb5034610bc1738a4d035606e4131819b83360a1c7cd8cce84c711cc0ee8011085e0b9c17e813f1ad63de40648cfb180605a410dcb2116822bf4518802b043507260118dd682733bd4446412f8a122192069c5090fa102ee17288e8802300442658473035a098c01a825f04c604bc008c2630176052c131856d0d9a1ab435b8c970be20044069891e80231b3435b85f10d5a18cc64b86af19e215b413185610f762e1c09c8f9f1232) (q (ReplayFast.packedGroup 6 0x4361958f5e821739ac69141038aea132a07cce6f0daa1292072c1931135038e7be87ff0fd6074440d40cf8b6230e2065c423055903262bb84370762158c70a8ae90a9a16dc765816f016217a41ca827100660f92062c1951eb23c6a060c3b30bc502f61dd8237128227ec0f140bb83ce0012057c25f0a6902362aa849107bd01de5fe84d480db134c7a4406b8aca06da033c3611a01018640481cd10d9013647782b08053023413b8ae6800b2ef4030835100362fec0148c4f015a01342e685d1000a038a030cc4f000a31340338c4b177a3cf42e185c50bfa01841b7843518a5019e18b83471d4e315c1d185b118a5018654e869306dd01062098442800b313c0028c2100c20014610801b17f60dfc224835118162ef4349816a804f13e406240058082312c6288065004e313c5de8045015a3cf42e1800500ce0e7418d806b013a088c1cd816918a6302c1c9862504e209a462b84f9025a0fdc575406b80ca3144627839d1ee60dfc1b1810f180201046258bbd1e7a171c04b8c4f177a02b4022802702f23cd40368373024e310a033c01b17f602f405d404180823142030c44f18a501061af837e80373144627801b06a204540858c21177a30041af83631896315479e85c30b9617f42df844f18a601846058041188a083c0574061874611240c3810d1899010679e85c50b76170c69e83ff005a05b402280b1166e2cd459c805901821a7427f857f008205c414583950722315c626831f06360aec030853f034e009401f8329184d018618983150c69010679e85c31a7a13fc016802705da09a47bb813f02862fa41228e9a8037314400d81151841006e5de801b1896313c03b8c4b189e3cf42e685d101520dfc071401b8082040c59b8b390c52006c0428d0108c2032c2c08e1a8037040c02083170c52018400e801b07fe32dc2698c5480c303940208317004a314408180410c5202ac09f806118163674085811518a6019c5de8c01184203e4035865b1a020fd42c08bc680d717242ea80a9008a10bc02c8027166e2ce461381f300d6051c0678be9188a315c1c081bb073209741874061820601043148061019227e4547842f02a63c42081cc5107de313c1eb8c4b00ee0f1c5de802d1e7a17142dd832706220dfc62640bb821e3002036c3950726315c1d38c52804f2dcc629802702ca3082013c0bb011e022c04686b301722fa46228027045608bc62181bf0441009e08185d30116023404786b317d22ef4013809f00d9040e045808d011e1acc5f48103177905962278c4e81772dcc05d40e39ede313205dcc4f011e022c0468b371672314c1c9844f1842314435980b9177a2fa462280bb06c60d345be84a8817702ec627809f0c72038a081c0bb0b8e283a071ca2d140d02ee628808f01761aa462540bb989e01de1aa8bbc80e32a5c54a85ae809301240b28176809306744ad807100923912038c07103de3c82038c0bb04563ebc03880c311ee33e2038c2251e4202ec77a83e080933ebc0248123047601c40f580e280e301247d78123082e1d1405d822b0d920df411b8f8509ce01dc6ab8471059a078c03884ef1a160a1c0bd8103172507ae05d8f210ada39b4112412389c2030a024c4bd09b2137c10d823b017605943a383e10246089422c8d8d00920c22001c165000500e614181cb0b421abc35c860319e200e411f416592b63ebc17380bb045605940f586f703ba086c16d8b16843702ec115821d083e0aaa0b2c16500263ebc4ad859f05ce3c6411241eb9f5e256c2cf84170eb106662cf8af482cb105c7d782e712b6167c3268f208247107c4c140e3883e261205dc165017607ac0918faf01c61c941468eda81773ebc05d812301c6105c3a282db05ce086c182828f06ea3c1205dc0e30246105c14081990e8a02ea140c1231f5e038c392816503d6004c76d419982ca048c0cc80131e4106660918faf01c61c940b28281169e029c0cc4225883e26020ccc16502463ebc07187250502068456080d914f2107c480412382ca3c840b280e303323ebc03d812305d2105c11281c5197200bc54d828d8b420a32112c5a11af23b643668c9d04490a3676c8c2b05a908962d0848b06b608920ccc41f03310a0620f89de8247048c790425987823c5401241239f5e105c0538259024601ec1be838884b307bc7d780ab01060bc45a7423782660f0c74f41999f5e02ac4c0417785e21d1a0b2c5671f5e105c0b28177151a167c4ad41779f5e1bdc73d41659f5e0ba4071c41f1119037620b85a117723da2024c68b0bee00e675582b5054a17ec324841f01c500c66f284808007107c473400180022ff42cf859d1cca000a000c5a501ba00042498e068003167406e8dad0156167c2a7822b090a0cc415c828d05f601241658281000600c46f6800106d608dc0bb803881bb153c2d380dd05fe096206ec5a5092635a41c240ab8ad20ba403d80ab195a0ef404c85bc81573bec03d842f05d206646dc8b95152603740b2829903ae02ac1d08e29081103765228331085e2a4c07287a50a7502ae05585e701b91c9639287a589be1022397c07b02bd1c9639282970e5d1c9677d8deb04f63d1a38dc2e914991c5615783691d151c3e1dd849e8e03158c55846df89c23d222c3c0c309c2161a361c297035517ae172846e879f17941e744cd886610642db8ad10bd6) (ReplayFast.packedGroup 6 0x196032812e819f116426180d2816b02d4330401785c2005a05ac3a30cea137430c40b383963e2204bc42b12720f6a043c57b0afe2072042c325046d01be680835280c335dc367401b859602ea00bc01b0b3601bc26f8017121211644048ce91192079c25e84150a9227d410b81dd10da018433e81a70d0223842eb8c490a1a13f46498c28802f166c27284df00de005c4fa8085101a07cc10b87530fd21084284817115d2201a042c59b09ca137c037801b097a10542a4854b13ea33a40f98437042e021404b8459010e079c43187811efa14242108348812f23340f380878ce63162042c2cb0b5a12f40f2827d192607dc0fc84fd003e025c4708f4f01f2103c75d406f8b36137c00d84bd00de02cc04382170109021e043884e8167166c26f806f082a152c2a48217010a213c21b817b1d8502162cd84df03ba006c67480850302038a042c59b09be1394037801b13ea33a40c08107129901be20a854b00de02142cd84df09ca006c00b84bd0a9227d467480b5042e077406780b3039e066c43f8107886e19cc61f40cf819e159415084bd0166209c22c82170c6205ec3fa40b5816a10542cd80170036152c0378085097a02cc10b87f308ee1fea067c4bd042e02cc3f540b599d227d420a859b097a005c00d84e50a9601bc04280b50a8e073c0cd80b31c22253c10988871636252205ac823057a02cc10b88a6810f11dc42d406f93ea166c2728d008037166c26f84150a96006c0428087002e27d42cd8ce900de08ac0ee84bd0a92152c05989e512b2216421b81cb00d630e4283844302f627ca042c41707b20122037c9f500de085c3fc406f93ea33a40378217110901be0438085039e005c68986d11bea18bc2f280b50c22006c4fa8a35042e0774456806f019d02d64fa898c810b021c00d801713ea279421b8c7d08862aa46e1883a80df2aa4221401b810e166c4fa801b09be077403788bb0ff2073c61b406f8b36137c1908087002e12f44fa8ce900de021c00d859b09be07740e58c3680df207442c82a103a209e200dc2e5082a151c4fa8ce90ace0b2c05a8235023e380c2798cad020e110c03780851b0a006c561881c823f08d405a859b09ca33a41ab811e846b137c2cd40b5882a151c58d401b803630e40ff8bce810f27d446f4017802e27d40438235120602d42cd84bd09ca137c40788fd122a0c940f9878f0846330432f85db175a085c4394235810e07cc00b89f50243260c07087b0816b005c06c89f5016a0aec4e740b593ea005c48580e103e61f5a043c41501b20ae200bc41501b2152c32b82ad024233a42cd89f5010e04fc00b800503ce209200bc27d1926360c0fb8d870596005c00f830b05ca02d421c8a570a1e08d444640878242105406c854b13ea166c67481f305aa09f464981f71b0e0b2c00b801f0616021c17280b508720f6c3b987cf0a1e17b216ac1f302420ab420a80d90a9600140f386570eb50b2e6c38304830327d467481e7000a360c6c3818082430f1c15684150b3612f42a4854b13ea33a40248121059620240f384e509be25c4484832505aa03e447082ed04fa2a2a176cc5902f6110a16ac90908623aec34c850514322382165c0e102420ab42cd82cb03e6137c3ea42cb93ea33a40cd81f30eb9066e0f381cf000a360c61b412181b20f1c02484370336183433c8453031a0482156c0d9082a152c32b82ac8577105415cc54b0cad0ab620a854719d22bd453342ab919a03843ce428f89ce145c262428d84e603640ca82b4851734c45e540e581ca1dca143cbc30b260812140c8e1014e347a13bcbfd0391070622c81c084d31604778412b8256298a12ecda301b20a640e28f92847f07bc2c5423b88b218740e784c316c908de070822d839e0ad411683cf0c5d08be282863e844b0df40208a1884471a0c0e78d06843b15c42c586b70be228f4752843702de14542898ee908a100762318bbe8007160c6758003009238dc1f988231056209419281a31059000e00184e3155e01da001c4df1c8a0fc426f8003009228446ca801d19820c84661854908ca37bc292401d902e0bc4419400389c60bf426f84370aee007417083f10882000c40385491bc63e1a00ec5650aee10dc32a807709be0b841f884411e9201242a585491422330c24b814319e23654337832114f6076c3588cc1003a049c3f884cb109211c40bd83691922210a10dca7d16b906960c181a4841f374441b41799c6a05e20b3ce3506d9045609d85a70b4a03340b3863d022a07820f9c2e7165107ae282861a83c738cc4b7412392ea078c25e84df024624fc3ca86cd1c661abc356893319e219bc64b80e7038a123c24982af056a03bc29c80d9126e1d0413941e392ea078c0f580770e0907ae4958815127e030c171856d006a1e5438b85351276360c26380051b62080c5e841e38e32078c49f80c30f2a38cc2a841e385c23ad42208971126601242a48a1116c6330a0dfc21703b906ee14b87e7029d04360868716837301242cb407789b201dc70c41b78ace32b20d3c4c31b1a2ad42784197824618dc061415387762954034819702a63a7a0cec1ef0d9906560e280e682f310ac3c2417789b2145c51181b90a4d05c61bb834a82d7299c15a416981c21c020b2c7290db9050e6fc8496825b141c31f4127928e211c4818ea111590456125800116b1))) (q (q (ReplayFast.packedGroup 6 0xabc15a8539053e059454887c909a639fc1fa84430642323c1e58ddc827737942408089033a1abc67884611456071471a85690b0a075c28e813b0b4a3ab42ad413b88c228ac0eb8199038a02240ce86af19e207bc28e81430276134c73f8f3317420f5c11881d883331624103414388c215a42c283330ab6156414f81df07bd022679384d3011237942c483f503de0b6c63f40898b1237941fa81ef09a631fc6f2858907ea01242308585033a1adc2f881ef092e050c1a08277174202ac0eb8ea902ea0b24162811d1596063404483c11d76114a0c7c19d14b61aba09cc13913010626445818f031222620c7c32508e607747c482df1c6e39140338c3283130c941e380491e8a223a0c2c185111504e609c88d6830b25ec4ba846b11a9060e418882b01b61fb20bac5690c1d001e00381748303001c10e4033800e00ca064c007019105f6003864282f3001c0be4157800e32820a8c00702a1055600385e082a7001c550414d800e0c3a0a4c00714a105160708a7d056504fe5568a54826b0fc400b412f8a12120a06ac8a90eee0384535408b8fc238cc4eb40818b161abc678805d00ff104415a405d8f5a01744bf4077908638cc3af405d81c2376a02dc4f9070d01661a2881080af3d6c15a405597be155424d403b89862af2013c43b0a26340a004c421031e10f42294007800e009c357819d00761b8c17880088077001c01386af14da1cec01d825f0115009e38380270c0600ec02b805b00aa1be44f4873708c603545154055804e00ec02c81c500aa1cdc19e815880ab009c02a8059800e0f1c3378cf10d0600ec02c805d056a0abc71580d90a6e14e4299871300ee07bc39b8487193e0c842d08153080e1cc202ac1cf0dc9009e393805500fe00ec1be87071e0a009a02ac12f00aa1be40e286030012015c02d82390506035437040558df2180c004805700b601543858c770dd9015601d8463041e009c383403b8076001c053873f0d2e1b2a01dc73f000e029c34b800700120bf401a80810e7600ec2978537047e1abc67887371c32071415787068077020439d805d00b613dc2868737000e002417e80350b0a01542b484611c32134c73f81f1028612ec57683b7152200ec1d4852a8103017402d8dce8077001c053805d00b632fc0a28c6280131c7401d8081000e004c00486cd014e02bc39d84c70de500ee01d8009000e29b439d8e7f066e022a01dc03b000e016437886c50ddd022e003856d026900ee0048007033a00ec0048007011615b40048135800e162c53680a70a6a1cea045c007192a1b8a01dc59f0e3a001c02a8427007602040098736810300240ce80068077194c27085b90eb23d24231803a80131c7435780810012022c1cb812f8e6e180c02b805b0df227a42848d8f0479022e39b8727000e004c34a86cb0e7e07bc0458cbd0a86150449e80068117001c00980270db2108c53782db042e1bd2013c5f900b2015c01340098d5e1a54003807f0e6e1b2c39f8009002501fe337805900ba01fc39340098b3a2e64237800703de180c02b805b05ca1be44f4850900122e1a040c5690d5e19bc2fc805900ba015c383808b0e0e33c430185f9000e162402c805700b61be406a86e5039608f415a850701b21cfc7d885cf0101035637c866f19e2180c02c805d00ae016c0e2823d055e168428385390e7e101c611837d0e61022e2028731072e32f4040c0270e4d01fe35d873080ef05e43934027829a1b6a004c70d083a1b62003c009000e1b1c2f9867f17021cb2004c0770e39001e36d874300ee04bc00382df00b2017402b8b6b17de002460a4007825e001c03f84ef004e0e7c0c486e680ff1c7401384490116016402d807e804f016c01381350102015c5f6815716ae035209ac4370e59009e04080070ace362c01381350816052411340d582aa1932013c4fb0102001c0138f2b0a52088400f8c19139233ea040c0070102009c003808101aa3c1c29440d58102001c02c805709f6035409f8be481ab020427d800700b2015c06a8be3027f1ff429440d5810213ec003805900ae113c2948f2b0c26335c5ee408180b2016c60885670bfe349402c805b181e113c16b8c0880ff0b7c60640098ace05546de400780ba035402b807b000e2fe409f85b117ed001e03d805700ba035455382c3030a2f6c5fa800707e62b8a003c05700ba0024003807f0102127425c8beb057e1a7c0f640d580f6035402b805b14b206da06ac0d5029316047b940d5858637b42b3814903022b3c06a81350b3a292a0c0c13f00f6016402b8be682930b0c6f382e9107904fe1618442820310a40b18d7b0306040209acde71bfa33ea097c71d01170bc4389407780ee1d0c398801707e20fcc170808b0ce2183432e87270e5a1c8c1d98433146e33bc39b83430e75022e02c805d0d7632443a740778e8601dc2798567197a109c1be8a8701162dec09a40778332017402d86db0e0e1cfc210856514661cdc32a84df0e2615e475980770e5a3d2439d843709961be208fc5870091041e3568665147d036e355856d0b161ab464b86af0d2a14242c68ef501b6041c20c80d70e12236c46f80bd0776052447040db81b600442358782820f01242848a2e81b704fc00881ef0a123bd408381cd03de108406d8808820f04fc00881ef0a1210843c340f99a6a096a069ce7d03c1) (ReplayFast.packedGroup 6 0x20ac0e588dc80ff00bc03ac56705c615a40ee8b1701e20bc4071403b835207fc34d84b4802f15a40ee8b8d16422d045188ba3015a0e5407181ff005609bc17c81568013005c01d8e370011005e00b89768077002401d863b160100ee00b893b00760bc44d3403b80ea25d400b893b0076005c4de88fd001201fc3e28e4101c2229410d84f3138101fe00b80090ace32f44e0843508860b845ba8af4807704d40044017802e00ec004806312ea208c26188d50012208c0318975057a25e200dc49d0035005e00b80df12e60024279807e81bf2354004806300fe005c2ce8e03052e208c4ba8567195a10ac4b7800900fe0b941d9862712361e9c16e80e101e60c3200bc01701be257a00bc82301d201fc24e895f0012005c14b814f16220a1a074c8230012018c4ba859d00fe159c46a81cf195a320400480e905be1ce2074c2fd18722dcc0d28b51183d037e411800900c6361407481c50012018c4ba83bf0aea01fc01d85ad05d2092c123897111aa1e9c39080ef087e0ed40918cf11f3e037a091c6d10b65037e22c86830cde11fc6898d731502100406f82a3062205f2077c97306fa0152074c0090b3a01fc2b38cad0f4e11bc4b7819312e233dc07088d480ff208c03a897500fe21a401d80ce80ff208c0048063007625d426181c1111501d603180088077235403a85a10012018c4ba888b104600ec3408c970bb22c3400484170b42159c546871b0b3e25e44b983f91c4901d603a88d50012018c4ba88230986059448d40759046002403a806312e901d62d0823b11a90026004897500ea01fc07480ab052903a60048975018625ec0a280a7001225d403a804900fe09cc71a8fa101b214746ed813d178101fe0a2800912ea01d4024897b00fe06743578d9919e2048c074851b04e603640f882b481d301242d080a70abe1a1c71a833d01d228ac0e280ef12e5048e03a8049001225d414a8419067a2bc447c407f828a00244ba807512f6029c09185730b161abc67880c300920a54740827280eb25ec0a28075001225d4053855f02a6067435780c319e216d403f85070ee21bf44348e3311463c9c505818112e101fe4ba88e1114e1f1c7198823137e072c03f415392f605144ba80a70186048c2b9858d0b161abc67881530a0e2384750882282a721a443c8e2b16ba20fc451413d838a069a03ac00903ee25d2004c14512f6157c0b9819d0d5a1adc6cc8c970be206142cb8a410a0a1d3403a87c712e210dc51a8a3d001211447b882710322054a03ac17311c206743578d9519e21a0c053807b00ea26fc721813d194501d63a680a700ea25c40c089c6830b25ec0a2817308e606144bd814502e6067435780a712e215c40cf821d11c1067e34a868303d62c320a2c14512ea25ec0418145033e078c11087a712f6067435b85f112be064c51e8970844325ec4ba8295043b3ea441141e383c6087420b80490ad62bea10ec97b03c625c421b8b2f0c41078e4bd814503c6222a0cfc14501d6061209ec3c904b903e61d9843508ea3582075c42f05d201ec38d813d005e150465c80f90a32067c07586a2827b0a4409e41e381b625d20a2c145043a2354115897b04421ac406182270e1e078a113c97b033a1abc67888231d5614e423185e312e50886061846312f628ac0f1c1e30f4d087644581f7818625ec036897112be1e9c5a88437084218820a2c73903ee0514472806d10d105164bd8463043a28ac0e281f708e6048c58a814500da2c020a2c8230a6a051210ec1f708e6048c4bd80c3043a08840e28717000221a43b88e33114508864bd8c5f00da3834472421d88e60bc409141f783ee25ec23981230ae612f4411858b0d5e33c475088d483ef25ec0fb822b08e6048c231820711ea01f464a80c111f1081e2318ad3092d07de239812308c628ac0e28bbf097a2c5446a41f18396208a0b4c42302d107b60f78cdc83cb07bc5a38b8683c3238428387e903bf029c470819904aa218a0ecc5071d5623820ebc7ed0a0e23843b285ef109106de0248b86830f1ecc283876c828b131c26888a480c7137c5fe8e2909c63a9a02ec18719610006031805d03ae124c00080bb8482092402d85288003017400081d7091e15a427e866b0a4616bc1c1825680c7075c24985ad04a20e3202ec4e109a60174213831c80bb02ec26981d7038a018c0ce86af19e202ac3568c970cde138425e81450092063c0db82af056a017429c8a57086a34342758400836f06743568c9711c23aec73788de828b10ac31940bb89be134c4d184bd134a11dc4c8406389be01b40db806300da134c052406380da075c05d84df0156071425e8fa309a6360c1718005028a018c3c8891d019623020a2cb1503ce200205dc0ab03ae124c0d9806d09a6360c26f82e3000a07144d1864703b2051405d82a1125105160eb8fa300c502ee0ef80bb0f4605144a541df8ece051442541d991a2079c40841d789c2134c0eb83650909075e27084d31a01073603681b7806a0b1a0d3c0e707e901de42b80771015066e13d8dd30a4101b636f806d052e2b8c2944123824623120ccc8e110e6141c2c4863f0e22012421085870f1d059674b804902870744097413b8efa032c457403180623794055848081132e9c44640319c4e00c470c81d708c2370409d8de5011206743578cf10ad216146ca81ef0b12)) (q (ReplayFast.packedGroup 6 0x32ec001401b802e00f2007c6c114d210140a087ca8007003c0018964801f00ac0f9801a8007236c17880450056248474b80031c8a12f402481cf0286110c16f8473009607740078c388097005c00d802b085e01144908e970006391425e8049057a1c6c4cb4045808a00ae015804f0036266402580350b9e01844db404f9332020c025c999009e036c025804f0a0e266400d818f0e66047c4c9404f8036224402780ab1325013e00d8891009626640ce86af0d2a1a0c0f7856d03d5012e02588911332006c4cb85cf01b6264a025c01b009624d44cb404b8096264c0248999033a1abc6ca8cf10d0607bc2b6801b11b625fc12e847d03da14e4579404b8156006a015c01700360b9c652802b1332012c009819d0d5e1a5434181ef0ada006c0f589968057005c4cc804b0026006c1738ca5033a1abc34181ef08e608cc68f802b0501012e4c98197003500f61738ca4806f0c94004401b803600dc02588ca806f00f4031801b121e1e2c2c18e971c6e335447f8911120e084c004401b803600f4031804f0fba00dc030c2f112a500de03181931d2e274c01b805d81c233da027c03d009e160c74b8e371c8a335402484bd0012000c02e897f064a08dc0d187de80bb272c04287d28007000c426404f80360bc4490404b85e2006e00d8964807b006c4b289990f5a3e9c0c98a030d6e17c451e8988807700040b3402b916e11ac4f5401b8056013c01d89990036017401e818f0092012c3c5403d80ba013c030804b00790186470850710dd013e027805d8076266402e8891003600ec4cc846b1325017643780db121d013e00d803b133200c40168510809700ec4cc856d003607bc0ca8080807b168401d8999011608bc283899300da1ddc71988a88077006c16e8eb3026a002401e813500923acc00d8cdb097a0b7402284730886050c01d8ddd108622a40e78c390392018201dc01b026a3acc00480450092336c25e82dd064a00ec11b8828808b018c4c9402b9bd2006e01588db00361a9c022804b0fc6255c4f682ef13b20a8402e88b9009e0a84004862b08fe141434789f104be1b3c42b853113450176070850903a21a42027c3250c29012e022802b11b600443ee8e3313a5011601580450022264a022c02b11b6006c4ab89ed008a0b944f686a710ae3a3c025846f13e1012e30e8cd10a0a165a022c01b1172255c747850900d6215a015c01b133215b446d801b0d4e01b402280a700960a8458a81d50d9a03540e5802b0d5d012e05387b7110216544aa404580da006c022833d0f7e0754490404594061abc6ca8045097a26a41508b1501aa072c03b40458d1a081c190879b0bde250a00dceb3001204d4170801b007b241c47f804900c63b8c48782131221006e031801b007a27844a98a170fb900f609a806313a5006e09a804905c23acc004803d12863b8c4ea84c1038222a4172801b108500f609a804905c23acc004832500760f7430a81cf0542206201dc7d303463b8c3ef403780c62782016c4e119f216e46f2833717fa118c41c8ba480571d7c3fa8cb510a900a6274812c802f00dc01480170a5a0d841b184db16be14a41a885690076012c7b981c9005600b402785cd0ba200a41a88b8d1ede2e1201bc037141200f45184041895a139a01bc0170a5a14a42b48037039200ee1d2864e806f005c294803b006e01042b388308083005c29684bd0a52143407a8041008a15ac2b6858b0d6a177402e884708b2128a02ec0170a5a12f407a80410a52143402280170a5a12f42b5856d0b161abc6ca85290a1a16a42d585670092036c27a8cc104a60c840cd8384808b15a42b380448083005c294850d0a5a12f42b485670a2e136c257800900820116752885c8083159c2b580411096218402481c2808314f42a282d902e500ee2b380170a5a12f42b4856b0076213c42988091082032c3ae8ef519721fca01dc0170a5200de025802c805f0aac4a2402d805a00bc5098203161500be10481fc805b005c50f8b1303fe2cc2015c02b144e00dc5094017802e00a61bf85a900523c42015c02d00562c62014cc250709005e00b85a91525005e2d580410076365c0148017008a136c0fc4017807600a41b1802f0a46005c16d8b70808b0a4c01dc56b009200a401d82750ace010425e83510ad200bc26d852303ba01d414e86130956027c022855703ca2e1c52e81cf015901165728b1714262c745278b2b059201145078aa30b8e05b40a8403b80820d442b4853d0a8a00bc0ee8075056e0b4401d8a3080830174020827500fe14f42a282c080bb0c0c014836316e101060178cd6805300a406f85a916aa3dcc325838480530d442d485ab0a8600a40538b77173e04641af811702222c0c51c8b7f00e22afc0168d8102da0adc61d82fd1ae205046d58ae1074603ec02040298ad2159c014802f13ee017404e8569005e159c2b580a913ce24344e88e41116902a62b580490ace15a401789f70aba3b4204ec56b0092159c2ae8ed10fb501762b48567005e155c0ee829b0342238c04e816100ba31ec591409d81b215ac02485670ad227dc304402981fa00a405b809d06360eb435485690ace00bc05c81dd015102e605c8b73173502762d48388805303f45a585410a7a02740148d8881bf0264047838a8153155c58e403b95fa2d0459080a904da00ea056c5691126) (ReplayFast.packedGroup 6 0x20c0ce86b90bf61abc6ca801108e600540018ed712c20c040c980fa802b1674213837d01b61d8c7c2809b002a015412180848097033405e80111972012c5c580dd0146140206ec0bd001200f4041819d0d5e36540018ed701f203744128b11040903e6041819d0d5e365405e800900063b5c01e81cf1049012e05e8009007a020c0ce86af0cde365467884730b12139c7c2846906d20df40018ed712c237c40e7804a819b167405e801108e61624172829702be02141c180c195de14b205ec0bd0022033401e8083033a1abc0f780c11f2e0c8466480f9000626b40ce40f9848a0376001819d0d5a325c357866f19e23434157850d0a721c7c22640c180ee00f40e780c1104902f606e80bd00ee00f4041819d0d5e1a0c0f78d1f14ae344a06ec0bd00ee00f4041819d0d5e36642af81cf01ba14140dc40dd909211fc3b240cd8022020c6f480cd007a020c0ce86af0cde33c40f785ad084e000c06e8f9706421c541c340dd817a01dc01e8083033a1ae42fd8011038a073c12d827f01821d6c71d89608183020c0ce80bd007a073c06040cd810607bc0ce86af007a0e341908223017a01dc41280c18d5e11fc3ab40bd807a020c0ce86af0d0607bc00880bd0532071452283211a0d02f60088077007a020c0ce86af00f60ba435c85fb1b2a036468981c5197209fc05e80cd013d02f60c681a1060201244b18ab912c101a66898043839e20ba01ec0c1017a020c0f7801108e61624384803d084e0df406d8f850136005403c88b3093e0154034800909ce0ebc5888043100a0cfc2c483f51882201a04dc4270b3a08041e08e9f02f6089425b8549013602e416c403d810602f4001819d0d5a199401e84690bc60ed446c40db843e0d3a060c01101d602f604181ef033a1abc34188e1169a0c8414081c50d2a1414008845b08ba219c3c1403d8006237c78688d8802710ac6ff401181b602f444b84731f1221940088013033a1abc0f78d130fda0364111832101ba00f44468941024500f607080c10eda00f400140dd8022004c0ce86af1b2a33c40f78555194e359c3b681111119035e0fd8741000502f62b680bd00060044009819d0a0a36642af8686817b004400981ef033a1abc3418d1f0a0a11cc01e8b0f0ed10226206800280230224008819d01b622243b6819308421adc2f88a3d111d022604480db01ba02f408f855f009216d205ec0db01ae0224041819d0d5a325c6cc811f0abe037405e8687000503762828896817b0eec34a855f0b6a225c06e88948113047c3378d95017a01dc02480db111a03e40018cc90642022205ec0db010607bc37d8189111a02f4091c0031486223a08fc6af033a020a08bc003022a28fc3ba8f3b1139045621a8002822311b421185f481f700243d48ed70f5d03d607a872e819b16942ce8ecf019a058a07ac5a505ce06840d5824d022a058a079c4190d5e1ab433785b5192e32442758a3481e30994137821081df31c463683fd182503a603b804881c7000c2cf809e81bf295406ac5e30005005e00b81e88173005c0bf40b7802e06ba056c017038d02a600b81b4813f005c656409d802e3d82045c01710a1021600b85ae8103005c2ad407f9cde1ec203bc4bf037901d600b82ea80d70dfc665406188be1442006c0450b12018402480c300d6029c0e686cd0d6a1774006846100ea23845c3850700fd01d605386cd0d6a17743578cf1009201dc0658075109218143f84077814e2e1c03b87a10a0604ea03bc50701021d42027c4270005003603580450b1207340538061018600240278e1909a639fc35880430642076c0d88077001a1b3203bc427140a0dfc5ef404f808a162403581cd014e0184061855f0ada162c35786b50bba021424281c5009e23840cc8077011632d46a081de8117030c278878080ef1fa465a8752809f029c2b6858b0d5e33c42af80771c56013c40f4077814e15b42c586b50bba01dc09d808100eb38cc03a4077814e15b42c586af19e201242af8ea1056a01dc5c380e10a0e1e82042c04500c201ac2c480c3064216240e680a70ada162c35a85dd0d5e36546788049170e075c03a8ec1079614e40ec807f01c204ec040c77b09e21daa03fc589039a23846a081e080eb1ad42ee86af19e2029c2af812700ee01d4197407792921e5c65a887c80eb1ad42ee86af19e2029c0f38d271d421294105400d8d6e17c43568c970d5e19bc6ca8cf11b32157c0018d610d0e01fc006850703b22384150894880d70114231806b0002330c29a864480d7011403b84d300d601d40ac400d90fa21ac37f800c80ff000c6b086eb100e205c006c00d1a4d01ae022807709a601aa03bc535008a01c6346806b88c61912030c04500e201ac269806108c628ac03accff06b101c602280610b12030c038842b04e63a6c7914071806a011403584d319562c9a035c017008a3ccc2c48061018612645a186b1003a01ac2aa854f0a921a94139406b977e0112030c0450b120734000801c809f1fac65a875480971adc2f880c1086a3cec3ad4045810600ae01580c6807b005c65e400d883210d46868b3f14d20be417b8f71075605540a6800d1a6e0864202840309d60ee41b8402b802600f401580450542012c009898a809700242c4889319e6060a022c013124500ae00b82e50056280c35b85f1166500f600988dc8057)))) (q (q (ReplayFast.packedGroup 6 0xae01380111125009e2c4800d0b9e001a00fc00d000e16242e78011005607bc09c898b033a393c35b400d800e007c23185b9003e00340008007003e003c038401f803e003c01e8011005a009c4f2894d098e29e40228034804f003401385df167900b6013802d000e17ac006402d8022007c3d7819d0d5e365400889810022372c4c540278d42067435b85f103de00440078793001a08ac00384e9005a26e43de87491366024c0138421086e2cf42c78a3d1cf209c40aa402d833a00443d786b70be20044210819300d1007e00f801111b9007e003800d0002007c59e88d8803f1434086400d8022003446e8007003e02440ac8463001e191200fc01f0d9a1ab464b800718460df400184631a1a14347af8f2b15b9007e006800f007a00440f784c7003e2452006c00f007a0044006802b005a131c3f28e3313b500b601e802d039600ac006801100921b3458a8ddb0d5e1ad435b8cf11b3617c47558539006205bc01a8b3d086e182c0788f711cf202c401940358faa03844e6403180560124008800d00d100b6015800d001e00f400888bb0ef222ac26380ca8057001c00780770c010036006803d0396001c00f819d0d5e33c41578539056a1ab464b866f001e00b4231858900560fd42f180d700062c4403e837d0896308c291841a805703640038463009628aa014ce2b02d50036014800708c600340ce86af19e219bc0158a2b08560cf461181b31bee04541b48003125e1002015c029001a067435b804300561dcc72787748057032c44640298086001c36686ad0d6e19942f88029067a06cc08b4029801e1b3435b85f1000e13a401e8011009200a4456877311361bfc072856f1e7636c45c3845505e60a140bc850a8053003c36686b90bf61adc2f8800709d20044719877b0ede1b5c5c38027018a154c17982f50291003e00780290022001c12f802a801f00a40ce86af19e200c40038f250a2e2a14001803505520a9c7c2806506d20a7c2ac86b70be219bc00880390482003c15888dc801f004406c829904ce003a01cc0070a2e14a201ac0070a2e2a140018031054e3c940ce86ad192e388c4754031800e11a42c2859d01020ebc0ce8b6701a900a608580078072001a012c33b149200fc1e2400780520094003806d001b003400f8ca70b7100a60148007004a01b40ce86af009200c42af80790b6900c62c4819680530094003806d033a1adc02488e1005221ac727886c804b001c01a819d0d6e011c01280310076235c72788d8806323842838864804b001c023802500be00040b38007004a00d40ce86ad192e020c3d9803100fe10dc3d54083808e168401a819d0d6e17c47198961032628f44be405f80be01e6053818701962234283898480bf00d40ce86af19e20a32012c0070f4a1624061870300be33e45c48bfd0d62119c6dc802480bf02ac0034047806a063c01c8048808b01dc0064039800e01dc0354007800e00e400887ae807300e40538011008e219a01cc011133a00e402280030b3e029c02f82e5084e021202fc6cd0d6e17c4008898b002210dc79d8966808b029c36680110abe03cc4c5403980221ebc003c007008a00e400880a700be0714217807900921064001898b0b3e0eec4ce847701a6022c4cd4079802201140ce86b70be21abc67888dd056a0364560818d00d328f44c5405f8072004414c80d911ba390c0768980800f00e4008800700ee01ec14c842f02be0e3406c8035064206743578d951d822602003c039007a017c071819d0d6e17c43568c970d6a366c0e28351014e00446868a69167e03c40b780b10e6a001a02fc6c3006900e601c8011014e011c0db4039802200e403b802a807300442af819d1b3200e430b8003008e1a1a01cc19d002200e4023c99d0a0e224a01cc6af007a157c2da801111262374008803912cd010e0f7801e807b004441588010a3e010c01e800d033a1abc6788047038a0ad406c82af0a72012e215833d04e6023406f404781ce00f628f803c8087147c03b803d90021d5c7198824803f00b4006401381ea30c2008c0bd001200f4041819d0d5a1994357869519e21a0c0f780110456007c213804b0b420c8c6bc81c503a6004c22d8b4d064211740218a55027e37dc06c8369056214cc152826b008e0f9c39540438092012a009c08303de00f4009804b0b42010c6bc404b80f2012c009898e809700f402585051d5d012e009803d010606743578069010606743578d95017a00246e4801f002600f40f780d9130a010c52a83211f2d007e01e805f039e012c008808303de06743578013003e026c41780798a0a01e204dc003083a1d5a03cc18f0105017e04181ef033a1abc00980030d06347c083898e803f10ac174807b00be3c2c1c6801f06423b3c0e28f9680bf01ec215868301b2344c1c68321169a010a025c083033a1abc6ca80bd0012000c76b80130d2a1a0c0f78011130a14142b681eb0f9218fa009c011010600f4009819d0d5e07bc0e28f97064202ec05e847300263c940e484d6802b14d41a54013817a11cc2c480150026012c147852c8097162400880bd002a004c239821f0182017c215837d06f608a451d807907022a62009c011010610ac2ce8a9300963c947c28469048a087c1bd801316d1012e05e8632802b0334008804b01d6005202ac2e90109005605e800904fe) (q (ReplayFast.packedGroup 6 0x260446b81cf1a220aba00fc949057a231a00dc00105c200d44138001006a006c0248eb3003a007c012884700c6085c42287f1001e0702012c001006a006c0248eb3004a00e40318030807300e42bf86590cca392a01cc039006a0074012801f003600ec40b8755010e10dc6698dca807700040318001006a006c0248eb3003a009401d83b10062196433280271c9100ee000801d19b612f400f8035003601244238845042e07043f840318062007a01cc827006b000403180011d6600740df80350076340400081bf1d6600e201dc0b3003d00e66198bb5016230d201ac01d037500ce01b822c806333046e580370ec100a62468174804f15d42bb898c804b07cc000401f800207cc00f863b0001007e00f800105c2085a00fc001003e006c012806312010096000801f004a0c8403189090f1a245443887b908460ec42b184371ea6040c333860d11c236543378679079a04ac04a40258002007c20f806312121ee4311401f8002006c02482e11dc6007c0128037004e00a455b8a291c06238403983b30d1100a601b8029005b10dc2bb8f86805320244c680cf10d9009e00082e1003e009401b804f0d26009c21a8c70804f000400f82e11dc63402012c00100361e2421082e11dc6240c10b886b019e201a00fceb3000100767718000803704d4000401588f236ba009c4d9000100461fd8000801713940004009800212842c080408007018c000c009000600ec00040098006002c00480010096159401f896300f23c9c03780130122020c21f81030021002600480138006000471a808b00e6002c037807480130024009850700230044001800100ee018400e4013800200b42bb843f000638d4037805f170219e430686e88013002c0018001001201c40238577076a10fc2b28ecb0cda14341b48081143a01fc56a805a8013020c2048002800f0dfc0154003802601c4019801b000610d41da85771b9a2e02001c0470016004c00080770856001c2b0809b006601a403880c117020bc42bb8f6b0cee19e433f850505ea33c4303860d0bf600447cf83e907c6344418080031f0a37dc15785a3064203dc0044013808e000403b8013003e1b2400a401f802624d400040138002004400980070a0a116c2b0800100e200f4051809b003e0034743832115ae122467e8d10803f1a1c3068a3e803701a4005c0570016000479380070a12380400f80111f0a006c1b48003010601c421a838e803f0004014800b1e4e02340038077003e00c40538e10803f00040418419003d002e0058027000200e45a18035004a01ac0004039804e039c00040358002009c7d88027006a138467f834a806b009c55980008057003405b4027800201dc27387048003030c01a82e70056011c0618027006a0b6c01c804919ea002c000859719a20abc0e2808d041e115c03e402b80e6025c0424027808e012401380350016000401581cb008601140498ec90155011601a800b011a012467a80010f4a3b44016402b80560124000808f0c1100ae0248cf5006a0004173826300e1009e013802b076200d467a8001009213b413182e7008900d60348035000201c4178806c818700d467a8047010600042cb865d011e184403840ab80da00b2000c0ab0002001c284803c8157000400385050022002c06280351e0a0c1c00140018002004428380c3015600f2061c0c3018b011c0388035006603843088d9500d219dc5c040c3800200442838057801600f2000c0350002173c0388047011e015c01e81cb006100060008bb30216111a060c193006502f607780b10cf502ee05384b080fb254403e86be812b013c0018384811f00cc070803480cb02ec63a40598132023c04a8444808b01640324043808a010c0e58026817731e41fe8c16816f022c04440ad816e003c056881a816f2074053895880130d7400440b186aa0022056c4c90011029e267800880070df400140978852000a045c425000501ce2cf800280df018c2c3406d883e032202dc5650902026c03f8f171d950106037800880730a8401c400b80160a5c0368529008214b2014c21714e20b940898119012d002e00580110052062c24a80fe80530a5c294800b002201b456380730052016a005c00b052e0e9429440298672187a005c2970a52022c274800b00da001c1728a83052e14b425e8217135e18b403b814f038a0b6c01480468117136c7a4401380760ba45c18013000e3804040807b085a0ba4008850500e2029c3688a3500fe161405680030b3e0eec1bc8101011602dc4fd8e8702663d8c12c40ad885a03b426640a780ee002403d82e90a0a1a0c2da84190006167c1dd8379020227ec74382cd02660c840568b4d09820242003c007133d028e00389248137001c63d4059800e0162049c0070669024600389a2811b001c2ab4083800e2982040c007058d01fe0038f1280fb001c73a4079800e1d2a038c007132101a6003896c80cb001c3b3405f800e1dfa025c00711e5011e00388e2808b001c4824043800e22c201fc007114100f600388988073001c4944035800e261a019c0070f6900c60038830805b001c45a402b800e214a013c0071095007e30b80028023001c4d2400f89820022006c3bb0005001e006800f01d6001a007c027001e00444cd801f0056009c01e801114da1abc62d88dc803f009c00f80111245) (ReplayFast.packedGroup 5 0x15942ba849d007e129c3478d73075e00ae1da808b011100a62868078804f00fc1da83b100ca01a4015402380ca0ec401f402180060adc040401980320832000c0730001007603780008033044c0004005800204640084001803a001401c8071000200640338022803300e40388035004204c41a6834b0032023408d4021800a00e40388001042a00d40368021023600a4217808502ba001401c8071000201b401a82150042046c0148b950632000c2cc4021800a009c01082a70ab201b405c8c1d0249009e002806d05a5008e011867306fe18cc028804f096e02f2010c0050072043c1674005807201c400e800506960d3401080990209001600e803900e200142178215000601540ee815b004e01f404b40279786020a002c039006a000c024801d012a00140168043004e391c018c2f1007d009e01388dd006e0f4432c86651c9600c2016c02d00920104056803d11921e0402f819319ed00f60198075005f253402d819300b900b60248045105600dc1e886630bee013401e4005812a007402480d9010e0014022802d005e0384400402f8eba1d842bf80370c4500b67cc87fe800b0014016809b008200bc056803718e6194439e402d809212f404d8041005e00dc051802d1191028e01b80e104461e643338e4c8143233c070879e8137079c09088de810f07e4043811a812b01c401c40758faa391c3ce4039802201d401c80950045025e5528641070902560338c6f01622f32044c37f0ce60222049c0250f99024624980a88053006401483d2809701c4005804a80033914000408f82ee000200dc01b0d79023600d8b8e810f006c5844083803630b2040c01b018d01fe00d80a480fb006c603407b99aa000203ccce3000101d62cd800080e70b7c000407187e60002037c591000101b62c1800080d71604000406987da0002032c01b12c1018e00d896a80c3006c4dc405f8036230a02dc01b1261015e00d882080a7006c4b4404b86ce0c5c00080fd0c31005623d8014808f00943e54045804a1d6a021c01b05e22582020c0250f2d00fe00d8962807b006c644403b8036052a011c0011cbe008c1d183a5117d008e0008063004607241a340238046000400d8ee30b81008e61a802318ca08ac0008bcb028e172c2df820900a63b8c094828918ba098458880048047008c5f8800100f6093c5b78ee30c9a013c1c18693069a0d2c0328099004204da011c00104563b8c1488bcb01420a2c00281f500460d2a015c001011600341ec832d04d202d47b9802a800f19a400340399cd2000201ac3f1000100c600d8ef6804b209400d800112fa258403184371e7619dc33c8cf10c1a))) (q (q (ReplayFast.packedGroup 4 0x1240538237057a1eca008c01300d601ec0088013001a015c05780a700c63b54007c001001d004e00580528023002c0308013000a0034000805b0af20a840328565002200fc1d88437142228d46b9885f0da5002e00180170016000449140178042002e002800b00ca0bc400280011239002e00080050036005c533800d0032005c261800b00f603a42a38143013e21da005c00b0aea130c22c803704463a7200dc00d0032130c0e78d1308b215d4347800b094500660008082802f11640068017076200c200bc00b0afa0a842b28d7305e21b4451a803e801b000401d4009800a0122003c0a7006500160008007000a00d400c8170800f01dc01a8009001a001c00d84330d26003400f8b9d003a10ac08e80d10132005a00fcb9d003a0f540488083159212cc04e400d88560f640068693003610cc5eb8c850162322a008c01100262832008c00b00fd003e4608011006a004c035807b011e204c02481cf014e007c7088037129e088c508400b941a002c24e850f001e0004493834d06ca0162011c0250f9d003e00782b70075003e178800f0042116415085650aea12742d882bf004635cc33383eb007d008e01183af007e009c015400f85e200841508575005200b4032803f006e003c22c83b1035a1684496402d804200a400784590542) (ReplayFast.packedGroup 2 0xbc4017800c800f004400980050092002c049800d0002005400382f101410056005810880270014057800d0092004c011850501760112009c005009202bc00680370026005c00c876501c200540b44019800a00dc024800d0a0a05a44018b1e802f00140248685001a1d9430a82a10002207a009c005006e)) (q (ReplayFast.packedGroup 1 0x3a002c001002202fc0008005001a004400381cf014e0bc4004800d001604bc708888501d62572003c0010029001600387af0002001400380470022) (ReplayFast.packedGroup 0 0x96000c002800101010016002801105e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24589 : (runProg 6 (evenMask 217) (s24589,get4 s24589 0) p24589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h44 h48 h63 h64 h68 h76 h84 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24589 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z5954 u68 68),Z974,Z974⟩,⟨(R Z2316 u61 61),(R Z7217 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3471⟩,⟨⟨(R u7 Z309 7),Z5214,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1187,Z6122,Z1187,Z1187⟩,⟨Z2581,(R Z7767 u28 28),Z2581,Z2581⟩,Z3775⟩,⟨⟨(R u76 Z522 76),(R Z5376 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6340,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2769 u118 118),Z4236⟩,⟨⟨(R u71 Z736 71),(R (R Z5545 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1957 102),(R Z6654 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3046 121),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),(R Z5988 u68 68),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7413 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3534⟩,⟨⟨(R u7 Z335 7),Z5245,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z6176,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2631,Z3823⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5423 u29 29) u93 93),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1712,(R Z6386 u44 44),Z1712,Z1712⟩,(R Z2877 u127 127),(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R u76 Z796 76),(R (R Z5577 u29 29) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u71 Z2019 71),(R Z6696 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3191 62),Z4962⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5148 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z6032,Z1103,Z1103⟩,⟨(R u63 Z2415 63),(R Z7562 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3620⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1359 31),Z6228,(R u31 Z1359 31),(R u31 Z1359 31)⟩,Z2669,Z3874⟩,⟨⟨Z653,(R Z5464 u107 107),Z653,Z653⟩,⟨(R u102 Z1757 102),(R Z6434 u44 44),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2951 121),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),Z5682,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R Z6816 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3337,Z4987⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5188 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z6082 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2535 121),(R Z7651 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨Z459,(R (R (R Z5336 u29 29) u90 90) u93 93),Z459,Z459⟩,⟨(R u76 Z1439 76),Z6286,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u120 Z2704 120),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z701,(R (R Z5511 u29 29) u93 93),Z701,Z701⟩,⟨(R u99 Z1847 99),(R Z6516 u104 104),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4915 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5790 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2188,Z6926,Z2188,Z2188⟩,Z3390,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5962 u68 68),Z982,Z982⟩,⟨Z2336,Z7295,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R u71 Z318 71),(R (R Z5222 u29 29) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),Z6146,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2585,(R Z7834 u104 104),Z2585,Z2585⟩,Z3782⟩,⟨⟨(R u76 Z575 76),(R (R Z5384 u90 90) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1656 u95 95) u128 128),Z6348,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u62 Z2790 62),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6668,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,Z3071,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u93 93),(R Z6006 u68 68),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u126 Z2384 126),(R Z7497 u44 44),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨(R u7 Z339 7),Z5269,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z6184,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u99 Z2642 99),Z3840⟩,⟨⟨Z621,(R (R Z5429 u29 29) u93 93),Z621,Z621⟩,⟨(R Z1735 u38 38),Z6396,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5608 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u48 Z2035 48),Z6704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 Z3205 126),(R (R Z4969 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5153 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨(R (R Z2451 u112 112) u127 127),Z7586,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3656⟩,⟨⟨(R u65 Z418 65),(R (R Z5318 u90 90) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z6238,Z1375,Z1375⟩,Z2676,Z3878⟩,⟨⟨(R Z675 u30 30),Z5469,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6452,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2955 121),Z4445⟩,⟨⟨Z873,Z5700,Z873,Z873⟩,⟨Z2145,(R (R Z6842 u28 28) u68 68),Z2145,Z2145⟩,Z3355,Z5013⟩⟩,⟨⟨⟨Z268,(R Z5196 u90 90),Z268,Z268⟩,⟨(R u31 (R u7 Z1143 7) 31),Z6092,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2544 121),(R Z7695 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3719⟩,⟨⟨Z473,(R (R Z5343 u90 90) u107 107),Z473,Z473⟩,⟨(R u126 Z1546 126),Z6298,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2719,(R Z4144 u84 84)⟩,⟨⟨Z705,(R (R Z5516 u29 29) u93 93),Z705,Z705⟩,⟨Z1871,(R Z6546 u28 28),Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4921 u90 90)⟩,⟨⟨Z938,(R Z5809 u107 107),Z938,Z938⟩,⟨(R (R Z2214 u35 35) u44 44),(R Z6961 u28 28),(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3425,(R (R Z5057 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5086 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u28 28),(R Z5972 u68 68),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2345,Z7340,Z2345,Z2345⟩,Z3505⟩,⟨⟨(R u71 Z324 71),(R (R Z5227 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z6158,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2596,Z3789⟩,⟨⟨(R u76 Z582 76),(R Z5392 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),Z6356,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2837,(R Z4296 u90 90)⟩,⟨⟨(R u48 Z773 48),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u7 Z1981 7),(R Z6680 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3106,(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1080,(R (R Z6014 u44 44) u68 68),Z1080,Z1080⟩,⟨Z2401,Z7520,Z2401,Z2401⟩,Z3570⟩,⟨⟨(R u7 Z343 7),Z5275,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6194 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u99 Z2647 99),Z3860⟩,⟨⟨Z629,Z5437,Z629,Z629⟩,⟨(R u102 Z1744 102),Z6406,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u57 Z2940 57),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5613,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),(R Z6793 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u31 Z3231 31) 63),(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5160 u84 84) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1119,Z6048,Z1119,Z1119⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R Z7593 u28 28) u44 44),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3689⟩,⟨⟨(R u65 Z428 65),(R Z5325 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1389 u95 95),Z6252,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2686,Z3882⟩,⟨⟨Z680,(R Z5479 u107 107),Z680,Z680⟩,⟨Z1818,(R Z6476 u104 104),Z1818,Z1818⟩,(R u121 Z2959 121),(R Z4904 u84 84)⟩,⟨⟨Z882,(R Z5759 u107 107),Z882,Z882⟩,⟨(R Z2162 u44 44),(R (R Z6846 u28 28) u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3373,Z5019⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5202 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z6104,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u121 Z2551 121),(R Z7745 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨Z484,(R Z5348 u90 90),Z484,Z484⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6308,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,(R Z2740 u61 61),(R Z4159 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5523 u29 29) u93 93) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1894 u38 38),(R (R Z6554 u28 28) u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3021 57),Z4925⟩,⟨⟨Z961,Z5833,Z961,Z961⟩,⟨(R u76 Z2284 76),(R (R Z6996 u28 28) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3441,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5094 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1047 u29 29),(R Z5980 u68 68),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z7358 u28 28) u44 44),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3519⟩,⟨⟨(R u71 Z331 71),(R (R Z5233 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),Z6166,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2611 u118 118),Z3806⟩,⟨⟨(R u76 Z591 76),(R (R Z5418 u29 29) u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1692 65),Z6370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2854 120),Z4324⟩,⟨⟨(R u76 Z785 76),(R (R Z5564 u29 29) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1993 7),(R Z6688 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3120 u128 128),(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5128 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),(R Z6022 u68 68),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u48 Z2408 48),(R Z7528 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3611⟩,⟨⟨(R u71 Z368 71),Z5290,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u31 Z1352 31),(R Z6216 u104 104),(R u31 Z1352 31),(R u31 Z1352 31)⟩,(R u99 Z2658 99),Z3864⟩,⟨⟨(R Z649 u93 93),Z5448,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1751 102),(R Z6412 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z2947 57),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),Z5638,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2100 57),(R Z6804 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3319,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z6056,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2509 57),(R Z7627 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3707⟩,⟨⟨Z440,(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),Z440,Z440⟩,⟨(R Z1393 u95 95),(R Z6276 u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u120 Z2697 120),(R Z4059 u90 90)⟩,⟨⟨Z689,Z5494,Z689,Z689⟩,⟨Z1837,Z6488,Z1837,Z1837⟩,(R u121 Z2963 121),(R Z4909 u84 84)⟩,⟨⟨Z909,Z5766,Z909,Z909⟩,⟨Z2183,(R (R Z6879 u44 44) u68 68),Z2183,Z2183⟩,Z3384,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5209,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1167 71),Z6114,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2572,(R (R Z7760 u28 28) u104 104),Z2572,Z2572⟩,Z3760⟩,⟨⟨(R Z515 u12 12),(R Z5355 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z6330 u104 104),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2761,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5528 u29 29) u93 93),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u102 Z1902 102),(R Z6566 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u63 (R u57 Z3031 57) 63),Z4931⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5898,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2297,Z7026,Z2297,Z2297⟩,Z3452,(R Z5068 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5075 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R Z5956 u68 68),Z976,Z976⟩,⟨(R Z2318 u61 61),(R (R Z7253 u28 28) u44 44),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3472⟩,⟨⟨(R u7 Z315 7),Z5216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,Z6124,Z1193,Z1193⟩,⟨Z2582,(R (R Z7808 u44 44) u104 104),Z2582,Z2582⟩,Z3776⟩,⟨⟨(R u76 Z525 76),(R Z5377 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1649,Z6342,Z1649,Z1649⟩,(R Z2770 u118 118),Z4240⟩,⟨⟨(R u71 Z740 71),(R (R Z5546 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1959 102),(R Z6656 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u121 Z3048 121),(R (R (R Z4938 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5990 u28 28) u68 68),Z1072,Z1072⟩,⟨(R u62 Z2367 62),(R (R Z7449 u28 28) u44 44),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3545⟩,⟨⟨(R u7 Z336 7),Z5248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),Z6178,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2634 u35 35),Z3830⟩,⟨⟨Z599,(R (R Z5425 u29 29) u93 93),Z599,Z599⟩,⟨Z1715,Z6390,Z1715,Z1715⟩,(R u120 Z2911 120),(R (R Z4375 u29 29) u93 93)⟩,⟨⟨Z798,(R (R Z5579 u29 29) u93 93),Z798,Z798⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6698 u44 44),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4964⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5149 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1104,Z6034,Z1104,Z1104⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7568 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3632⟩,⟨⟨(R u1 Z404 1),(R Z5314 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),Z6230,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2670,Z3875⟩,⟨⟨Z654,Z5465,Z654,Z654⟩,⟨Z1758,Z6440,Z1758,Z1758⟩,(R u121 Z2952 121),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z859,Z5693,Z859,Z859⟩,⟨(R u121 Z2128 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351,Z4992⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5193 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z6084 u104 104),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2538 121),Z7676,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3715⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5338 u29 29) u90 90) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6292,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2706,(R Z4131 u84 84)⟩,⟨⟨Z702,(R (R (R Z5512 u29 29) u93 93) u107 107),Z702,Z702⟩,⟨(R u99 Z1852 99),Z6524,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4916 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5791 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6927 u104 104),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3415,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5080 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,(R Z5964 u68 68),Z983,Z983⟩,⟨Z2339,(R Z7322 u28 28),Z2339,Z2339⟩,Z3500⟩,⟨⟨(R u71 Z320 71),(R (R Z5223 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R Z6150 u104 104),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2586,(R (R Z7843 u44 44) u104 104),Z2586,Z2586⟩,Z3783⟩,⟨⟨(R u76 Z576 76),(R (R Z5385 u90 90) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6350,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R Z2795 u38 38) u56 56),(R Z4275 u90 90)⟩,⟨⟨(R Z754 u95 95),(R (R (R Z5553 u29 29) u93 93) u107 107),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6672,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R Z3092 u44 44) u64 64),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z6008 u68 68),Z1076,Z1076⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7499,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3566⟩,⟨⟨(R u7 Z340 7),Z5271,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6186,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2643,Z3854⟩,⟨⟨(R Z623 u29 29),Z5431,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u102 Z1739 102),Z6398,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R (R Z4385 u29 29) u93 93) u107 107)⟩,⟨⟨(R u1 Z817 1),Z5609,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u126 Z3206 126),(R (R (R Z4970 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5155 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1113,Z6042,Z1113,Z1113⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7589 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3661⟩,⟨⟨(R u65 Z421 65),(R Z5319 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z6240,Z1376,Z1376⟩,Z2680,Z3879⟩,⟨⟨(R Z676 u30 30),Z5471,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6454 u28 28),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u121 Z2956 121),Z4464⟩,⟨⟨Z875,(R Z5753 u107 107),Z875,Z875⟩,⟨(R Z2157 u44 44),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3357,Z5015⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5198 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1145 7),Z6094,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2547 121),(R Z7696 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3722⟩,⟨⟨(R u76 Z477 76),(R Z5344 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6300,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2722,(R Z4149 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R Z5517 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,(R Z6548 u28 28),Z1885,Z1885⟩,(R u126 (R u121 Z2997 121) 126),Z4922⟩,⟨⟨Z940,Z5824,Z940,Z940⟩,⟨(R Z2215 u35 35),Z6965,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3427,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5974 u68 68),Z1023,Z1023⟩,⟨Z2346,(R Z7354 u28 28),Z2346,Z2346⟩,Z3512⟩,⟨⟨(R u71 Z325 71),(R (R Z5229 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),Z6160,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2602,Z3801⟩,⟨⟨(R u76 Z584 76),(R Z5395 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1668 1),Z6358,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u63 Z2842 63),(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u48 Z774 48),(R (R Z5560 u29 29) u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u7 Z1986 7),(R Z6682 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3117,Z4953⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5117 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R Z6016 u44 44) u68 68),Z1082,Z1082⟩,⟨(R u48 Z2402 48),(R Z7523 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨(R u7 Z344 7),(R Z5277 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),Z6202,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u99 Z2649 99),Z3861⟩,⟨⟨Z632,Z5444,Z632,Z632⟩,⟨Z1746,Z6408,Z1746,Z1746⟩,(R u57 Z2941 57),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5619 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R Z6795 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4975 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5163 u84 84) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1124 u118 118),Z6050,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),(R Z7594 u28 28),(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3690⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1390 u95 95),(R Z6254 u28 28),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u120 Z2693 120),Z3883⟩,⟨⟨Z683,Z5482,Z683,Z683⟩,⟨Z1830,(R Z6478 u44 44),Z1830,Z1830⟩,(R u121 Z2960 121),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z884,Z5762,Z884,Z884⟩,⟨Z2166,(R (R Z6859 u44 44) u68 68),Z2166,Z2166⟩,Z3375,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5203 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),Z6108,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2560,(R Z7746 u28 28),Z2560,Z2560⟩,Z3739⟩,⟨⟨(R Z491 u90 90),(R Z5350 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z6310 u28 28),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,(R Z2741 u61 61),(R Z4167 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5524 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1897,(R Z6558 u28 28),Z1897,Z1897⟩,(R u57 Z3022 57),Z4927⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5853,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u76 Z2288 76),(R Z7000 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3443,(R (R Z5064 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5096 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u29 29),(R Z5982 u68 68),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u62 Z2354 62),(R Z7359 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨(R u71 Z332 71),Z5237,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),Z6168,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2612 u118 118),Z3810⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5419 u29 29) u93 93),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6378,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u120 Z2855 120),(R (R Z4369 u29 29) u93 93)⟩,⟨⟨Z787,(R (R Z5572 u29 29) u93 93),Z787,Z787⟩,⟨(R u7 Z1997 7),(R Z6690 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3123 u128 128),Z4958⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5132 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u30 30),(R Z6026 u68 68),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7529 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3613⟩,⟨⟨Z387,Z5298,Z387,Z387⟩,⟨(R u31 Z1353 31),(R Z6218 u44 44),(R u31 Z1353 31),(R u31 Z1353 31)⟩,Z2661,Z3866⟩,⟨⟨(R Z650 u93 93),Z5449,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1752,Z6428,Z1752,Z1752⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),Z5639,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2115 121),(R Z6807 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321,Z4983⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5179 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),Z6060,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2512 57),(R Z7628 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3708⟩,⟨⟨Z446,(R (R (R Z5332 u29 29) u90 90) u93 93),Z446,Z446⟩,⟨(R u76 Z1426 76),(R Z6278 u44 44),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u120 Z2698 120),(R (R Z4067 u29 29) u93 93)⟩,⟨⟨Z692,Z5495,Z692,Z692⟩,⟨(R (R Z1839 u35 35) u44 44),Z6492,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u121 Z2964 121),(R Z4911 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5774,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2185,Z6911,Z2185,Z2185⟩,Z3385,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5210,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1171 71),Z6116,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2573,(R (R Z7762 u28 28) u104 104),Z2573,Z2573⟩,Z3762⟩,⟨⟨(R Z518 u12 12),(R Z5357 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 (R Z1574 u29 29) 31),(R Z6332 u104 104),(R u31 (R Z1574 u29 29) 31),(R u31 (R Z1574 u29 29) 31)⟩,Z2764,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z5530 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1903 102),(R Z6610 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3032 57),Z4932⟩,⟨⟨(R Z969 u67 67),Z5910,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2304,(R Z7097 u28 28),Z2304,Z2304⟩,Z3458,(R Z5069 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5076 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R Z5958 u68 68),Z977,Z977⟩,⟨(R Z2319 u61 61),(R Z7254 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3488⟩,⟨⟨(R u7 Z316 7),Z5217,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1199,(R Z6130 u28 28),Z1199,Z1199⟩,⟨Z2583,(R Z7812 u44 44),Z2583,Z2583⟩,Z3778⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5380 u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1654 u95 95) u128 128),Z6344,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u62 Z2777 62),(R Z4255 u90 90)⟩,⟨⟨(R u71 Z742 71),(R (R Z5547 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z6658 u44 44),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R u121 Z3059 121),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5105 u29 29) u84 84) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1073 u93 93),(R (R Z5992 u28 28) u68 68),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u126 Z2380 126),Z7490,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550⟩,⟨⟨(R u7 Z337 7),Z5253,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z6180,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2635,Z3833⟩,⟨⟨Z603,(R (R Z5426 u29 29) u93 93),Z603,Z603⟩,⟨Z1726,Z6392,Z1726,Z1726⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z4376 u29 29) u93 93)⟩,⟨⟨(R Z808 u112 112),(R (R Z5582 u29 29) u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6700 u44 44),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3198 126),(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5151 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z6036,Z1105,Z1105⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7578 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3633⟩,⟨⟨(R u1 Z405 1),(R Z5315 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1369,Z6232,Z1369,Z1369⟩,Z2674,Z3876⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨Z1762,Z6444,Z1762,Z1762⟩,(R u121 Z2953 121),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z864,Z5696,Z864,Z864⟩,⟨(R Z2131 u107 107),(R (R Z6835 u44 44) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3352,Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z6086 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2541 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3716⟩,⟨⟨(R u76 Z467 76),(R Z5340 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),Z6294,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 Z2709 120),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨Z703,(R (R Z5513 u29 29) u93 93),Z703,Z703⟩,⟨Z1858,Z6528,Z1858,Z1858⟩,(R u62 (R u57 Z2972 57) 62),(R Z4917 u84 84)⟩,⟨⟨Z917,(R Z5802 u107 107),Z917,Z917⟩,⟨(R Z2212 u44 44),Z6929,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3422,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5082 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R Z5968 u68 68),Z986,Z986⟩,⟨Z2342,(R Z7333 u28 28),Z2342,Z2342⟩,Z3501⟩,⟨⟨(R u71 Z321 71),(R (R Z5225 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R Z6152 u104 104),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2589,(R (R Z7844 u44 44) u104 104),Z2589,Z2589⟩,Z3784⟩,⟨⟨(R u76 Z578 76),(R (R Z5388 u90 90) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1658 u128 128),Z6352,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2825,(R Z4283 u90 90)⟩,⟨⟨Z758,(R (R (R Z5554 u29 29) u93 93) u107 107),Z758,Z758⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z6674 u44 44) u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R (R Z3093 u28 28) u64 64),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R (R Z6010 u68 68) u104 104),Z1077,Z1077⟩,⟨(R u126 Z2393 126),(R Z7512 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩,⟨⟨(R u7 Z341 7),Z5272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,Z6188,Z1296,Z1296⟩,(R u99 Z2645 99),Z3858⟩,⟨⟨(R Z625 u29 29),Z5433,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1740,Z6400,Z1740,Z1740⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨(R u1 Z823 1),Z5611,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6712,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u126 Z3209 126),(R (R Z4971 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5157 u84 84) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z6044,Z1114,Z1114⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7591 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3663⟩,⟨⟨(R u65 Z422 65),(R Z5321 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z6244,Z1387,Z1387⟩,Z2681,Z3880⟩,⟨⟨(R Z677 u30 30),(R Z5475 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6464,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u121 Z2957 121),Z4497⟩,⟨⟨Z877,(R Z5755 u107 107),Z877,Z877⟩,⟨(R Z2159 u44 44),(R (R (R Z6844 u28 28) u44 44) u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3359,Z5016⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5199 u90 90) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z6098,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u121 Z2548 121),(R Z7742 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨(R u76 Z479 76),(R Z5346 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u31 Z1558 31),Z6302,(R u31 Z1558 31),(R u31 Z1558 31)⟩,Z2735,(R Z4151 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5519 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1888,(R (R Z6550 u28 28) u104 104),Z1888,Z1888⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4923 u29 29) u93 93)⟩,⟨⟨Z943,Z5826,Z943,Z943⟩,⟨Z2282,Z6979,Z2282,Z2282⟩,Z3428,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5090 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u29 29),(R Z5976 u68 68),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2347,(R Z7356 u28 28),Z2347,Z2347⟩,Z3515⟩,⟨⟨(R u71 Z326 71),(R (R Z5230 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z6162,Z1222,Z1222⟩,(R Z2607 u118 118),Z3803⟩,⟨⟨(R u76 Z585 76),(R Z5403 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1669 1),Z6360,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u63 Z2843 63),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u48 Z778 48),(R (R Z5561 u29 29) u93 93),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u7 Z1987 7),(R Z6684 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3118 u128 128),Z4954⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5121 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z6018 u68 68),Z1088,Z1088⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z7526 u28 28) u104 104),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3609⟩,⟨⟨(R u71 Z362 71),(R Z5283 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6212,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u99 Z2651 99),Z3862⟩,⟨⟨(R Z646 u93 93),(R Z5445 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1749 102),(R Z6409 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u57 Z2945 57),(R (R Z4397 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5621 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317,(R (R Z4977 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5168 u84 84),Z194,Z194⟩,⟨(R Z1125 u118 118),Z6052,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z7595 u28 28),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3691⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z6256 u28 28),Z1391,Z1391⟩,Z2694,Z3884⟩,⟨⟨Z686,Z5484,Z686,Z686⟩,⟨Z1831,Z6482,Z1831,Z1831⟩,(R u121 Z2961 121),(R Z4906 u84 84)⟩,⟨⟨Z887,Z5763,Z887,Z887⟩,⟨Z2171,(R (R (R Z6874 u44 44) u68 68) u104 104),Z2171,Z2171⟩,Z3376,(R Z5023 u107 107)⟩⟩,⟨⟨⟨Z290,(R Z5206 u90 90),Z290,Z290⟩,⟨(R u71 Z1161 71),Z6110,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2563,(R (R Z7754 u28 28) u104 104),Z2563,Z2563⟩,Z3756⟩,⟨⟨Z493,(R Z5353 u90 90),Z493,Z493⟩,⟨(R u63 (R u31 Z1563 31) 63),Z6318,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,(R Z2744 u61 61),(R Z4191 u90 90)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5526 u29 29) u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u102 Z1899 102),(R Z6560 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4928 u107 107)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5855,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7023 u44 44),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3445,(R Z5065 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5097 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,(R Z5984 u68 68),Z1053,Z1053⟩,⟨(R u62 Z2358 62),(R Z7361 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3522⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5238 u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1229 u84 84),Z6172,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2613,Z3811⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5421 u29 29) u93 93),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6382 u104 104),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u120 Z2857 120),(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R u76 Z790 76),(R (R Z5573 u29 29) u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6692 u44 44),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z3155 121) 126),Z4960⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5133 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u30 30),(R Z6028 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7530 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3616⟩,⟨⟨(R u1 Z389 1),Z5301,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,Z6224,Z1355,Z1355⟩,Z2666,Z3868⟩,⟨⟨(R Z651 u93 93),Z5450,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u102 Z1755 102),(R Z6430 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2949 121),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),Z5667,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3324,Z4985⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z6062 u28 28),Z1129,Z1129⟩,⟨(R u57 Z2515 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3710⟩,⟨⟨Z447,(R (R (R Z5334 u29 29) u90 90) u93 93),Z447,Z447⟩,⟨Z1427,(R Z6280 u44 44),Z1427,Z1427⟩,Z2700,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨Z695,Z5499,Z695,Z695⟩,⟨(R (R Z1842 u35 35) u44 44),Z6512,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,Z2965,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5775,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2186,Z6917,Z2186,Z2186⟩,Z3386,Z5030⟩⟩,⟨⟨⟨Z294,Z5212,Z294,Z294⟩,⟨(R u71 Z1174 71),Z6118,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2576,(R (R Z7763 u28 28) u44 44),Z2576,Z2576⟩,Z3763⟩,⟨⟨Z519,(R Z5358 u90 90),Z519,Z519⟩,⟨Z1606,(R Z6334 u44 44),Z1606,Z1606⟩,(R Z2766 u118 118),Z4205⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u102 Z1905 102),(R Z6614 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3033 57),Z4933⟩,⟨⟨Z971,Z5922,Z971,Z971⟩,⟨Z2310,(R (R Z7133 u28 28) u44 44),Z2310,Z2310⟩,Z3469,(R Z5071 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5078 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R Z5960 u68 68),Z980,Z980⟩,⟨(R Z2320 u61 61),(R Z7256 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3489⟩,⟨⟨(R u7 Z317 7),Z5218,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,Z6138,Z1203,Z1203⟩,⟨Z2584,(R Z7813 u44 44),Z2584,Z2584⟩,Z3780⟩,⟨⟨(R u76 Z573 76),(R (R Z5382 u90 90) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1655 u95 95) u128 128),Z6346,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u62 Z2781 62),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z5549 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6664,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R Z3069 u107 107) u127 127),(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u93 93),(R Z5998 u68 68),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7491 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3563⟩,⟨⟨(R u7 Z338 7),Z5254,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z6182,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2637 u35 35),Z3835⟩,⟨⟨(R Z620 u29 29),(R (R Z5427 u29 29) u93 93),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1734 u38 38),Z6394,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z811,Z5593,Z811,Z811⟩,⟨(R u71 Z2023 71),Z6702,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3199 126),(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5152 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,Z6038,Z1107,Z1107⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7584 u44 44),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3654⟩,⟨⟨(R u65 Z415 65),(R Z5317 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z6236,Z1370,Z1370⟩,Z2675,Z3877⟩,⟨⟨Z663,Z5468,Z663,Z663⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6448,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u121 Z2954 121),Z4431⟩,⟨⟨Z866,Z5698,Z866,Z866⟩,⟨Z2136,(R Z6837 u68 68),Z2136,Z2136⟩,Z3353,Z4998⟩⟩,⟨⟨⟨Z247,(R Z5195 u90 90),Z247,Z247⟩,⟨(R u7 Z1141 7),Z6090,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2542 121),(R (R Z7693 u28 28) u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3718⟩,⟨⟨(R u76 Z470 76),(R Z5342 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),Z6296,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2716 u84 84),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨Z704,(R (R Z5515 u29 29) u93 93),Z704,Z704⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6538 u28 28),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4919 u84 84)⟩,⟨⟨Z926,(R Z5805 u107 107),Z926,Z926⟩,⟨(R (R Z2213 u35 35) u44 44),Z6931,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3424,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5083 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z5970 u68 68),Z989,Z989⟩,⟨Z2344,(R Z7338 u104 104),Z2344,Z2344⟩,Z3503⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R Z6154 u44 44),Z1210,Z1210⟩,⟨Z2590,(R Z7849 u44 44),Z2590,Z2590⟩,Z3786⟩,⟨⟨(R u76 Z579 76),(R Z5391 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,Z6354,Z1659,Z1659⟩,(R u63 Z2836 63),(R Z4284 u90 90)⟩,⟨⟨(R u48 Z762 48),(R (R (R Z5555 u29 29) u93 93) u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1977,(R Z6678 u104 104),Z1977,Z1977⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5111 u29 29) u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z6012 u68 68) u104 104),Z1079,Z1079⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7518 u44 44),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3569⟩,⟨⟨(R u7 Z342 7),Z5273,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6192,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2646,Z3859⟩,⟨⟨Z626,(R Z5434 u107 107),Z626,Z626⟩,⟨(R u102 Z1743 102),Z6404,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z2939 57),(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨(R u1 Z825 1),Z5612,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2083,(R (R Z6769 u28 28) u68 68),Z2083,Z2083⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z4973 u29 29) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5159 u84 84) u107 107),Z164,Z164⟩,⟨Z1116,Z6046,Z1116,Z1116⟩,⟨(R u48 Z2463 48),(R (R Z7592 u28 28) u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3670⟩,⟨⟨(R u65 Z424 65),(R Z5322 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u95 95),Z6248,(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2682,Z3881⟩,⟨⟨Z679,(R Z5477 u107 107),Z679,Z679⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6472,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u121 Z2958 121),(R Z4555 u107 107)⟩,⟨⟨Z879,(R Z5756 u107 107),Z879,Z879⟩,⟨Z2161,(R (R Z6845 u28 28) u68 68),Z2161,Z2161⟩,Z3372,Z5017⟩⟩,⟨⟨⟨Z287,(R Z5200 u90 90),Z287,Z287⟩,⟨(R u7 Z1148 7),Z6100,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2550 121),(R (R Z7744 u28 28) u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩,⟨⟨(R u76 Z481 76),(R Z5347 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u31 Z1559 31),Z6304,(R u31 Z1559 31),(R u31 Z1559 31)⟩,Z2738,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5522 u29 29) u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1893 u38 38),(R (R Z6552 u28 28) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3020 57),Z4924⟩,⟨⟨Z958,Z5830,Z958,Z958⟩,⟨(R u76 Z2283 76),(R Z6995 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3430,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5092 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5978 u68 68),Z1046,Z1046⟩,⟨Z2348,(R (R Z7357 u28 28) u104 104),Z2348,Z2348⟩,Z3517⟩,⟨⟨(R u71 Z330 71),(R (R Z5231 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),Z6164,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2608 u118 118),Z3805⟩,⟨⟨(R u76 Z588 76),(R Z5406 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6362 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u120 Z2852 120),Z4319⟩,⟨⟨(R Z779 u12 12),(R (R Z5562 u29 29) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1992 7),(R Z6686 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3119 u128 128),Z4956⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5123 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1089,(R Z6020 u68 68),Z1089,Z1089⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z7527 u28 28) u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3610⟩,⟨⟨(R u71 Z363 71),Z5288,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z6214 u104 104),Z1341,Z1341⟩,(R u99 Z2656 99),Z3863⟩,⟨⟨Z647,Z5446,Z647,Z647⟩,⟨(R u102 Z1750 102),(R Z6410 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u57 Z2946 57),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),Z5626,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2097 57),(R (R Z6802 u44 44) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3318,Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),Z6054,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2507,(R Z7596 u28 28),Z2507,Z2507⟩,Z3696⟩,⟨⟨Z436,(R (R (R Z5330 u29 29) u90 90) u93 93),Z436,Z436⟩,⟨(R Z1392 u95 95),Z6272,(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2695,Z4053⟩,⟨⟨Z687,Z5486,Z687,Z687⟩,⟨Z1834,Z6484,Z1834,Z1834⟩,(R u121 Z2962 121),(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨Z897,Z5764,Z897,Z897⟩,⟨Z2177,(R (R Z6878 u44 44) u68 68),Z2177,Z2177⟩,Z3382,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5208 u29 29) u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1165 71),Z6112,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2567,(R Z7756 u28 28),Z2567,Z2567⟩,Z3759⟩,⟨⟨(R Z514 u12 12),(R (R Z5354 u90 90) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6328,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R Z2745 u61 61),Z4195⟩,⟨⟨(R u7 Z720 7),(R (R Z5527 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1900 102),(R Z6562 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 (R u57 Z3030 57) 63),Z4929⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5858,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2295,Z7024,Z2295,Z2295⟩,Z3446,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5098 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R Z5986 u68 68),Z1056,Z1056⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7401 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3528⟩,⟨⟨Z334,Z5241,Z334,Z334⟩,⟨Z1235,Z6174,Z1235,Z1235⟩,Z2626,Z3817⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6384 u104 104),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u120 Z2858 120),(R (R Z4372 u29 29) u93 93)⟩,⟨⟨(R u76 Z795 76),(R (R Z5575 u29 29) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2018 71),(R Z6694 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3156 121) 126),Z4961⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5136 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u30 30),Z6030,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u63 Z2413 63),(R Z7561 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3619⟩,⟨⟨(R u1 Z392 1),Z5308,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1358 31),Z6226,(R u31 Z1358 31),(R u31 Z1358 31)⟩,Z2668,Z3873⟩,⟨⟨Z652,Z5452,Z652,Z652⟩,⟨(R u102 Z1756 102),(R Z6432 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z2950 121),(R (R Z4407 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2119 121),(R (R Z6814 u44 44) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3326,Z4986⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z6070,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2518 57),(R Z7649 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3712⟩,⟨⟨Z457,(R (R (R Z5335 u29 29) u90 90) u93 93),Z457,Z457⟩,⟨(R u76 Z1430 76),Z6284,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u120 Z2703 120),(R Z4124 u84 84)⟩,⟨⟨Z696,(R (R Z5509 u29 29) u93 93),Z696,Z696⟩,⟨(R u99 Z1846 99),(R Z6514 u104 104),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4913 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5777,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2187,Z6920,Z2187,Z2187⟩,Z3388,Z5031⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5213 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z6120,Z1182,Z1182⟩,⟨Z2579,(R (R Z7764 u28 28) u44 44),Z2579,Z2579⟩,Z3764⟩,⟨⟨(R u76 Z520 76),(R Z5374 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u31 Z1614 31),Z6338,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2767 u118 118),Z4213⟩,⟨⟨(R u71 Z733 71),(R (R Z5543 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1923,Z6622,Z1923,Z1923⟩,(R u57 Z3034 57),Z4935⟩,⟨⟨Z973,Z5942,Z973,Z973⟩,⟨Z2313,(R Z7178 u28 28),Z2313,Z2313⟩,Z3470,(R (R Z5073 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24589 ok24589)
