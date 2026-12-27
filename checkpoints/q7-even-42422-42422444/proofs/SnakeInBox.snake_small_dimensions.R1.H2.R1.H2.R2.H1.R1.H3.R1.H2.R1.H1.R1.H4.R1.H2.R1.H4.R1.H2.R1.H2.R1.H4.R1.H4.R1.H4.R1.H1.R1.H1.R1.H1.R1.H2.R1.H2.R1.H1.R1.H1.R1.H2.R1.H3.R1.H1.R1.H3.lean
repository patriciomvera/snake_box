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
private def s36233 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 108857557303328) (lf 90117)) (node (lf 55528894341157) (lf 1035913683048103964) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 954873078876897352) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 891813890416492552) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 109960827576452) (lf 3187075) (lf 891803991590617126) (lf 109960827576452)) (node (lf 130304007577765) (lf 1035944469373550632) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 1103475376321282056) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047094321) (lf 891789696731185164) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 909834882774548548) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 981879283478380588) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728659) (lf 1103478676869480486) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 8781388850795878055956) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 7114358795) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028256) (lf 126450951569460) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101304989) (lf 630578720528236552) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3539291) (lf 8560036937906308562980) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1116987273641295912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 954875277900152908) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 8781541966586139164680) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 86321394720901) (lf 85764591550471) (lf 101166478983210) (lf 86321394720901)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 1103490769752735756) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 9060565044) (lf 999913472794493008) (lf 1220629)) (node (lf 7010591510958326464662) (lf 981884780365135924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 1103490772168654896) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248821441) (lf 891813891221798932) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651824268) (lf 1008892084880736284) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1597507) (lf 954863183272247350) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 6051207670890045292552) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 936833390257373210) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 1044936279626416164) (lf 4630618117)) (node (lf 57727112241161) (lf 1008906378532012072) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 8486511196778003169364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032745) (lf 6272559594774731063308) (lf 8121032745) (lf 8121032745))) (node (node (lf 647215) (lf 94567060045864) (lf 936845485422542896) (lf 647215)) (node (lf 3288719401) (lf 7822239236948668891180) (lf 3288719401) (lf 3288719401)) (node (lf 16040845519) (lf 1103512760522489876) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 10671546515) (lf 981890277923356679) (lf 10671546515) (lf 10671546515)) (node (lf 12819259547) (lf 954873077803057204) (lf 12819259547) (lf 12819259547)) (node (lf 66526963769429) (lf 134702925807678) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 936830092259754004) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 981870486713958428) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1116992771199942710) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 909801896485847048) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424567) (lf 1044925280483049504) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3482023) (lf 7305703377987562766374) (lf 188423)) (node (lf 1417261) (lf 981894675969933352) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1117012562409242714) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 9060515880) (lf 936859785516154954) (lf 7600842271574581133446)) (node (lf 1466419) (lf 8043681230626878980140) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 134704133701664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466164312) (lf 101165002129428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 116557561495636) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 116554944118836) (lf 4362592303) (lf 4362592303)) (node (lf 122610379350219) (lf 134704133767248) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 7674584207470803320854) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 7822320292945868685340) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 8486484164185122619456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 7305658325498614562824) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162439) (lf 1044931877552914464) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 1044949469739221024) (lf 286731)) (node (lf 94569074278532) (lf 1116978477548781596) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 981894676641169480) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 1071957875511640072) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 3416479) (lf 936839987864404006) (lf 352267)) (node (lf 6936768500368374268044) (lf 119853479051304) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1103489669972656136) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 828752500785184780) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1812111379) (lf 105557411659787) (lf 999906875724726340) (lf 1812111379)) (node (lf 101717107957927) (lf 1008900881242652716) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 1103492970520854566) (lf 48933972369477) (lf 48933972369477)) (node (lf 1941693) (lf 7231871355800711905300) (lf 1941693) (lf 1941693))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421873) (lf 8265006136212335362102) (lf 106115691421873) (lf 106115691421873)) (node (lf 8265136760400524181660) (lf 6051198663690790535176) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260711) (lf 891795195497594902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3408225) (lf 7674611236765148987428) (lf 1597579)) (node (lf 127005338427555) (lf 112155286732840) (lf 127005338427555) (lf 127005338427555)) (node (lf 99135754527527676485877828) (lf 981896876067078220) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 57731273498697) (lf 8560226073697495678984) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293049477) (lf 85770967089180) (lf 936842186887659562) (lf 95118293049477)) (node (lf 7449600047) (lf 900814488306352172) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 1103512759985618956) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7453340366678639755276) (lf 2023651) (lf 2023651))) (node (node (lf 5704687637) (lf 136347495333899) (lf 8781695128555888640080) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 100062672109620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967005383) (lf 96764875702320) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 1044936278552674324) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 774704901304713244) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 981884781036519478) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 7231799291609604079624) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 747682206444732442) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 3539303) (lf 882795692824231972) (lf 10000343173)) (node (lf 57727649128457) (lf 1116992771199516712) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044949476249747592) (lf 1117009263874310228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16644907238) (lf 7231790286609372577804) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302673) (lf 100064618266664) (lf 1071953475720118320) (lf 1302673)) (node (lf 4362477613) (lf 819749697295401004) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 134702523662358) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 675621313871790100) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 105562176782400) (lf 2214780949) (lf 2214780949)) (node (lf 104466222563482) (lf 1035937872303685684) (lf 104466222563482) (lf 104466222563482)) (node (lf 8120901717) (lf 134703328460868) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 999880487445659668) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 85769020932124) (lf 6509830173) (lf 6509830173)) (node (lf 97926090784102505085681668) (lf 900825485704495168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 6125057697579801018376) (lf 140752589652176) (lf 140752589652176)) (node (lf 3350935) (lf 882796790993436704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3391859) (lf 855785095410728998) (lf 1237127)) (node (lf 26941055082509) (lf 109958276907048) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9150621011627589025888) (lf 42336231399437) (lf 42336231399437)) (node (lf 909391) (lf 828747003226963980) (lf 909391) (lf 909391))) (node (node (lf 3288473613) (lf 9060565032) (lf 1044949475108126800) (lf 3288473613)) (node (lf 1499315) (lf 9150485875051465343020) (lf 1499315) (lf 1499315)) (node (lf 1008921229187940496) (lf 134705744511008) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775456441) (lf 81369766297620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404368998033136959498) (lf 1117009264881107028) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 1008926169741606964) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 134705073340504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 747680007421476886) (lf 3195163) (lf 3195163))) (node (node (lf 12013854883) (lf 8486421093999130017820) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 1008911876761583680) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 8560036922513145774088) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 111063023042592) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 1044957166320730144) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 900814488306286632) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 9150593976835685220424) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 7453367386077380771848) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 3539325) (lf 1044926379995103270) (lf 1400971)) (node (lf 8707709974640019669132) (lf 123152013983784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 134699301928968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 747674509863337996) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 112155286732811) (lf 8781560015069509140550) (lf 12013707411)) (node (lf 135802505339063) (lf 1035922479141126188) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308436063486623812) (lf 1103512761730449446) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986733119) (lf 8191102047635353419796) (lf 7986733119) (lf 7986733119))) (node (node (lf 121506572230805) (lf 774704900767809564) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171377) (lf 900819987743703094) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338079) (lf 7010429355525432049672) (lf 6510338079) (lf 6510338079)) (node (lf 3424553) (lf 8781587010278994346006) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7674638258362913259556) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 6711312424) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 112157300392012) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274537) (lf 1071931485487562760) (lf 7047274537) (lf 7047274537))) (node (node (lf 6346382602072256233604) (lf 954848891969896476) (lf 1044936280431722544) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1008900880973856812) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 1103478675661520916) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 909804096448970764) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 1008906381149601846) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 954868679756480564) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 134702926594110) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1008906378800791606) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 693629111553441800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 792723697592205344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 999889283538681892) (lf 11074117765)) (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1008926170010091610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 666609716570521612) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433739) (lf 109955994943499) (lf 909834889216999492) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 7822284272944942678060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912858317001) (lf 134701180551200) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 954873081225707592) (lf 5972959255) (lf 5972959255)) (node (lf 1581245) (lf 981896874993221684) (lf 1581245) (lf 1581245)) (node (lf 8120901705) (lf 134703462678598) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 101165136347158) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 8043600157037493141532) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 918839884214009920) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 7674584199774221926408) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 999890383049900064) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 936849888703545382) (lf 2751602697)) (node (lf 1351106279510409228) (lf 1008918473160097832) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495239061920055308) (lf 136347495776356) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040902830) (lf 7674539165976971395084) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957257) (lf 94567060111404) (lf 1071984267011932264) (lf 5435957257)) (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 1103489671851704356) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 6493992585651732906004) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407060603027) (lf 119853881704459) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 1117012562409111604) (lf 106115691372719) (lf 106115691372719)) (node (lf 990912328639266970) (lf 5460866824533992112136) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1116998268758032448) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 828759097586614280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457353) (lf 127555697704992) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7305658340891777351716) (lf 1335429)) (node (lf 56628540153895) (lf 1008900880973791272) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 9150620998433449492552) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 8781532959386884407304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 828759099868315690) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 126450683117608) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 828759097855049740) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 9060515892) (lf 999907975236354118) (lf 14161207443)) (node (lf 105015642841239) (lf 1116987273641803820) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308436063486509076) (lf 1103509463463952426) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 7231916391796985692180) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 990878240020267148) (lf 900805692213231644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 918834386253217846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321435) (lf 666607517547266056) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 747682203089240090) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 855785095276511268) (lf 2483101701)) (node (lf 22542605918217) (lf 900819985864507432) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8265123246295321624660) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 5682263784414951669772) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 385041) (lf 85770967482396) (lf 7674737344151785357360) (lf 385041)) (node (lf 12819226791) (lf 1116987273641361452) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 936830094205911060) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 8560226075896518934540) (lf 991349) (lf 991349))) (node (node (lf 116558702747780) (lf 100062672109579) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644571321) (lf 1035933474257109044) (lf 16644571321) (lf 16644571321)) (node (lf 135254024700054) (lf 16443179096) (lf 135254024700054) (lf 135254024700054)) (node (lf 3547567) (lf 8560172037099036901396) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 864776894657495068) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1035927976699265078) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 792708304429383688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506485) (lf 909817289648668704) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 8781650068370359042084) (lf 13221798021)) (node (lf 11745468587) (lf 105560230330408) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 1035947767908565082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 6272568601973985820684) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695879) (lf 116553870016519) (lf 936857586492899398) (lf 1695879)) (node (lf 97318457409680) (lf 8486367059599694495788) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912724066449) (lf 12348989472) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023655) (lf 693635712381304852) (lf 2023655) (lf 2023655))) (node (node (lf 5972860937) (lf 1117002667811340360) (lf 5972860937) (lf 5972860937)) (node (lf 12953559197) (lf 112157300195380) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275530) (lf 134703731114058) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 82469277925398) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 7822284264148849655836) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965122) (lf 954868681233039424) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 126459072495778) (lf 8781388844198808289288) (lf 126459072495778) (lf 126459072495778)) (node (lf 3178821) (lf 882802288551657504) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1117004865827602472) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1103464381204840456) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 765688905285763084) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1008900883859898412) (lf 891820484265033796) (lf 9731940489)) (node (lf 1387172460461588500) (lf 8486457131592242069548) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916739) (lf 134701180977188) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7305649324896429572116) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 1117015861950873696) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 1117015860944044084) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 101165136805910) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 8486484144393913319452) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 8265060189303468556360) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 8560081958509419560968) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342667) (lf 936856480001851424) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 1044943972181000224) (lf 286725)) (node (lf 55528894275589) (lf 85769021325340) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 954873079279550536) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288199) (lf 936849886690279432) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 3219847) (lf 909818390100131878) (lf 1138699)) (node (lf 130304007577741) (lf 116555346772008) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1103478674856214536) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337872) (lf 909804095509102604) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 8560199085085080240196) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 8486484153190006341676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569923) (lf 134702523793446) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 6494001592850987663380) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 136348502524004) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441187619047604256) (lf 1117019159478976564) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 5534689829625983565832) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 882787996242837526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3277151) (lf 8781397866791225835556) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 100059182432296) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 9150539935839179931724) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 7674755336560062316552) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 85764591550475) (lf 1044936280029069354) (lf 95118293082253)) (node (lf 7449468971) (lf 136347495776296) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 1103492968776024076) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 29139004465171) (lf 7113965579) (lf 1044949469739286608) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 1008906378532012084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 1103492971191943216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303889002688) (lf 936849887495585812) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1302559) (lf 85768618180636) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 954863183674900534) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 6124994647185017716744) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 84668301180954) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3408231) (lf 1071957877390688292) (lf 2483200005)) (node (lf 26940786647049) (lf 100062269456424) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 9150593983432754987092) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047028777) (lf 6493920523659648335884) (lf 7047028777) (lf 7047028777))) (node (node (lf 81605370723245044590002182) (lf 94560953106443) (lf 8560226095687728234544) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 8043600165833586163756) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 134700240994326) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 6493929535256949604372) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 981890277923356683) (lf 12282159251) (lf 12282159251)) (node (lf 12819194011) (lf 981894675969933364) (lf 12819194011) (lf 12819194011)) (node (lf 6510288981) (lf 1103509464806129726) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 8191291198819703324692) (lf 3293449) (lf 3293449))) (node (node (lf 35736342749213) (lf 1008892084880834588) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505183301) (lf 8043681241621995257920) (lf 55530505183301) (lf 55530505183301)) (node (lf 140752589668572) (lf 936823494652723208) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 1071946878649925664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3506545) (lf 7674638259462424887334) (lf 319495)) (node (lf 26941055131685) (lf 1008916274136809512) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1035951066443448416) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 675616915825278988) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 6711214091) (lf 111063023157322) (lf 1187857)) (node (lf 3691421747) (lf 8265042159511796252716) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 7852458016) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 882786895388737556) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50029859676187) (lf 1035944471588290644) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362592287) (lf 1035944469373550644) (lf 4362592287) (lf 4362592287)) (node (lf 122610379350171) (lf 1103503968455868496) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 738672808166719510) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 900805694092541980) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965060) (lf 981890278997311552) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 13134604255219358924836) (lf 7674593206973476683784) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211591) (lf 104465953177632) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 122052099637280) (lf 548875)) (node (lf 11544076450) (lf 94561490010152) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874311) (lf 981894677043822664) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 855758701897170952) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 3441021) (lf 8560226090190170095654) (lf 614411)) (node (lf 8707709976289488486564) (lf 1035947767908483112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1103490769484300296) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317119488048) (lf 738667310608580620) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1812127763) (lf 109960223064116) (lf 1044942872669519940) (lf 1812127763)) (node (lf 101717107957911) (lf 8486511174787770613804) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369429) (lf 1103496269055787046) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 7305658332095684329492) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305586188) (lf 136348502524010) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691389105) (lf 864791190724673590) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3440993) (lf 765702102512386084) (lf 1335443)) (node (lf 127005875298467) (lf 116553870114856) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485861384) (lf 9150566957436944203852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273498665) (lf 8781587002582412951560) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112710479093893) (lf 85765396856843) (lf 882806693846089776) (lf 112710479093893)) (node (lf 11879702699) (lf 918828887084269612) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1103464382010146836) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7674728317161321299980) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 136348770959412) (lf 1044957166320730200) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1116992771199516724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005335) (lf 134701986283568) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 1071957876316946452) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 8486484158687564480566) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7305586267904576503816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 882806692369694746) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 909817290588504100) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 900825483422728232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044949476249731208) (lf 1035944469642133588) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249672) (lf 7305577262904345001996) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433745) (lf 105562176487464) (lf 8781695110963702595632) (lf 1433745)) (node (lf 4362477609) (lf 9150404810258172526636) (lf 4362477609) (lf 4362477609)) (node (lf 5436448785) (lf 1103496267982045206) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675913) (lf 1035933476472012864) (lf 1543675913) (lf 1543675913)) (node (lf 104466222497946) (lf 109958276907060) (lf 104466222497946) (lf 104466222497946)) (node (lf 66526963769417) (lf 1103509465208782916) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 1044916484390453268) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732817) (lf 1116978477548339228) (lf 35736342732817) (lf 35736342732817)) (node (lf 97926681079912863791333380) (lf 9150485886046581620800) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 909818389160312864) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3424627) (lf 882806693175001126) (lf 1368199)) (node (lf 1351106279510458404) (lf 1117002666804314152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 1117015860944126048) (lf 44535388872717) (lf 44535388872717)) (node (lf 909359) (lf 7231817308207136849932) (lf 909359) (lf 909359))) (node (node (lf 5435957261) (lf 136347495235591) (lf 127555697705048) (lf 5435957261)) (node (lf 12282388643) (lf 8265060173910305767468) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 1044916484389994516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10671595675) (lf 1008926169741606919) (lf 10671595675) (lf 10671595675)) (node (lf 12953575607) (lf 119853479051316) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867210) (lf 134705744511064) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 8781397859094644441110) (lf 3244315) (lf 3244315))) (node (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8781397851398063046664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 114361557975072) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1071984262045827104) (lf 1106053)) (node (lf 11544076420) (lf 918828887084204072) (lf 11544076420) (lf 11544076420)) (node (lf 57729259986953) (lf 109958277136456) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 7674728314962298044424) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 3359103) (lf 1071947978161979430) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1035951066443415592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 1103509461182251016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 828755799320117260) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 116557292929076) (lf 936857580050448454) (lf 14161191059)) (node (lf 101717107859607) (lf 94565114347564) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486623764) (lf 1103478677137915946) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7449862207) (lf 6494019607249497178132) (lf 7449862207) (lf 7449862207))) (node (node (lf 103914386137229) (lf 85765396955164) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 900819988146356278) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376087631) (lf 7231790284410349322248) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 999881586957287446) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3539297) (lf 792723700276658212) (lf 1089541)) (node (lf 1035927981531652230) (lf 126450682724392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 1117004865827799116) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032805) (lf 8560289124092278980616) (lf 8121032805) (lf 8121032805))) (node (node (lf 7526974222789667537028) (lf 954848888546885643) (lf 1071957878195994672) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 94564711301164) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 134702523645972) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 116558702747794) (lf 1008906378532012043) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 981890277923356724) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830104774) (lf 134703329247300) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 774704904525938716) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315920) (lf 6051225685288554807304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 101166075904032) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 1044925280483475492) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 1008911876090232872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 8486511200076538052698) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695883) (lf 109960491499560) (lf 936856486981271620) (lf 1695883)) (node (lf 106114751783085) (lf 8043645201829859950636) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 134701314785312) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7231817312605183361044) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972877321) (lf 109960223293512) (lf 5972877321) (lf 5972877321)) (node (lf 1548461) (lf 1008918473160097844) (lf 1548461) (lf 1548461)) (node (lf 1794139) (lf 1103509465343000646) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 882787994900365334) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 8264961085922410414108) (lf 53330676293649) (lf 53330676293649)) (node (lf 112713432342661) (lf 9150503900445091135552) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 738665111585325064) (lf 7181492323) (lf 7181492323)) (node (lf 3506497) (lf 1044926379994693664) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 101166210547750) (lf 4899282953)) (node (lf 97318390292645) (lf 112156897542184) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1117019159479009382) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 693631314334793740) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 94561490010123) (lf 8560172060188781084734) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8043735273822407524396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586579) (lf 1103490771363348516) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521933496) (lf 828752501322055700) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698127515) (lf 123154362826848) (lf 14698127515) (lf 14698127515)) (node (lf 106115691372703) (lf 123152013983796) (lf 106115691372703) (lf 106115691372703)) (node (lf 999919527894007962) (lf 5682227753418909384712) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 792716003695263766) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 9150620994035402981440) (lf 13490512067) (lf 13490512067)) (node (lf 108203214755541699262988326) (lf 7231916385199915925512) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490121) (lf 130854232637472) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 7674593222366639472676) (lf 1597573)) (node (lf 56628540137507) (lf 94564711235624) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745221) (lf 1117002666804592712) (lf 57730333745221) (lf 57730333745221)) (node (lf 8781695141208057757862) (lf 7674737322161552801800) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 7231916403891613597738) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 7114358824) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1103473177566429196) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 6711312395) (lf 1044943972181147718) (lf 12013756563)) (node (lf 100617327796375) (lf 864791188308672564) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 101166881873968) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014103650366) (lf 7674638249566820237332) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 990895282651873428) (lf 918820090991149084) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 9150503894947532996662) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025195727) (lf 8191020976244990836744) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 101165404782618) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 882806693040783396) (lf 4630585349)) (node (lf 57727112241189) (lf 918834384642424872) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 981901273710936148) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738601) (lf 666609712812425228) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 647185) (lf 85768618082315) (lf 891809489148756016) (lf 647185)) (node (lf 16040452263) (lf 7084369473998944649260) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1103496267847827476) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 999876089399148556) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 1237015) (lf 1237015)) (node (lf 12819341483) (lf 105560230330420) (lf 12819341483) (lf 12819341483)) (node (lf 135254830006422) (lf 134705745166440) (lf 135254830006422) (lf 135254830006422)) (node (lf 3383707) (lf 7674737328758622568468) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 900805692213329948) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 100062672486454) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 101164196823048) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 936838887815544864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 8781695104366632828964) (lf 7231862348606289805445)) (node (lf 11611234467) (lf 1116998268757737512) (lf 11611234467) (lf 11611234467)) (node (lf 927853687049044106) (lf 119853881786458) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 6493929530858903093260) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433759) (lf 116557292929064) (lf 108863999901766) (lf 1433759)) (node (lf 864788446912544912) (lf 864785693569187884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 16443179040) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 738671705165398036) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959241) (lf 981896874993221643) (lf 5972959241) (lf 5972959241)) (node (lf 12684992669) (lf 1117004865827602484) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 1103509465611436106) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1044917583901622294) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 8043645193033766928412) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 6272640657369000624136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 891809487940616224) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 7674728331454972461094) (lf 900799099506311300)) (node (lf 130303739125925) (lf 981901273039798312) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849541) (lf 134699301470216) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944145) (lf 792710503452639244) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456909) (lf 94567060504620) (lf 8191246189211708604484) (lf 11879456909)) (node (lf 1499191) (lf 954857686116761644) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1103509463061299236) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 7674584206371291693076) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1117015862219309152) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 126450683117620) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 7231754255613330292744) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 1044936278686892054) (lf 3522845) (lf 3522845))) (node (node (lf 55528357437477) (lf 9150566931048665137180) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 918844281857867848) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643239) (lf 8781442887394336833544) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 107758045659168) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 936859778536783904) (lf 548869)) (node (lf 88253503491431971867082756) (lf 1116978477548732444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 101164197281800) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 106507) (lf 3375485) (lf 8560199068592405823526) (lf 106507)) (node (lf 103915460010125) (lf 1117009263874179112) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 134702523547656) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522337840) (lf 936825693675978764) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 936845489248239752) (lf 100064618266676) (lf 936856480538820676) (lf 936845489248239752)) (node (lf 11437512780695877238806) (lf 981879283881033772) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569875) (lf 1103489671985922086) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 828753600833699860) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 136348770959460) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926222913568) (lf 136347495776308) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832803997) (lf 5682263782215928414216) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 8560172038198548529174) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3318163) (lf 828755800930730020) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 105557411659816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 8265123241897275113548) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274597) (lf 909801897425715208) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479126669) (lf 774704906874748956) (lf 882798991359115306) (lf 112710479126669)) (node (lf 4228243495) (lf 819749693805723692) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 1103496267310956556) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 101164465717260) (lf 2007251) (lf 2007251))) (node (node (lf 3557007381) (lf 9329000500) (lf 1071971067906162768) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 100062269456436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 936845487368699952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 101165002588180) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1035913683047612444) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 14967070879) (lf 6493929528659879837704) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 738675007189975066) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 855774095059959844) (lf 4630814725)) (node (lf 57727649128485) (lf 1035927976698888232) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 1035944469373681748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 828743704692031500) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 9060122664) (lf 999895880608448560) (lf 1187979)) (node (lf 35737416605737) (lf 8264961094718503436332) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 1103472078725873686) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 828744804740546580) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 981890281211904064) (lf 12282224791) (lf 12282224791)) (node (lf 12013887643) (lf 1008916274136809524) (lf 12013887643) (lf 12013887643)) (node (lf 66526426865737) (lf 1103490773510832196) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 8560226080294565445652) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 85768618278940) (lf 2214830097) (lf 2214830097)) (node (lf 55531042054213) (lf 900825485301841984) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564942032) (lf 74772696530952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3277119) (lf 792724797103849504) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3539313) (lf 792724799788285990) (lf 581639)) (node (lf 26941055131661) (lf 109957874253864) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 123152416669792) (lf 44535388921925) (lf 44535388921925)) (node (lf 909419) (lf 6051225687487578062860) (lf 909419) (lf 909419))) (node (node (lf 1140957193) (lf 9328951336) (lf 1044946176573243466) (lf 1140957193)) (node (lf 3557187619) (lf 900814490185564204) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 16442392608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 891794094777696276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50029725442067) (lf 116555346771979) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228309039) (lf 116555346772020) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 1103509466014089296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 6494001593950499291158) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 747672310840082440) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 107764488110112) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 127550328864800) (lf 286739)) (node (lf 94569074278532) (lf 819749693805658152) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 8560145008904202862600) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 3473789) (lf 8781587019075087368230) (lf 1155211)) (node (lf 8707655931444491223180) (lf 119853881704488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1103492968507588616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 828753600296828940) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 109960491499572) (lf 8560289157077627813956) (lf 10134659219)) (node (lf 105015777091751) (lf 1008900881645305900) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 134701315194918) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153055660864929980) (lf 7674593213570546450452) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86322065875085) (lf 136347495776267) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744825) (lf 9150449851752004452406) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338139) (lf 6493920521460625080328) (lf 6510338139) (lf 6510338139)) (node (lf 3326247) (lf 7674755344256643710998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3473761) (lf 828759099465662500) (lf 1597587)) (node (lf 819750800901554310) (lf 119852807651368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614661) (lf 1008918473428697164) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032807) (lf 999873890375893000) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552835717) (lf 864776894657298443) (lf 891813893100847152) (lf 112711552835717)) (node (lf 11879702695) (lf 954857684640104492) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103472078591655956) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 882782498684698636) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 918834384642424843) (lf 1071984262045827160) (lf 117108525670547)) (node (lf 136902151184567) (lf 900825483422728244) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161600663) (lf 1103509463866605616) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 855765298966937620) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 981884781439172662) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 675614716802023432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 8560172040397571784730) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 936838888352776228) (lf 13221568645)) (node (lf 10920940888539839889416) (lf 918839882200645672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 136355080093896) (lf 7453151215494289850380) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 109955994943495) (lf 104465953390654) (lf 1695889)) (node (lf 3288670225) (lf 7379562415175108132908) (lf 3288670225) (lf 3288670225)) (node (lf 6510223433) (lf 1103509462121775126) (lf 6510223433) (lf 6510223433)) (node (lf 974951) (lf 6051225691885624573972) (lf 974951) (lf 974951))) (node (node (lf 5972877333) (lf 105560230330379) (lf 5972877333) (lf 5972877333)) (node (lf 103366039781530) (lf 1117002666804314164) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510288969) (lf 1103512763743715396) (lf 6510288969) (lf 6510288969)) (node (lf 3260685) (lf 1071938082557329428) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 7527091322972686172188) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 8043699256020504772672) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 936839987327189024) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3473779) (lf 891813892429758502) (lf 1630343)) (node (lf 1351106279510458380) (lf 954875276826345512) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104460) (lf 126450951569508) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960551) (lf 7305604284502109274124) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731785) (lf 136348502523944) (lf 130854232637528) (lf 2214731785)) (node (lf 12282388627) (lf 918828888695078956) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 6125057704176870785044) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194837147) (lf 1008926169741606923) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575599) (lf 1035947767908483124) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253867162) (lf 134706147213400) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 7231916392896497319958) (lf 3277083) (lf 3277083))) (node (node (lf 12013887651) (lf 8043735265026314502172) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 1035933474257403968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 7674611221371986198536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 12348751904) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 6494001601647080685604) (lf 1138821)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1117002666804543560) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 882780299661443080) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3383707) (lf 8560289140584953397286) (lf 1155085)) (node (lf 1433647) (lf 123152416636968) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1103512759717183496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 123154362794036) (lf 8191291226307494019142) (lf 10403111059)) (node (lf 135802102669479) (lf 1116987273641754668) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974708232082422267924) (lf 1103489672254357546) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 7674611227969055965204) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572181645) (lf 819740897712603164) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118384) (lf 9150485880549023481910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376087583) (lf 7305577260705321746440) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 1044917583902081046) (lf 3522857) (lf 3522857)))) (node (node (node (lf 872488965) (lf 3375461) (lf 8560081973902582349860) (lf 872488965)) (node (lf 8486322024707295297670) (lf 7113965608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 9150621000632472748108) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258185) (lf 8781695088973470040072) (lf 7047258185) (lf 7047258185))) (node (node (lf 7527046280383705464964) (lf 981870486713761803) (lf 7674728336952530599984) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1035922479140732972) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1103489670777962516) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 8781559983183671934988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116558232961156) (lf 100064618643510) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 1008911876090232884) (lf 16644513974) (lf 16644513974)) (node (lf 122059885166742) (lf 134703463465030) (lf 122059885166742) (lf 122059885166742)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023))) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1008906379203444790) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315872) (lf 738665108095631368) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 855774093314916384) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 1071946878650351652) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 105559827677224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 1008926170412744794) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 8559955859918876213260) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302663) (lf 112155286634503) (lf 107764488273988) (lf 1302663)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 96764875374624) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 7305604288900155785236) (lf 2040055) (lf 2040055))) (node (node (lf 2214764553) (lf 109960223342664) (lf 2214764553) (lf 2214764553)) (node (lf 1548445) (lf 112156897542196) (lf 1548445) (lf 1548445)) (node (lf 52232909905995) (lf 1103512763877933126) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 891795194289324054) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 819740900799725596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111478853765) (lf 8043735284817523802176) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 8191093033839028895752) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 1071947978161569824) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 999900283486847014) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1035940071326973992) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 1103458883646619656) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040706222) (lf 738667307118886924) (lf 16040706222) (lf 16040706222))) (node (node (lf 5436088337) (lf 864785695515344940) (lf 936853182003937342) (lf 5436088337)) (node (lf 1387172460461703188) (lf 8265096202707324796972) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1745107) (lf 1103492970386636836) (lf 1745107) (lf 1745107)) (node (lf 1153058410180968632) (lf 7010501419716539875348) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111123) (lf 123154631262304) (lf 14698111123) (lf 14698111123)) (node (lf 12819292335) (lf 1035951066443415604) (lf 12819292335) (lf 12819292335)) (node (lf 15101305051) (lf 630578716770140168) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 855785094336987158) (lf 3440925) (lf 3440925))) (node (node (lf 55528088969251) (lf 9150539909450900865052) (lf 55528088969251) (lf 55528088969251)) (node (lf 13893181639) (lf 1116998268758081600) (lf 13893181639) (lf 13893181639)) (node (lf 108203214782563847118569510) (lf 7674638242969750470664) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195211) (lf 1044939574134423584) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 747687704002871332) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1035922479140667432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8043735291414593568844) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076843046387410583718) (lf 891787498916200456) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 7674638261661448142890) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 136347495727144) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1103478675124649996) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 792710506137124876) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 126452897726516) (lf 8560226109981379395658) (lf 14161240211)) (node (lf 105015642742935) (lf 900819985864507444) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 134702523875376) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 792714904183635988) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282651873420) (lf 954848888546983964) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 8043735279319965663286) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195679) (lf 8559955857719852957704) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 882790193923620890) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 101166076330020) (lf 1409392645)) (node (lf 26940786663433) (lf 954863182198259752) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9150566961834990714964) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731139051561) (lf 6051198665889813790732) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 85769020735499) (lf 8191246178216592326704) (lf 385035)) (node (lf 16040583343) (lf 7379517379178834346028) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 134700107235348) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 675621310113693716) (lf 958549) (lf 958549))) (node (node (lf 3691241495) (lf 900825487650652224) (lf 3691241495) (lf 3691241495)) (node (lf 12819341467) (lf 1116998268757737524) (lf 12819341467) (lf 12819341467)) (node (lf 1108007568218308758) (lf 1103490773108179006) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178761) (lf 891794095985967124) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 918820090991247388) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 1116992771199893558) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345490641) (lf 882780298318970888) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 90165859352608) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3441009) (lf 828755801064947750) (lf 1105927)) (node (lf 11745452195) (lf 918844280247222312) (lf 11745452195) (lf 11745452195)) (node (lf 981897982156300426) (lf 1117012562409193562) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 7231799293808627335180) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 116553870016523) (lf 1044943977549987910) (lf 1695903)) (node (lf 105564995960976) (lf 9150449846254446313516) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 134703462531104) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023607) (lf 747678904554356756) (lf 2023607) (lf 2023607))) (node (node (lf 1261056276323024916) (lf 112157300195339) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1564735) (lf 981901273039798324) (lf 1564735) (lf 1564735)) (node (lf 1558297154224209946) (lf 1103512764146368586) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 6493992586751244533782) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 864776897073512476) (lf 2886000675) (lf 2886000675)) (node (lf 918844288368394372) (lf 8265123235300205346880) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13134604255219359170628) (lf 6494001586253917896712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227973) (lf 936845484885409824) (lf 3227973) (lf 3227973)))) (node (node (node (lf 109960357789828) (lf 3506553) (lf 882796792335859750) (lf 109960357789828)) (node (lf 130303739125901) (lf 1008922871206674472) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1103472077786349576) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 101164465258508) (lf 7449944113) (lf 7449944113))) (node (node (lf 14026940557) (lf 94565113888779) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 1103512761596231716) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 738671708655091732) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 126452897726564) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 7114358836) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 7305793441184017317910) (lf 3277089) (lf 3277089))) (node (node (lf 29139809902597) (lf 1008892085149630492) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726957799) (lf 855785093397463048) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391821) (lf 1044942872669356064) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 114355115524128) (lf 155659)) (node (lf 88255274378863047984037892) (lf 9150620974244193681436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 8265123239698251857992) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 1044936277747367944) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 3391869) (lf 8781559997477323096102) (lf 221195)) (node (lf 130303739076749) (lf 1008926169741606952) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1103486371437723656) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522141232) (lf 76971719786508) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1204243) (lf 105557411659783) (lf 8560226106682844512324) (lf 1204243)) (node (lf 11437512784544503480342) (lf 9150566939844758159404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 1103490771497566246) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 7010510426915794632724) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635340) (lf 126450951569419) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421881) (lf 8043645207327418089526) (lf 106115691421881) (lf 106115691421881)) (node (lf 14832738461) (lf 666607513789169672) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3375457) (lf 7231889378995314442276) (lf 1335435)) (node (lf 100617059360931) (lf 109955995041832) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 981896875664425036) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 936823495189987336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 774704900767711243) (lf 8781559999676346351658) (lf 112711552868493)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 1103509461450686476) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1044936278015803404) (lf 2007219) (lf 2007219))) (node (node (lf 5704491029) (lf 136348502523956) (lf 8560289163674697580624) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 1035927976698888244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 1103496269726875696) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3187075) (lf 999900282278887444) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 1116978477548240924) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8265123229802647207990) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708908190) (lf 828744803935240200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 828753601236353050) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 57727112224777) (lf 100062672109608) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 116555346903124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136355080093896) (lf 7010429357724455305228) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 3489988619) (lf 1044931877553242160) (lf 1187975)) (node (lf 3288703017) (lf 819749696892747820) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1103473178237517846) (lf 5436448841) (lf 5436448841)) (node (lf 991351) (lf 7305586274501646270484) (lf 991351) (lf 991351))) (node (node (lf 819742003734659206) (lf 1008911876090232843) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466222563498) (lf 109957874253876) (lf 104466222563498) (lf 104466222563498)) (node (lf 5973385289) (lf 1103496271069052996) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 8781587009179482718228) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 1035913683047710748) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 8486403099391829803072) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668560) (lf 1044909887320227848) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309887) (lf 101166210138144) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3359091) (lf 8560081975002093977638) (lf 1122439)) (node (lf 24741897609229) (lf 1035937872303685672) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1117015860944076896) (lf 44535388921869) (lf 44535388921869)) (node (lf 909415) (lf 6125012663782550487052) (lf 909415) (lf 909415))) (node (node (lf 2214731789) (lf 126452897726504) (lf 114361558040656) (lf 2214731789)) (node (lf 3557187603) (lf 900814490588217388) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 134705073340448) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988130267224) (lf 936830091722489876) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179079) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309023) (lf 1117009263874179124) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066907) (lf 1103512764549021776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 828753600967917590) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 918820092602056732) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1008911876358930496) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029942616135) (lf 8191102041038283653128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 108863999754272) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 130849266401312) (lf 548899)) (node (lf 11074289796) (lf 864785690750451752) (lf 11074289796) (lf 11074289796)) (node (lf 57730333745223) (lf 1008916274405441608) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 7305793433487435923464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 3506557) (lf 999890383050309670) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1117012562409111592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 1103496267042521096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 7453232280287582666764) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 112155286732807) (lf 8560199086184591867974) (lf 10403094675)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 1103509463195516966) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986864191) (lf 747678907909849108) (lf 7986864191) (lf 7986864191))) (node (node (lf 103914386186389) (lf 136348770959466) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197744817) (lf 8265042165009354391606) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338127) (lf 828743704423596040) (lf 6510338127) (lf 6510338127)) (node (lf 3408169) (lf 936831191771381782) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3490145) (lf 7231916400593078714404) (lf 1597603)) (node (lf 1035923583015338118) (lf 123151745187880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 9150593979034708475980) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 1044909887320686600) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552966797) (lf 918820090991050763) (lf 101166881636400) (lf 112711552966797)) (node (lf 12819243183) (lf 981879282806980652) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1103473178103300116) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670533) (lf 954863185621057590) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 918839882200645684) (lf 12886417590) (lf 12886417590)) (node (lf 16577716423) (lf 1103512762401538096) (lf 16577716423) (lf 16577716423)) (node (lf 3318163) (lf 8560145015501272629268) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 8043555121041219354652) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150566945342316298294) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 8559964864919107715080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 747687700647411744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 954868679756480552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 58829979623499) (lf 1117009263874359380) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644907208) (lf 7674512144379207122956) (lf 16644907208) (lf 16644907208))) (node (node (lf 1302667) (lf 109960223064104) (lf 891820490707484740) (lf 1302667)) (node (lf 4362477585) (lf 7527136367765052981292) (lf 4362477585) (lf 4362477585)) (node (lf 101553310987325458780586000) (lf 1103509462390210586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974903) (lf 6125012668180596998164) (lf 974903) (lf 974903))) (node (node (lf 2214780937) (lf 1116998269764829248) (lf 2214780937) (lf 2214780937)) (node (lf 104465551409306) (lf 954875276826345524) (lf 104465551409306) (lf 104465551409306)) (node (lf 8120967257) (lf 1103496271203270726) (lf 8120967257) (lf 8120967257)) (node (lf 3293453) (lf 747680004065984534) (lf 3293453) (lf 3293453))) (node (node (lf 4362346513) (lf 7822239228152575868956) (lf 4362346513) (lf 4362346513)) (node (lf 117111747289283) (lf 918839883811356736) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 828752500516749320) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 91265370996768) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3506547) (lf 909828290939273254) (lf 1122313)) (node (lf 1351104630041640972) (lf 981896874993221672) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495237412451287052) (lf 1117019159478976612) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040902862) (lf 7453178237092054122508) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473609) (lf 136348770959400) (lf 1044957171689521246) (lf 3288473609)) (node (lf 1466531) (lf 918828889097732140) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 134702523777060) (lf 5704933395) (lf 5704933395)) (node (lf 9445854497302812360888) (lf 6272631656766815633428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361555) (lf 119853479051275) (lf 10537361555) (lf 10537361555)) (node (lf 12953575583) (lf 119853881704500) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 1103512766159634536) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 7305703369191469744150) (lf 3326235) (lf 3326235))) (node (node (lf 15235113123) (lf 954848889621086236) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 105560230625344) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798918) (lf 765686709349597192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424585) (lf 122058139484192) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 828753601907441700) (lf 1204357)) (node (lf 56627600613411) (lf 981879282806915112) (lf 56627600613411) (lf 56627600613411)) (node (lf 57729796874309) (lf 1035937872572366920) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394310) (lf 8560172030501967134728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 42334217805837) (lf 3408255) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1103463281961631756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 765688908372852748) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 123154631229492) (lf 8560226107782356140102) (lf 12013723795)) (node (lf 105015642841255) (lf 9150620983040286703660) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308434414017740820) (lf 1103490771766001706) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 828759098391920660) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 846763051944411276) (lf 864776894657396764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 8265060179407863906358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12913153249393756454942) (lf 7674512142180183867400) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 738675003700281370) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 8781442902787499622436) (lf 1409359877)) (node (lf 26940786663461) (lf 136347495333928) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 1117004865827848268) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258153) (lf 5534689831825006821388) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046286980976582794) (lf 1008892084880637963) (lf 882802289893998640) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 94565113954348) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 1103490770289606676) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 936825694213242892) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 1035927978913873974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 105559827677236) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254830104726) (lf 134704134553680) (lf 135254830104726) (lf 135254830104726)) (node (lf 3514795) (lf 882786896731209748) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 819740897712701468) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 747672307484590088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 882795691481792544) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8560289139485441769508) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 1035933474257109032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410282221763) (lf 9150593986731289870426) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 8781316788803793485836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433735) (lf 112155286634507) (lf 999906881764573252) (lf 1433735)) (node (lf 105564995961004) (lf 864785693166534700) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556937) (lf 134701985955872) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 7674539170375017906196) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972959253) (lf 109958276907019) (lf 5972959253) (lf 5972959253)) (node (lf 12953559213) (lf 1035940071326974004) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1103496271471706186) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 936831191234117654) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 9150404801462079504412) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 954868680830386240) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8560027915313891016712) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 101166881308704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3424633) (lf 1044936279760633894) (lf 79174032212100)) (node (lf 130304007577771) (lf 112157300195368) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323595) (lf 1103463281693196296) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407076245678) (lf 747674506507845644) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 1008900883591462956) (lf 7674737355146901635140) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 954857685714108460) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698586323) (lf 1103496268921569316) (lf 14698586323) (lf 14698586323)) (node (lf 3113076) (lf 7231862348601457147924) (lf 3113076) (lf 3113076))) (node (node (lf 8043492070650799079562) (lf 123152416636939) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 123152416636980) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 6051162634893771505672) (lf 14832853205) (lf 14832853205)) (node (lf 3473693) (lf 936849887629803542) (lf 3473693) (lf 3473693))) (node (node (lf 55528894275619) (lf 981870487385358364) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794375) (lf 7822338331533634011208) (lf 15503794375) (lf 15503794375)) (node (lf 131407277777123) (lf 792708307113869320) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 891820483057057824) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 8191102056431446442020) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 94565113888808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 8265096220299510841420) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8560181037701221892104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098442) (lf 3539327) (lf 792726998811541546) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 126450951569448) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 134702523580428) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 882806691430170636) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7748434236364146507923) (lf 126453166161972) (lf 8781695125257353756746) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 954863182198259764) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 1103489672657010736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018049) (lf 855785094202769428) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414155484147122316) (lf 981870486713860124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 8265096208204882935862) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321423) (lf 675614713043927048) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 891797393312579610) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 999900283352629284) (lf 2483134469)) (node (lf 57727649128487) (lf 981884780365135912) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1008922871475208276) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032777) (lf 6124985642184786214924) (lf 8121032777) (lf 8121032777))) (node (node (lf 385031) (lf 1116978478555529244) (lf 8781560002974881234992) (lf 385031)) (node (lf 1450033) (lf 7527091331768779194412) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1103509461987557396) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 6051207677487115059220) (lf 958517) (lf 958517))) (node (node (lf 10256632915856606773254) (lf 918839882200645643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819259563) (lf 918844280247222324) (lf 12819259563) (lf 12819259563)) (node (lf 53332287332425) (lf 1103496270666399806) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 7674755343157132083220) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 954848888547082268) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150531) (lf 9150620988537844842550) (lf 55530505150531) (lf 55530505150531)) (node (lf 1153045214564942032) (lf 891787497707929608) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408183) (lf 999889283538255904) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3457393) (lf 828759099599880230) (lf 73735)) (node (lf 783720904639398026) (lf 954873077803057192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981896882577490058) (lf 9150621008329054142554) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906472108) (lf 7453160222693544607756) (lf 15906472108) (lf 15906472108))) (node (node (lf 1695919) (lf 123154362794024) (lf 1071965575314260038) (lf 1695919)) (node (lf 105564995944592) (lf 7822320301741961707564) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 134703730999328) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 792714901499150356) (lf 2039929) (lf 2039929))) (node (node (lf 1261056276323008520) (lf 1008922873824018516) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4362592311) (lf 1008922871206674484) (lf 4362592311) (lf 4362592311)) (node (lf 1558295504352788506) (lf 114357061746768) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 828752501456273430) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 981890278594658368) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13134604255219359170596) (lf 828753600028393480) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342661) (lf 96762929217568) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960827576454) (lf 3539321) (lf 7453376409769309945894) (lf 109960827576454)) (node (lf 97318390243469) (lf 116554944118824) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1103473177297993736) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 882782497342226444) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879456905) (lf 94567328989228) (lf 8781541999571487998020) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 8265123224305089069100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728707) (lf 1103475378334548006) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 8191093040436098662420) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 126450683117579) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 136347495727156) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 7674476113383164837896) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 7453367393773962166294) (lf 3178789) (lf 3178789))) (node (node (lf 55528894308389) (lf 9150593952646429409308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 882806691161735176) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457357) (lf 936857579513495584) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p36233 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1608184b101c14a0e08184b301c11cc6398809c8103013404052818fc21cf2432c86524ff1f5c3ea83848f171e2c06151f7853e47da93ec10324f51fd644187f4a4f7024415580e088bb024c22e475380be030c3a988810e7a01d40018212a4f303ec93b44618126118293bc06b055a0382931c2bb24c549d606680df05b121364268889112e1c52328c65122a149ce01a809ca4e3033416e479b8e821e6a936c49b00be0e9c936526f80be49b620683ea8eaf1d5c061526b856e19d23abc7570e8201d23aec75d018549a606480db05b11cb602f872ca4cf1d4c06142138426087a434c88910d21a7a932c0dd01b619d2931c6130cf11e2e3c582228f8b215c3e252618192036c16e520d8022030c90687288f3b20943ce47dd90e21f7292fc1e1051d497608691fa8fd71f243f5525b87160b72398c73101854966028827903c208223aac7550185495e9258384a4ab0e2c195525383be485a928c7410e9547ce03591f284a7022412952418d724902927c055041d484e02a9212a46f019c91b480990121f243a8474f8f3a20943a7524d855a0b72925c8770f9d27ce4f98b65024e27224f9c125025227ca924c2ad0459491e37192458dee21d44448886a4871edc3c9c8610f251b9635c84ed0a921b9239bc737102547ce15691f2a4831b1c371523f8056005c10748199112206291ec6610c3148ee21984e2a4730b2c1bf487790f221da3adc75b01852036444880ca46f03fc03b5235896a19d2919c4c10ce948c625a80e0a45f0af433a51fb80d206f48fd522d811219943348255018648343cc479791021e5a54fc665153d1e1e43887868e8321c43a0521b80c2486a3a4c8830e91454634f86f722a2219a911c8850e31487689c8834a433220c3cc478ba43a1e1a3c1c06324451cc63a988810e8d1cbe3f580c30e621d72393c7830f161c9c397873d0fd248623f2c75701851cb606187530eae1c9c396873d0fca486690c8074a4570e8c914c0c307d61d5c913c8710fc948963c588250fd1488e0ee821ea443012c8ba521f81320b443a487a991061ea203bc04900ed1d7e438875ea43b21c43ab521b81861d5c396875f027d1ebe39787aea43300141f5420d83be083290bc2b900d60c34116476d90ae1db2903d2070f054856028921383be083a908c8810f051da644187688fc322043f0520f81861da4906c8830ea9482e07c8076a41304340a3520791021cf2902c4350a65461e0499186a4071cbc3c55201808e01da8ffc89723fb222442651fb861e051a8fcc0fb05b1084e3c580c30e5e1d6a105c20b0032084a8fbc1dd04391e9e16880c30f4e22043a951f580d60ae48f9c1df045901f6033807ca3e301ac15c81df045d217e34287358e6a217a03cc04d00f147be4428716a3db0f9429c513f8d8e44fa3e1c6c307a2160c28f47398e721f0a8f5c6c30de147a60f481eb0d69479e1ac91ba91271b0432286ec8dcb144c40986e50e6f1cdc43e473b90e61cec44986c70e31479643a87b391121eca8e9c6f70b6e474c443488591261cec407c8850ded1cce40787331117222c37b51e38dae1b0438f832d0de147863e98380a3bf4624018420d80a208328eec73b1126476e3678718a3b307441c047bd912a1ef28ebc5b323ab20348e9c88910511ed63da83810e661f3a8e8c2f523171bdc8c587b4a2b71ae48ad51cf8d721b92435c86b0d3d473643c880e8ecf1cdc3b351cb80aa08328e4c80b102f225440b51c78e661f0418151c586920d2c177825ea38746fc35a51c190f21ed28dfc02b005a17628ddc587237546f60f782b704bd46ee052819ca3730d6438641cf859e073c1c251b78566097a279c4ed09e61c961e480110fb22204392482b8e2a1a0c449889510b113a62d9887710f220aa26fc4df019a13a28dac6cf06be0c028d9c017005a0f6a8d8cead04d242da8d7c1e303c20d328d6c349069a02440f082b504bd047e2988529023d46ae03380ff00ed14ee1d8853aa353024c25b83b108c1469e0868130a34b17e435a51a3a346389c2058e1c8deb1c7437a51a3a32e38a42078e1aa34304c4015820ea33f0d4c1a6519d819203342d3519b8daa1bca8ccc3570e19465e21084091c3d465603686d907f91d8642b8760a3270ff4301c5f90c061ad28c8c0d301b200c28c7c6bb0bc6463637b8839231721e4445518983c6079435a5187897211828c2c6d50dd9460e26080e0a30315fc249517f8d521abc29b517d8da61bca8bdc58d0b6d45e60338076a2ef15fc24b517580ce10fc03d51738cba1c328b8c4b309cd45be03380ff00f545b6033843d00f545ae15886768a77024c25b84588a6b14ec3558534a2d316f42dd870ca2cf12cc27380c90b4d459629b85350db2458e258806d085a0ea41fe51618966169a8afc067096210d41fe407980ce040421d8078a2bb1bdc1bf888711121f328adc6cb0a9e1b928acc65d0d4a455e2c3835b0e1945562c3870ca2a71bdc40b9151912a22128a7c44f0cb1453635c86e30bbe21d441bc889106d452e13591498dee1e8c430888ca28f1a948a2c65d0afe1c328a1c44f0abd450626a84dd01c144fe371913d8e2e44ee4399139912a224a08ec11d02ed44de35c86cb0dc913ee27c84fb006144d6164868aa267079c1598234a2630b24135424b8432092a370c6b90dc144be26384cd185d) (ReplayFast.packedGroup 6 0x177434c8510a6d713dc2924659901e210432c43258dba0c929b4c4f50a454d9e39085be86070d7c181536590da212c32d53638afa4d8627a8520a6bf199432c53578af64d5a9aec779110d4d6e42087faa6b320a42d9535782e615b29aac58d0ab94d4e40d9351a39a144a9a7c6c7239d4d360e885b8a69704bc2925349898616ca9a3c173268b13f42b6534386a61c32925d24b07014d06164826ca67f04ac0c4533d909621b299dd2450dc14ce60f0825e930f261c99a897ea66f022c0429330a66b022c044932aa66749148e75331899211b2997c087010a4cb60e68186a657173c32d532989da157a993c7ff0eed4c9603187e9244e480c3f28009043d4c8e046819ca6431c24385848ca63f15e42b848678be2211c433531d80a602ca8bbc45d08c20eac8bb531b8e921f8a74dc0f101ca03bc74d531984924c5e1d38413262b0fac989d28100e94c460c08098a61f0a6c1be8368a61b00ec0778249083e01d2985c581034142de2038411216d3abe75a85ed1d5d4c2602380b2a60f168c27e856aa60b197424a45678ace04722e3c0cd019619d22e0c5c70dfa1702981c0ff22db01348b65301836e051a97fc4fd0aea16642b552fd81d60104235809ca5f7040c16c460f807201d2304c6090c1e1ad297cc5d90d694bde2c2870c87670ed41d986b4a5eb481c10f52f3855e0e2c97452f189620ff2977c1350b0a0672976c4f50a3d4bae903821ca44b489411052e982060b72973c42f07f94b9624f87d6a5c701a40de80e0a5c300ac09852df87221c3296ec27f04154b6e0df8146a5b347ec96bc01722f14b2e1bc835525954b5608184e2a5a7037c27052d18aa605a2967c5830e194b361bc92cb85d20d32964c36f01c14b1e15781c12505460e0e09182a58b13d43e152c38b62133a960c3a307d121e60338878a57f0eb41ef5183857a460a912d22507dd4af60ab8eb0a2eb04048ba52bb887a01f295cc5830a414ade0809178a56b00bc10752b385e61ecc3e6837e850f12c42704285850e0a14386438d871a1c32958c02f07b94abe00283e8a55b1e343f583eca5570af433b4329835a042c19452a980420822953c07523ef481c8fb52a587520ff2943c21d05f60cba942c3a307d549ce0de87a2851b1f5437b4289851a1c24144526fa31a1782933c0fd090e02d290fc3a907bd480601582108f371e6c03a51a38dee46863ea8380875b0ebc1d686b4a3370af41bc5197910a1c528c9c261041546160249178912b221c3c5c82f0b651d86074803f04d21e2a09fc7890ec204fa3afc6dd06450ca63af813e86430c843568328912348941f5478b810a487a398c0850e61084e031821289e7018c3c544f189e213ca447c06d23251c9e0328726911b1b048cd48898c46468a441c05523412206036928690f303fc900487180da4a12437c49d24dd21ae042927290c3108c8cb407580be01d22f0c6bb0bc10876031821c813b021404e4255811209520b3c08702cd05a6043816887db01941f643eb80ca0faa04cc08501310fa603283e887e301941f843ef80ca0fba110c063044108960318224843f018c10f422380c6088a09fc061027d114604584508137021404d409f810a027a17bc6bf05ed0bd635f82f485f31afc17c45158d7a145228cc6bd0a31145e35e85168a271af428942f38d7e0bca12bc08904ad1b8e35c86e28dcf1ae437345118d7a14422f1c6bb0bc5177635d85dc8bbf1aec2ef48578d82461203bc06900ed214643c886a908b21e442247ef90f21fba3e0c8790f811e4643c87908ecb21e43b2483990f220e2418c88910dd1ff644487fc8ee722243b9401190e200423ebc88124cd1f563eb87d48f771f5c3dd47a58fae1e923cac7d70f291dee3eb877a905f20c4417481f9062207a409c8311025200641888008fe720c43f9477990621de2425c86110a1211e43088468fff21843ff47f190c21fc241dc86110751cae44a872a9083225442547df912a21023e4c7c90fbd208e42b88228efb215c3be472991061ca23edc8830fb51e0644187808def224437b4887911e1bda437c8870ded21b644686f68d3f21bc34f486790da1a7a395c8670d3d004639580108e531ca400851f780c647da924c06b24914a8e3698892a3d71b548f551bd812246f28dbc091236d1bd636086f4a2fb1b048be44598126116205ac08d016908b6035822c88b7024c22d445f8126117a11ac06b046908c60358230845f01ac117423380d608ca12fc09104bd1bb636086ec8a431b0c29043fd80da0ff20a3c069028d01fe033807e8167023405940b1811a02c205bc08d016d149e36185268a471b0c291451f8d86147a292c6c30a4901ee033807a8ddf1b0437746f38d821bca378c6c10de10476047811c82ef023c0bb516f809645ba910c101244144ce0359132a413462410847a380d248220ccc8610f45065e0cc870b032d4a8632e828a8f530a6c079837d05a11e663d48798a53f169c412c4fd0ae11f1e41287c6873b1bf43858396872b0e7437f83948ff31f243fc529d810a03a4134803f01314a6e148929981f60b7294bc02d07c14a560ff914c8eb30fdc29c40c381861d6442b88230b2d498e25f9262a357012c8d552938d9e4542948c2b70cf14a3e033804b00f54a3625e8620a5171d64061520b808e019c9055289886214ca943c43700f5)) (q (ReplayFast.packedGroup 6 0x1a403394f71b46056476054f780d6019c0a9814d1b1553d6036806912c713d429c492f92c6086449754f38a7213f42d350c5a5d24312a78d31301b2035403680690b4e1b5427e8538a9d753ac03480671b4f38140a88da6a9db3b14a768d8f00d2019ca77c1491b4d53b60348ec529d7019c6dd4ec5a9d6053c0aa8ec4a9d73b840a58f50827f04fc11254e9803e004c09a54e78d9a539a9d1d3a3104d1e2e3c58718a9cf16cc41394e5a272538e33387148f171e2c44e54e186be476ca6fc37f29bb1f5444f54db846e37e29d5c35b275553663d982f4a9af035c06382dca9ab0d441cd54d383f207fc47d54d18af61c32a67d01b04823742a66c23d047240b2a65c00f07e1532611c8e28a98f004c010820ea6b352049ac54c581b2031c27354c3a2f20064116530f83524c3aa60c29904251c9e393821ea97f1abc35981f0a97b046c088819aa9770ba4a5cc353069152de1d1840307d152d60ec87f7854e087a3a0c0e5094a155c1d2846908a21fdc3fc87410fba1d4403a83cb03f60272a59c135026252c62c2851ea95f0fac060821ea937011ca4d54ad8936119422883c90fba1fdaa55d19107f952a625f83fca94f0eac22c515586aa4552a52c55702d11d3e14b874ea94713fc1dc86b4a9430064098549f853e0892a4ec05708920f72983c57908aa4c1aa4dc0f900f5526625d83b908b5525e436884b0ca95256425881ca75b0d449d649139226049409489ee922727140938b609163244c45481291161244e093812512252466a4a88e103f22462a4ac20103f62312a49c875106e1772a48c3510e19523e36486e0a91b13d436e86b4a3331c848cc5383809201f228ac3c52706145434c869d0bc2513417a53839022205441d87bb2705522e1e294898b9e1772a17c6950d2e50baa43c5810b89521631994851076177c349869b0dc6479417b54858f6e21ec17b86970dc5520e2c694830d321a544268654a90716349db9478a90314fc31a83c526d9143634c850d0bc151fe42d868a88e3025c43687ff08e151f636e8532a8f7470441c9371a6e20bd29c3c6650b9e4e1c32a54798b1a1562a3bc35b0cba02bc1475297802e4a5aa3ac35f070151ce41c885ca8e31c7c42b546f87ee1872472c6330c822392477c8ef0c6e2612a36c88b23820bca97ad2f500e951ae36885d322a151a61348e92a8cf07ec2f14f81898e1a0a730c093011e15ec2b74e5d9f0239842328e5c9f03119c2348f80a8cb4f342da54638e3e5022a30c7332869517e26b85c8a8bb44e438b545b90261442a2cc08d004a00540479457826a067a34fc8130d3d51562c384929da33b84768817d1c89514e17a87bb10fe473aa10c08d002a02440139420a8a3023404894190511513e2ef944d90761edaa25c2e3024a0bd2a24c2e305e950f61ac808d011e50f2a23c121033d1d6636c8758a88b3b6c0be8e3ca8831ae4a2054438b9e177aa20d245287f1904371543d8b020672a1dc44f0ca950e631b85dea86f04a417a942b286b150ca19c4ed0a2550a6049808f0aee50a2a18c54303923ba2a17c513285b0bd4a15c7bb10294bbe0468025002a023c9778196a85313dc2b8542785ba0a22a12c5f70d69508e43687350d055086107829090bf217c436541f90da507641d85dca837034406282dca62f128c98b5419802a009c1075417a67a195aa0ac86d0e6a1a1a8e3d1c71131504e2738492a82316342ad48258126023c412540f811a023ca06c7070e120672a05c025019e051a39bc7370a25502636a86f09ce306040bd8e70a80f214444c54058e6a21b29a8d3511115500e3998510a8031c2c1cf533b8d724cea9ffc17f1d0d4ff615981e7045d4fee15693f0a7f329fc53683c314bd07b60f681ef0d694fde35a81ef06994fd640c88290b694fce04482970eb54fc60ef822ea5cf0ea497353ef8bda0fba9f6c45b08c24fae2bc9344a7d3013c07d827501694f9e3668716a7cb0aac16c53e389da156a989c06926254f862e785e0a57f016495f53dfa7960384047834ca7bb119c2328e48a7b70b248ae53d98d0a4f5e39a887aa7ab1c749e9c6d5065e1bc2989c06d0a690c1e24e840d26260fba17fc2ff0d2e0c1a3a7c2650e9d4f4602a81348e9f02643a78252a79f494404c53cd905e221a9e5c091056a03829e4c2b904594f1e1578378a78b016410753c38baa1b6c35a4799852e0b443cc8252a7830a5c0ed826304a94efe25585e707d54ef606f80cd045e006403d53bb8cae4ee61ae8251068d4ede40f889d103a212c3328655276b1a4c38a53b386824b2a9d8c28305bf03ec05a42d785be032c16b53afa3821f3a9d6c36b05d20d1a9d5c587015e06829d4d3a7146e18dc5bf53a78c8218cc51852c7a58e0e7a9d2c6670c621a129d1d1390e294b1e96385c8a74317342ef539f8be24e763ef8834a73716d4417889ca733055470553978e3e1c3209cc57d0a3d04ce09c801702654e563328716a7271c7442b539189ee1f0a9c7c2b506f1261e27b851e92ff25fc35d8986a71b1af4436538b81fa13929c4c64b0dd94e1e2ee93859072213a9c1c2f70d3617821f1c6bf10d90f661ec801b07c54e06436937f8e6a1a2a9bec0fd01694dee17187bb05e54de638e93778b32170a4c3d33d130d4dd62c685b4a6e715dc27b8520a6e31a6c2ee536f8d7220c29b6c80d106e) (q (ReplayFast.packedGroup 6 0x1740a78fde80bb372c6f0841100ba53da09ecfa902fa3a4202ecdcb1bc2187c1f3813d090e098402e413d9b9608f430f8e8702793aee10082f9289a178a743d53720150f9e1ff8f92827b08f4460405d8822118c02e814f1d0d017614c823d01de104402e8021006a02743a58787029e493c7de81d907ce04f410e493187fe101c2088ead0b7a24c47c44eadaa523522498c411080e0ffc06c80d7018e01ac034805d00421c347be8f8320fa42dc49880ef05323fec2719101034e118c32e84890946097c7568ebb21493e262088413080e10341ff91232a5a44126f0c61f1b9637840368ec707fe53aa3c1c29f0f0537866e5806900da37847c58f889f27036406384e29efb036406394da9bc3372c20e806d1bc23df47fb4f87872245cc16c4f7d80da01a40a78f7c9d7700d4a624de1818e0ffc06c84e30a96187c6e58ebb0b7616f40109529249e12143868f872a6e37847c9835b1182402e16488ca9f27187c00f80130261378615f823d1bc13e1e386801f0026546c036806929ae054c7b74ebb8b7a0ffc0369119083a108c87d91152a4e170a2dec0d700da1c8475d8f871f2616f497490bc9f2701b4a6b90b9084642ea7c3c72101ae10342088f870b7a535c8604f87a18a448275dc3ff01b2031c035806900ba00840778f87081a101c208908f047a54ac88491211f26493c27190512016118c2438039034e0f9c75d552b80d216f48039509829e3e3a847d08f0b7a42227c3cf8700da054c7c5c14f20013e1e03680691f123e2c21185bd1f0d372e30f83ff00da019c6e588892a1253ac70f550980da019c44483ff2a1253ac717550980da019c44483ff081253ac714473b8e764902a75d52b29d1008e01180130a3a15fc1ed4dcba9d60ffc06c80c71b96138a6edce1f0806385a6e5c54b0c3e4c4ca848ddb1b950f9e14c81d904d20f9a0c9c0c70026064a1f3c731013a0f9c3a58787043d376e03680671922322c2018c889b97531c23185bd0b760ffc06b80c700da01a4033805d004254cc70e8dad1b8a374c70a81a7008a54d438689310cba122471282d904be36042518df71bb6039c6e58730aa6b019c6e9806b1bca035c00f80132a6a37dc11b953711960b24460953986b604c2a9bc01f0026546aa99c06d00d2019ca998dab02a236faa9ac39125d154ce0348067080636a40a88dbca98308dca60553189ea04e2a84c54b262612141ff95292a625424a7c8338aa6316f42dd9490aa5f36846e981511b69376e035806705320a5c6ed4dcb84ca09a46e5552daa1254aea9194f90c8d54a601180130d860f7aa93c0230026120c28e83daa9b7121427154c584ca1cc2711c01f00261b0c09a4d959c4611a46bf4d9382e6257e174834892630364063847709c5152e4af854b29e224c44bc495f9b2a152ca78897907fe0364063806712be1514a938d931c2a1004a6d4d938a9653c44bc895f0a8a019ca9383ff00da0eeca6288891b261b9aa93c54b29e225e44af85451b2a0ffca848407081a0ffc06c80c709ce44126cacd950a9653c44bc863f00da019c70f83ff0c9d24c64b986390a9653c44bc94f5122a1b74920893110ea54963d994489d8f3b1c211842522353b1e8898427222d36562a595268c3f187c033806d1b2a01a4763814f1dc9364e43a880d0a31187e30f854b07fe364ca62840d2a49549e03988deaa4b5494a638efaaa4b01ac786823911bd364e1ff861f080e10449b195091e6d187e033861f29e2366420195251b25187e2a580670c3e100c6c995250aa225e2a92c3ff26c6542230fc0671b31152e2d4861f099a0ffc06c80c700da019c2a584e71c35546e1ac8130a9cb101470954db89ce389a2a5c61f07fe036406384e70a9537a635786a90a712626a6d8de88a971334a7880d901ae01ac0338de31c4e152ca9289890bda19dc715461faa36188c26694e508223e7c30f55218b9a177230fd4e50822187c26683ff29e20364063806b0042139c844924f209a08e447654e5a9e2549ca90854b0a7e26244b494f5124e1b1436e893b289253943d85521899a0ffca905527899a0ffca7895212a4b152c29f89692a471b64a7a552181b2031c0369522aa3713341ff80d9018e01b4a8d9521084e548e2739112aa430ffc06c80c700da139c88b551b8822104c26683ff01b2031c27391228c3f13341ff80d9018e546c30f841309ce3d12a8fc7b305f1187e26683ff01b2031c036951e8c37187c354861aaa3f139c79d551d8b064d82a8dc3ff29e2193a7cfc4e90dcd3a0620390d28327064c0584e6d9cda3e7c0bf8e809cdb06040bd8e6c9eab01b40348f5502963b92a8cc6c70e29545e32e80af092d54561d38450aa2724044938201130554463d982f29ae735cc6c38d711b0b05f46c24d739ae635d40bf8db09ae706040bd8d72aa1f08042f15315aa163802001c00f00064c52a86c3cb0fb61cfa798c40d08323cc2a76cd950802364a497c06900ce53b246dc92f11b5542e2068419219d4c6e98d809aaa13008c00983deaa0f05246e352b382521462830c2e32565406616583849bc301b403580671bc240641219060aa0b24d410c897caa0708dc11c8df6aa034e84a7fd44d05e553ce06c80d500da01a4a7954fd9ec6374c0a78fbca9f708f40ac8ef0a9f31b54a7a54f780d601a40338de51ed2053c7e74ec180d6) (ReplayFast.packedGroup 6 0x568634e85128f6b1ed4a24559fa9461182acec1cd0315566e2e68625283d47268e48516ab331ccc28b5597899a42daacac16106ba214417094b8ab2747f4ac8c85b0d05563e2668682a9c71b34a71558d8b9e231aac5d5510d0a08dc2f855898daa14caac3d179088556161db802d0d821b5429e94a305d2051aac1c4ed28f1560601882f110c3140435a405d80ba2182abfc4ed26524724288557da272553a94ac63b252955ee09386e4aaf3006c1075577a4f60e6a9cbc6c1272d55d606b8030aae7135c2df5571a27255a2ab7c059092d0f4e1e98496a4974d7c33291379096226c38b4f2ba49644da793cf1f1e561c4c7934d698d9e0d7c6b4556da3820bd2ab5c6b90d7a2d9aab4c66727cd559e0f982f8aacb18ccab1c83110ea4902485c023121551063639440a67b4cf49af556185964e02aafc6c72299557636a86b4aab71464a1582f892a3008c4a855598d76554aa45c6352915555e0e681849ad3086488a4ce79ad216ac2d88ce69e933ba47a085af1e915556289869d05e9554e2e79364aa031b1c9995245a48a1b9a6b4cce50b5e35a2a72c6252a011d0601c8740a633128c98c53ed89764fb2884c62522111cbe254872e9b57189c6d54e638d9a398aa56c3a529591d3e074874e860f03c418354a589865392756c03f1d593e2e0318f8a9ed30ab4a6143e788263da216dc2db07cd520e3329482a91b06c4a5253ef8d865232988c4ab27dd00f601e9310a27f1ae489f55438af6550a99ac577266954ce0f49532a3cb126c8f2508fa6c6423a7c4c03d1f11545e2c39516aaa318949d0554f86be476a8cdc1c123354d1e2bd9346a603045498052d981fe4b62440c0ff110121ae072886aaa9b1c74a0445678376159aaa5c45d08b613dc1d58524800717b400155498d32157aaa1c1730add248e0b9856d0d660d3246bc7070df616fa32cc4c1056e0382236c6592a86248c04588d70e0e1bec042933708d9551e0e3818688db11b44bb954589861722aa1c7ff07c554fe100826ea873021c04584eb09ee157c4b6533582e64e7a491c08b01124d7c47ec6bf2679235e46b86bf13024cf4045808926bd235e49188fd0cba257499a85cf109e20e446388d692470224042820104de246e3d286bf0ded23f647e93350b9e213c41c88c7118524461748322918f07fca1c4659aa7e1964488865d118d196632c891b0116021423687fb1082550a32cc91b2a7e19fc35d808b0112196449148c791e60b1c4635543a66a248aa9fc923118e1994a9f554190ee4902a9fc91b12464cd431b91fd10b61a12a9ec62b03f64e82a9dc2ad046554e6015834f068e47a41aa84fd02ed54de0868017005a54d61ef951d07b954ce1848230aa5b077c118552b81de000aa94c3a307d902de07e80b6aa4f098c3d4472789764a42001c0030e4d546e0e085a6a93f0774a4f53ff80aa04da872d0e521e2194c8514fa3878e4f82739ce7327fe3e8aa49c635292553ae31a862f0c7e31baa72c40d1ea9536e3338665182d2226444862d0c82299a444ca6b0c62306202ec05d1111531607f82dc9d8f0d3413991ac90c3017471488611c5d017602e8ec6a983371c6d781491b3952a6a498c150c822992a49c6430c7e2a7252ec3c7078a29729f9c5e3279b51cc342530981f24c229cfc4f70ad94b7e35a83ad2553175c01851e5874a119422851b786f20d441a651738bfe52a289dc1e7236d0f2e02284170bb60f2a88dc11523f526ce88d913b135207fc4d9513b83f207ec4e2511b9322268c1008992a233043418581468ce31b6430b466f8cde037c33851158cce1c5c44c87c1108a0c0434d85f0a21317349d08667273d1f6e20a846b008203ac24e83a3296e1f8c91387db100e0f242a184ce8e5f021c03281b10e5e52da7fbc3a3093a4bf43a5922707d136ae36485cd29261b8a3fbc5ed0fed008e0348ff71b56008c88484111eb305547ac510980d2019c6d6910182ae367a87ec587034143ee2c18524a18b13b428850bd8e2a44ec8e750bb83b2530285cc12126c542de9e685b8a14b15a40bb479d84a61e749f94ff78046052c7fb4e73830205ec739508f80d201b429a80d901aa4dcc2d34ff7804605347fb500b905e1f4a7fbc067004605246e24fa985920e127aacf550832107c88b4f55a1ee109487e4dab804636ac7d481211ea93ea601181551b553e4e00992a89b5701b4033802300d236ac0a48dbe9f1306047c44f8b811207743944f8981ce026a7c3c58526c13e0e2c185269efb01b403586d90c393da620594e49d5b09a404e4e8787264b7a10ec1d90439398e33385ee9bc3199c1af93e69b970d540bb49318f760be2011c0230b164c4a460c6e323ca0bd230fc40f0836383a2dec7210b8516ee20690e68a97108c86c43e787ce43e421390fc87cf107420f911a85b7101c209841122150176208840d0826448a011c3ff0c3e152c6e585bd1bc210342038411004601742e483ff081a101c20880231d5a16f406b80c7003e004c2dd8f7d0e1a0f9ca8d82da8b773ab406c80d7018e43549748f8709c5008e01191090b76441202ecdcb0c3e152c2de85c91b963784208840700d201747fd814f1f05064e0ee821280bb187c2a58dcb1bc21044498806b00d2008402e8f731ed2493c11e8f6307ce064c731826911810f9e00f80132a7101766e58de10822)))) (q (q (ReplayFast.packedGroup 6 0x4f5eb6293d7291d21ee43d88470be15cc60949434a8df1b64a37572f87ee1122b96c2e323a15cae58c82e906920d7438c869705e607e4551572983c25b92b93c3f70ce15c960e88384ae470aac1cd44e989d2473ab90d15327c55b469d6913b06d65b42b8fc4ed22855c7633286828a5714ac35a541189da5042b8dd1a90a655c662a1854718215c5e163826aae2b1b642d385290982188288ac6cf22295c4e1fd95aeae2304d4b79570f8d2e1c5ab86c2c506fd5c2e62b84ed188559fe067967eae130b249c05413811a024c06280d328250076047801d2ddd44ae891900d0b5e44aab83d6e7068d5c1601081f104ba0382b7ad6f52dd55c0e04780cf01a20de4b775701811e009c15a4917922e2454b7556ff8992133459f56fd8b1a2dbab7dc4c92c255be633286cf10555bde2648682adeb035c12f56f386aa066a8fcc34707360aac8fc56f18d724912b77c34906960244b7356ed811e02441a556eb86aa5b9c01896e982de0ad2b73c2ef05e200c28e8c6bf23a1570e8d4845d2b8614f2ae8d5d109295b96155825eadc709441a551bd868e46f435a56e1901e205c8a156df8756116ab6ec6652a315b6e35f96d9889e51e2b6bc44f2905584e2a69612adab174c33693bb27cd5b4e34a835d0cae156cb16c2512c595b4636e8910ad8713ac34e96c2ad9f0b8417956cda9be1c5ab65c1f905e5453e332844f229e5afc32a825106ba1a641a5816122855b26227933d10da203c128884b22720d1c1ae96bead8f161497655678242559ab62c6670c5a1a0ab3fc0db03824712a3cc80f102e21b4425858d26aa51e40b086990d2a196c91182512cfd5b0eadf8524ad8305842af426d86aa1e843e7837f06ba0d1c0d08251012a09b2b5fc6650caa1a4c38b54478d7e5ae2137c6bf111621b48e0819905ee09bc04a9446951b18dc54656bd83f2582ab5dc6cb2bd15ae641896b78f9a0e12b5ac2c90d0d5ace01882ef25bd5ac613482f8ad5f2c3463282012d5b18ccb55c6c722995aa60e49464ad4f0eac22f56a589ea562231fc6330c7e304aa88c1612c014186164820120c14536920914d10ea1a6ca8856a38b1a488a9bdc20126f55a860e48184ad3f07fc17c569d80ae5982b4dc6bf26b95a661289558acf30804b3c5697840207fc50c47b5824a071c3da5695960e58345d75693975e0d7c5f2569184025962b44c6cf2d115a3e36d85d70d695a3610081ff14415a2e89d8346ad031abc3559680ad130d7c911568787ae125a15ac34d06920ad412f556d8d7255b2b42c1ff14395a0e1008a16accf1a74b33568184561882a6cc12129b159fe1ae834aacfb0ba49f7567b85c659e64459667a38220e417b96670bc159de94a8a0caceb0eacb39c05707b959c635c9500aadb57a444586972ad959be0fc8a90acdb58649f0566b8db24b7ab34c1fb145d599e1dd81210a49513ea2782f8a3c31de48f0566585d2598e1ba8346acc31b6c96f565f909e21142f8565d8aee13dcb2dc05900aa1492b2cc6bf26f5595e1af915cacab0b148ae56538cda58148ff93e6aca31b0417486d70d69593e8e0960aac9b0d44070825f06de0d1ab25c6bf106159261af9060ac8f0804564564583fe4182a2dd48928b620f2b21c70b0b0205dc1a65641840207fc507563fa31a5222b1ec3c7167d58eeaa98b5aac7301641ef563783fe1452b1ac66d0d9a1c52b19c4ed28054db61e3936cac6307ec8a6450d8a1a4542b17c7e3296d3c067768f010bda3be2b16c161069558ae10095daac531a843518616a59b05dc966834aac4f07e453f4f6981fe3da2995c251265550b62a385148a3350b428c55f3abe620f2b12c2e9275a0dac36b832d22760c8ab11c3772795588617186d10e55587e0ff8a14ac3b07ec515561b898642dab0cd44d05f1585e36395e8ac2b537cada561383a242daa2bc4fd28f9500e35e9402814b0294a2b53afa75e0be2b08c66d1705583e36c83f70a6557ae36495eaac1b0804b05c2e305e5554e1e386bd110e222caa98801107211bc1338fa2924715ec1aa8922926324c437b560990da212cb02560786a24e5ab02c5d30cda19529bdd37b0ded580e25d80e0ac030d44174836b069157fe1008fa2abfb452413755fb839a468aafcc35f234557dea2682f6abeb12bc2df55a5a85e56923dac35f0f6957ce4098518abe314140ba856cabdf12bc22d55ed812a0a4aaf5c6270dc557a635f9332abcf1ccc28c55e585d24f0aaf1cb7d0c7628d2af0c3b1096e116aaefc441009a11228d0d1a1113d4b360bb92ccabbb0ba41bb8346abb7173caecd18d0bbd525e2e79496abaf1b6435a55d5895e139aae9c09309f6147c29083ab025a00c2ae8c461095e125aae7c1c9216d57360e489dcab9703741bc534b8b060f5c9a555c986ae4e5aae3c84f10725222ae2c6b90d762dfa4acc02312b124f6011893c9e570d7c795495580462552ae1c0dd028d5706016801b026956fe09082f4ab7b0b8c17b44d989b20382addc12905e956e6360871d0e19495e92b91ce8dcb04a437255b790822162adac6cf06be1c5aad9c16b033956c636c8532ab5f1b6431055ad8a2e5526409883c8d23552434786910cb652542af5549901e4d9440b9548ab5718b4a719541aa822262a47c62d291d56a635786a90a65569e0db811502ed56968e795a390ea55563d9880d2aa9) (ReplayFast.packedGroup 6 0x13d4976934b0dda4d841e7864b025a503cb5953598a7e4d623f9c63d00e61fcca3356c58cce4152a23ca2d0d9e07eca23562d8a8628aaaa9c6d52bc214e29cdd39b0e31480602a9200a88f199431b8715243a510a546d7a723fe1c6a434c355263e21a454694472aa61634b1696d716fa2c4c35f8831101e225c40b954f17760ba460b8251153607e4162914aac5b16346188b550d7e20c44078897102e2104aa78b9905d24ed660b82510cca4ed432b55539602316c6138b6b0d7e5b12a23c35517de2f3c5ef96d90d7e2cda614c2e106912f5636a86bb0b0a4bb437683bb0c4658fa5e8c44f2aa52bbe2a185b4951b1aec434931f06aa2f44546858d2f662f5457784c903a2474a5eac6bb0dee203c3d287bb102e2f54100913104a25b3c60bc58d068e0d341ae816124461a542ad4bd5906220a45ac84c903a245ea546d31f10d22f4435d97ad0d760b245ea8c2909922a349c04bd58d7620c442d82c90cca505434284c90c6e29ba5e8cbd5182e163435d83552f662cec5e8820110621bdc8e988290f7616cc0ab82f897ab1aec5e68be316662b4c100979110da188c41d93e11f46215c1dd8bd50dfa4bb29ddc4c9216d305e56796d715b52aee33288fe90d321a41aa8587263e4bbc55d93bb16fa305c58953bba63e0d542c3886925de2aeca23866527762acc35f88ff2f424b1457b53bb86aa161ca2386650b1a53c436a86c1059223fcb1692c509ea4bb49b0812d025e0f3cbd196e72dd65acc0b593bb03da5d1cbbc83470c46051c18786f2ac5b2e2c5b0544796022dac60bc2c917170744a234abb8daa1b041aa8bef17be252459b858d0cca1afc41888ff112e2f5cb9b94e309ea4bb49b0812d025e2e2c5f695e52d6523fe2c686bd106258b444b93b490d31aec2c3886915761634a7897af2f6e23fc418880f112e205caa794e315920ba460b975d15f55ede55d97b586aa5ece35d8831101e225c40b88412da55ebe43486bb05925e7a60bc6d50b0e1b0496284f525da4d84096812f079e5accb098c16ada716342e786650e365b4c38a4abb8d764c7c55d97ad955e2c142e7886d1076231c50b55a18a8604a444591d1239a568255dc8690d760d542c3931f0dee2aec3d28b6f040259648988bad286b09441748347178f0d749ed4abb8d7620c442d82c90cca525c34297950c6e080451648f585965eb2434c6bb06aa161c98f92ef178e2b4c56d8aa70b1a173c47a8ad1025221a4a1a8abb10160ba440b975daeba5c4247ac66511ea161c1aa92c525da4d840978acd079e563cb7393ba978f0d5497786bb0b0e4c7cbd7858d29e22f1cbd98b3b28c304a4a3057b3a63e0d542c392ef2f5e1634a788bc70d76173c332962d8b1a20c44078897102e210438d94110cae0d74b16486989da141c2c686cf2e6e225c40c886928220b840b09710978f161c5e38b3b17b2080496292ed17920eec31a918e978f1aec36a85870d820d5433297b3258a13d49769361025a04bc1e796e72d664eecac78b2d178e1894b1557b3af0618dc52757af8d762f8c599866504025ebc5ea97b1825224c2bd7d2c525da2f0c1dd86352b1e51cca44558f8c6a563abd6c6370d095e5622682c90d761bdc3d28271012a44c4436883b27c2194c1dd979528295e8e36a85870d820d5427a92ed29f204bcbd193f6af5720c4bd4c7cd1f5117861dd85e0a7e718d49f953a3a74616d2137c20104dd44de89b97a6ae1f5c3cbd3c5cf0cad5c3e427884b2382226cb8782f4af4b1afc911869723a14c7e360835502e615ec98f86d5268e13f42d1857127ee116c178801b0756066c9768134a63f15ec0b986c106aa1b5441284fd263e53c422b93f72dce02ac0ce53f7a7ee0ad2bd1c3cf2dcd5e86b098ae4af3f0744b5c544da89a510aa7fc20129fe510a432c8650d155e7616491352f375dbc1bf5799a8e61a2a9acc4cd26b15e5e31a863714bd5e56261848eac271334b095793878a18d4276945aaf231afc569962b17bd5e3e02996eaaf1b174c36886632f1708642f8571186aa5c4415a44d989a21362a4ad329292a1952aa4c5172a925222a36c20128d95e261dd92eca6f72e4c573937b16955e1e1e29632af0b302c58281292aff080428a483d82525cb23f9c83d0fe610aa995c44f078e4314abf881102c2212c995834caf072f5c5988ad10d7658aabc0c81710695dfe35d95daaefb55242f1577b8d7a46347d157798a6e14e425e85a6aeef066c0ce9775809e04d2aadc1292ab55dce171943697a313245e8513da27a473abb8c54d18095dbe39a87d089c30374270576d8a8e2d12bb5c3b708bd5da616482c7149d5d9e16482c714a15d6e342885b2eb62162bb2c4b908b95d8e1638684aec313fc35a575f895e1172baec16128215d6e8fe91392da950561649414aeb3205c2ad575783a25192b5ac83110b65ad2baac019005604d2ba9c81b239a4312ba8d6f915815d3e1658a16ae9b014c0cf574b8cca56d2b5ac6652d695d261868346a71f0d349c78348ae8f0b2489a8685099a536aba2c2c90d095c4600c802b2e215d0e575914f15fd5d0656a82cb14315ce61649738ae7f19bc81b573d82520be2b9dcc39229e307ab9cc2c714a54eee42d885923fa44e438a871b0d264eeab9bc6650d9e1c52b9ac6cf0cca465ab99c37923895b1616484c90cca5052a47c4b908b5)) (q (ReplayFast.packedGroup 6 0x2144b1dc81b109e2264b69492b89022e142e7835502e615ec9ab85710b1659fc2d1844d2c76249c495835523ce03841b69151adc647fa286c26f247a120435d83552c2a1434630858d1062203c44b881728220584b00834917820d748ed450d8a1a4eb4128960c8a1b173c24086bb06aa454410086f7101e21b43dd8817107658341288c17175e0b8c367850d05ed583635d9553901e2104a30c5cf286b199432b515189020d545958b710b1a45440b09411103e2274b9b51518b1a173c1a6825123fd09be91e84810d7659841378ab928c22c1a614d1cd2e6109beb308481247a1aec37b87bb18520b84174955329ca1aec40788172822058427686f70f760d542e7943522a2161ca3c88ff0d9e194c1378b2a9853120435d923d101e205c37b87bb1062225cb30835518522e14630960d0b1a50445e081612e5530a635d8481247a203c42088170dee1eec41888972cc20d54b6a9695185250d46158b5b186a23fca088c172c561b6c33081612276188c30c81ef056930a61aa8481247a598435d880f1062205c37b87a50f9a30a40b0941116e22f94b7e8251068e0d748ec571387ee1102b7ec201226130a6240923d2cc250dc1aa9701069a46b415a913b18515a5635d96d92a7f5dec1008b70a86b53945e894349853173c35d880f10820d541a682510cae1984418889706920d740f780192daa161c0528c2906ee5c14b4a858d24461b1434b826f2a7e5842b4ad71318bd54fe1fd862098530d541a682510d761bdc3d294e509da16340ce8c29012a54fc595566982c25e549945661ac2a58962bd817306aa0bc4bbb561582e615ecb8855ff8cca18dca0751dd8b1a477440551ff8cca5cdc8ff8656a47b12046278c4306aa48f4bd98c3ca47b12045b3835502e62bf41008c4f0d7620c4407962b2cb2225c4208623174a0ba41a682b52daa094489d81ef189a5e9c36d923cab8f231c5105553970a58345e054e58d762dc48c59694a8bb2e145fa9061178150d65ad960d1735503e35d8831101e576c42d88410d0a098cbd3531fab8e5e9a8a7c1dd0f3b0a5c3ce4fa3aa7a317a629d3e117d3143c17c4b6998d6315c5878bd1185d2baea1585168c5f5e049f0424b907e1e54125448189022bac584862f2c4a2ec45b986bf05c6222c8e096cb152118be2408aeb18ca0d543178c2d16d20ba498f8c5116e61afcb644b6995d612045d88b69187e16145b98bc785c64744090936096d32bac2408b69161118be2408aeb17ce3194584897512e61b041aa858705922fa45d882e9286e19945e38c3f09ea4b14b3e92ed2696303c1d796612dd6318c0f786cd0c5e0d1c342835d180f517442c4bc789022bac58483550d7a21b40cc8b73178e0ba4584834704a22a440fc913097d32bac2408be716120b245828c6496d31af444591c116e659bcb054b0586be1994b0a4aeb89022bac5bb8b052c4a2ed4b488b0c960b12045758be9161a2ddc1aa82010d7621b4b2c8199176a50d48984aeb980e4c7c35d848106aa2c145b48aff15d630e62278665292d2da62c292ed07761aec1aa880f10da44e440b884110764f841008b69229e2d4a582c6bb101e44e440b88412e861aec436883b101e210440b9139160a0ba4b9d8c3916d257fc6124b058d7621b4445883b23822c146298fa317a208045b44c5396a658345cb4b05960a2d7a61cc6bb187207ecb648a7098731aec436883b1f46576c31b8a70980f4c7c2e786bb09020d54b349625281e301c5588aff158a2bd436782e309da1cac41a9552980f1c7c6038c390e3e1aecb67962a9873173c35d8b2316be1b3c276880f22a25bf489c884105c22d14b6a88570c8a2dd2603cb69174e301c10082e310ae53943228c52980f2da46038c39285b0804094942cacd31204b348ab10b9e1aecb9156698b0e1204ba3975d040259a2baec6652e795d1e35d8b352c5618dc529568b85d25a2c488573d8d765e54a4b572390da20ecaa956fd8c6a0f142a3945aadd318dc16593cd2885593e31b8a40aaa7231c50c543786aa00acb744bbb86be2e9a5cec0ab21f92c1657a960d173d21a641c9550890321a4b128b05173a2df45dd82e30902503c62d9437188d1206b128bbb16fa0b8c360871f0daa0d540b9857b268e13f49fb94910b4a15c417881472aa612040cf8bd5824247425cecb0510d25894bae940f17aa2e72a07c71f0d821614a7c9491281e197a5eac6bf1062225c1aa8bd50b1a2aecb9b8ba097ab2ea441e8c3a973b2dac2c69746960b21a4b12975d2dfa2e7435d86d52c4a1c7c44591c1239a2c14b988bd50b0a4bb437693610776188c090947a97ab2e8cb068afa973b1aec38f835517aa222cbd991c1173a593c1008ac32b770b8cadd564fa3825cf25cecaf32c9e2e72b7ed75d0d7621a436a96250e3e0d54bc88b6f2dfa249455b8b290d9e21b4911883b06ba5c8c5b2858525da1bb41dd862328ce28d2b91c80f102e50440b0834b2e464712bc8d75d10d20d54bd99790985320c444b86cf23b645441ae8c28af231c7c557979103f628b2bc8c6bb2d9e576abaec8690daa589438f86c106aa05cc2bd934709fa52442d2857127ee0bc40a3955309020672b41c1ff2d052c165d6960d1609593e100964eae8f2acc5be8b250e3e1994b9b889b0e6a28c416386852d9f188c42b540f8b0e1b048aa86d5258a) (q (ReplayFast.packedGroup 6 0x5b54aa784f518de2da45de47fd82425cb2286c92b0a1a2ddc2408b0c8a1b24ac3fe82f105de0b84359850d0b0a263c5d185210a3e048409783bb122e479c47b88f9006215441e68ae2922f14343fe86b30b0a2e8c290812f0a3e263c49582ef122e15441e68b4497472e8c8de898e97471ff4495898f05d22c8c3658c56931f120449587fd16f21acc2868585161e0b848a8450d8a1a4aa449587fd05d2263c954826f12562b224c7cc532d222e7a286c26f12561ff41748ab116461b2c286492b8ffa0bc417786b3090231a45d185851256148428f812f0a9e263c4c580310a9a0f3460d492b8ffa31a499993df05d20b8435d86f70f760bcc100892aa7bf4ccc5d1858518d21ff435984810bc22c62999cc690d761204a808b84974731a43fe82e904de4aa42a08b6517465a4457d52a9920609ba8f3c2012bee4f828dec7fd05d20b848de96bb23cd4a56bb295c2a3cf173c363967698d3479c634523d97aa14828f3c54f12052c2e5859624a37b1aeca3651ad85c24742634d1ad18d209bc3fe82e905c21acc2408355237a2b2c583858d0d9e479cb6d8af0a3cf4b145748665099a18d441551bd8b0a45428d6c48118d25ed45b84c6984de16143fe82ef05c21acc2408355266a05cc2b885a312f604bc634858522a22404ae951518b9e3e8e35d967898d3161449395d296170d54977858505d20bc417786b3266a05cc2b885a52de65ccc09780d7019600c422b80b5033925ee2c28525033e11fcaa547fd89021ff44bd8b0b161b5abc6354b0b9f46173c586897b0ffa50dc1aa97012d2e31a4aaf88f709ea1614361862716161b6482cc6b526c2147c2ea812f2d653e8e3fe8481161e31a6586897b0b0a13d42f04c298db21ad460bc5d525512c364bd87fd182e2c34100826f0d8e453431d8a94982f305c2e7826f12f61ff4363929518522864629c6bb0402222c8e0883918a5315e35d933298534a5453e4c1792f6585c1374b69a6965794b4780308f4b1b0c1aa84f702e64fdc36e87a492f71ff45bb87fd156225ec363850d8a1a28ba052c0a50f492b262a48af495770f3c292497b8ffa12045bc492bad762b22286c5cf0a191ff63fe854f0ffa240e35d9500814b50dc1aa817309fa4d1c2bd8349056a15c42d285a306ea0064010802f08b602949ef48ffa7865a3cb7547a586aa05cc3d293468ffb12041aa826f0d8616143fe855309ea24ac47f836b275a580436e820b02d607b48de825f01be169c2c689030bc22c6451081ff0cca41622f0c6bb0bc1240e5c28ab92bfe28da47fc3550d8613d42c286bb0b1a240c4bd8161157608044458887103e23fc2ad4abb8b1a0d5458c8acb0b9e1b3c55d8251068e0d7438c88971136206439a9355089e194c57892c52b1e2ba255dc58d23fd25ee35d834927ee0d74362922292070d5436184f50b1a2e1459586cf12f605844818251068e0d7438c88971136206439a9355089e194c5ad92c52b1e2d32481c58d120525ee5c28349069a4fdc1ae82510db2584454645e184021784445492b84de13d43fe85850d8612041aa97010d7624ac36e93f702c216344bd888b110e470440f8c170ab644ec0f683430d3a0cac03496c305ea0eb4090978f034125ee2c68b85167a0744b6c946516b615349628b4c925709bc27a87fd0b0a120435d858d1256222c41885e1112e080456e954f159524ae59e96891655178641c91c105f20bcc090869b0bc21492481cb851656173c8ff48ff8d32599a3fec26f0b0a1b0c24087fd09ea07bc5b88b0718c2080447f8baf275a1b7454781ed26c22c1c10086c306aa5c04090812f05f25bd43db93c310763e8a47fc5cf09ea161435d967a8ffb09bc2c286c309020d5435d87fd09ea1b749fb817316e22c1c630820111fe048429283bb231a4f8247fc4f52cda0eec28f47fd89021ff40b994e48ffb09bc27a85850d8612041aa8349069a4e3cb7993f706ba0944b3f81210db24cd462f8b7118c219b4b8747a58b4a4e3a328c059241107be1aa970103dd143631d963084df12041aa826f18ce312463886bd0a1a1acc17082e9177a1b3c41888970cae317427694790ca223fa32bcbbd18e24d5c2c597368a1b09bc2408c67189231c41aa850d15763172286d43713060d540b9857b06920d3415a8019005e4d1c27e967f0b4615c49e580a508b509be240826f161e2de4286820105d259645db450d8a1a12041378b0f16f2080463585cf247a1aec1aa87a52e16576c418880f10da222c3118897108220ecb4a96d527c22edc63483c5275a3044128913b0cae0fdc330861a8f4b12044bd892a8a1b12041378b0f16f20804635923d0d760d545f5961518ae2da437b880f0b0e1e9440b96fd04a259a41a6426f890248f435d835504de143455c8b190b9e30a435982e915961ff458384ed2d2a58ea3fec4811632173c1aa81730af64d5c2b8858b2cfe168c2269151120624041aa835d06da476c070889723ce1ff4578819d078e02542374c2989020d548d68b0709da1634b308161282230a440d569585c61b3c4285661ac020d24565835d05c61b3ca0391daa35b1204481892b86aa07be0b9834d235a0ad489d835502e60d340f7802f06920dbc2bd934709fa168c2b8970523ce116a286c26f247a143417482e10d661aeca3684810d760d545c28b2b0b9e1b3c4958b7109da) (ReplayFast.packedGroup 6 0x2fd41af904aa0c3032c064837891ff0d54b8088fea0b32ae45d18b4ca097517458c4c3786720c9a61ad02b2096194c82a4af1a8da2bc23a7c0410e9d2f6e2e7865495d30ba45744bd18042097a574d43704de1c841aa93ad06d60e6c155825f23f225ee00c81352615029648180a48f4b1b6c30c41ef878e1e92052c0a503de0ba435382e10d7609bc2c0835512f6197c386872115d2260c5e88b0b09da58cc1e38c371736173c9494bd196b62e1455c8bd116e12ba6137872105d21acc2c0835502e64d5c2b8859d0b36024c22d819d2e66006c06580b492f70ba4170826f0b02202c4bd87211306517c574947918c12ba6137880b28d5260e35d8c4f174a30f42e792930cca1aec4189497112e1554b9b497b84de202c17486a70d7616041aa86ef12f62c2c2769633110e0eec1e28813103e144c090819b21fa05842ad93290b16113461a86fb091a135c574923d13062f6a61ac5810e1a1224a434b0b97ca2c1c5d7969320c125ee59e8b85157246c45b846ef95fa2d9cb488ba483df09bc2c083552b7207bc32f4515865e1bba0f7c26f06aa1604adc871d05e2202c0f7851512f624ac2e485c302c2082c26d84890b1601fc9858121186a2c2cbc24c3598062bec541820100e6374a28ac71d0b022d9455b892b0b9228d45a584c3237907be13782e90e3a1ab4376862310160d542c095b905e20b844bd892b0b92170c0b084c30912162c985812103de1104a7f851488831104ba841ef961a30ac276905903dd30ae557944716412c36b7c8b1e92eb0804b0f444184020bccbcb944c83df25d455440a58d7609bc05281ef1016503c2208c3718c20f1c39990c4888309bc05281ef1016503c22087210d7616042e1858b161a0584b908c2a888309bc40583550d7630d422084c318564cac57896b517a530d6137880b06aa30ac995978717f9110635d8c2b26562bc4418880f111658cc44b884110720eecb6a8c3507ee1104311944328db07ec53c4c2b960e54fc615540f814a07bc1378c4f1846202c61e86bb06aa5b22405c599268d07be137858106aa197cadc40a584de202c05281ef28da313c630940f09ae51e6bc38c1aa8db02940f7826f282251aea0784d727e613b44ba945b95d257fc53554118d7609bc57e8b67281e135c60286352c55503e286826ea7e7199428684c309ae3034a45863527bf20dcac8450d8e424aa2052c6bb04de16040528b690a1a3184276888b101e58cc8e68817078a144c60d812109ae5bcc9dac4ed26f705842ad858b0b8114362e786bb0a1a4cce55c886d1076571a286c0a516d209bc2c0850d18be46c627689838cca260a62fcb69014a09bc5b8820105921994b2c8baf0dba46c460684d718bd46c61e293f298bf0b245b882012362025413887a11072510caa893e10c46317c8f3c3bb2e2546c6137858118d317042e4859f0df61be4acf91808a1b1aec5f28b3d17b613b428684d72c56500c1fb8623077611025edcbe52f262f2a5e1d5ff14b52da65ed8afd189e19945b48a84974718d4332940e901750dc1aa970104de1604adc871d101625ec2e185c902d6167c26d848921fa04d400c80132c9a0db4abb8346901709bc38e86d50dda188c1aa85812b720294634880b1746130c26b848921fa04845e18ae7156e58dc50f4bc38d765c248f34ba384de2b8638e92a8901709bc10583550b020b5c38e86d50dda188cadc933309ae122424285c3033a43f42c5816102422e8c28ac51509da202a28acaaf15c25a0c28a4ba3a0b22f0c8d883c5174546c68d8904897472e8c530505989da4162999c26f255316042e44bf3955e285cb418bf2a47b1aeca0183c526f5479e52c8bc9237b0f143f95151a7aa09ba405d45b0a260f14405975915c12f0e599957f17854166a2d8513078a2044405883b102e510c2ad8201168531a662b8bd915f60b2416b820b150607ec8194c5784de1c7436a8c538dda188cbc18c53155a285433281ff2dd1314e35d95db2c5658725f9c6652dd12e8e3328b6983f65ba2586c26f0b025c42585c4ed15c74d4c2ad498f86aa05acb3f4983ae7a500c2ed940e91271b4c449497b84de0d542c0977692eb0f1431a945a91271c74449492b8e3a517a48bc35f110a55a222ac3552e0209bc0b982b52376008407084550b36550a47bc8852b691e961e28bfc8a1b2fd45f9850b8c4a198ca07448189b6134c070426f8f4a14341378c650902319c47b86b305c21ab435882e916e62ec48e881210a1630fc47cc5850a41142e36586b9106221d437186230f7e15142858c0f28d6318c1fb861d0a72085409d830491ef14341378c650902319c35c897312ea0d54a1b88f70d8616145b988f9106221b45d8889710965b5463186db09ea416247cc585178d23de3d2850d04de12046338549187d1e96286826f090259c4633426f8a1a12041378c710a9e143413784812ce231c2137c26f0a9e59c232bc2e3247909be286848116fe1afc3d286b305c20ba45de826f18ba1634b9a426f8a1a1204137858506aa05cc9ab86570ae2168c44b94d912f51e963d2850d09022dfc35f835503de31742c6883110da203c44b884b102e4ed23d2c50d09022dfc35f8bf10f4a0ba45de86cf06be2c2cb518c5c8f4b14342408bf116fe1afc13786c3130626141aa94370f4a31742c696d9106221b461988971096))))) (q (q (q (ReplayFast.packedGroup 6 0xce4191417182e218628a1d29f0add138606484e0a27b40f47528269215d0b16162824ea26b01cc70a5131875600c2764cf591dd236640a78ec89eb343347ac8daca19b05240a58dc4a17b194c12a5059876e1162825ce05215e08f48394fa38d7e55aa692d4f32625317e15c822e98af12f41fe4c53880a3872481c57b0a0a05c44818c4ba91e15c2481c57b120615b422d8171232105b60b6856c988700e41834c398db62fa435a4c35875252aa55ecabd1b9e533480b4c2b838214d2605d0af207a098c8504c03861614e25ffc40b084a38025fac6dd10c12fa61758be897e7014c9334b0d81ba0ff255ecb0d15792fa6176803097b3008c4674bd1857608ba5e1c5490a9e2ffa5d1c6c722792e3636390bc96d35c64bb88c42961b090c11b8dde95f7161427d8031025a1482578c0af28a92ba6a3e86dd0d660c8a573d0cd215e0df47f64acd859628ba55ed05f299a37c24c7c0570269262e3e0889893071604adc49598222044c35a49558d7a22524a8c5872609240e2bd856a91ff08648da48518596538240dc10f03391e4e35a81170a71134e26284d28c7f34949c046398146067230cc5050ad9136ea8f885a89a70f04246c53f22091106165885e856b5504a8c426d86da4b22052c26d22862ba41378581014a09b439085c909ae450c22082b50d8e18fc246854516ca30d457d448d95ce2e4cb488b4a856b09bc2c087210b86263c2c585c909ae134c26d84c3228650f41aa82b50c721514586895109020db43c982e129fe5d4215ac26f0b021c842e1880b131e162c2e484d709a6136c261914306aa18643c982e10d4e4554244819d261605840908633056a53fc246479387360d1c1558bd124f5186631986188e771994415461986ba1cea220c26f0b02029413687210b92135c8a184410c32313c58c8b85285a306a30cc26f0b021c842e1880b131e162c2e484d7228650f435d83552b721b5424486ed033a4c2c4aa862302c20484240836d07360afc30c881b0f26151c57d479384022bc43db883b0f26543c1e2841d049e2a0a40dc54716c918666019721181511061378581014a09b439085c3101617244c7858b09ae134c26d914306aa110430c82e10d4e260c8aa93f3091213b40ce930b28b6058409083c52392156a30cc26f10160d5430c941102c24fcc276945b0ab6206c41c948a888309bc2c087210b86202c4c7858b0b92135c26984db0986450ca1e83552b721b5424486ed033a4c2c311816102de048409a801309020db41cd927b068e0b8415a844129fe151c246d6f915790ad62e786bb18562c34276855b2a92206c1e288510d9e2c72136c48d04da1b0c15a835505d25c04137858126c613d436e93ef025e147c9fb94f511fe0f3c61c426d92b209b457d86bb156e222c8e08a1f02525a7a136cb0b04de029424682b50dba25641368acd06aa0ba4b8086bb0b020b245b4898b170a08044368199226209c412880952bba240a5b4c6bb04de160438e86ed0c462e32566c6bb16762fd4100871d0dda188c445918f23822fa2136c6dd05d209bc2c08c4f16ca2f6438e86ed04020b24311820b05ae2a0c56692a3180601cc1278dcd0f224e0c1364acd8cde312c333903692b32c2c2e7848d0dba029415a86bb04de25645b493330dba0ba41aa871d0dda188c56686bb06aa2fcc332886d110e212c39a881f2f4e1a0c12884c3276a0d32566c5cf154e283c2a388c7159a20d4951913910825b5456c4b6995fa1c74629495996d2123436e82b505d209bc2c08ba318ae2f0c35d86f70faa221c40f84ed05d209bc1aa82c912b2130cb5a4c5798be2f925d1c6bb0e3a1bb4311962b17462e36436873517192e8eaff8a24971b551489a4b6998ae2da222ac201289d0ad6174826f06aa05cc22a91bb069a0ad41a484d30042588a4acc37f06ba4dec1a4445586aa05cc1a682b512b2097422a4453a30245dc2299186891b1234585c6bb2ac923de2a4855115bd123635d91512096123456e88f715951bbe4429394891b412c2e7826f0b021bbc246905916160b8c27a8fa296172e8c5ca46efa096173c35d826f0b02202c377914d04022c2c276888b2d2a5d745c6514d967a2cac47bc66511ed11de23b870c92b309bc1aa967f0b8112369c8848c8c330d2415a895906990cce36c8618814b09bc2c08355014a1b0c19987210e1a197c0528333228709bc2c086c306aa1c848a1870ca1c714e496d853298d31124aef9178987317640b5818d03da240eb318c388667240c199448d8b020f4426b87c309f24aa437d848d230e170261ac20122992bc617a82f905c6591a199c0a50d8609bc2c0835523620ccc1749701286e4d8c27a880b0dba4fbc097851f27ee53d41d696b30bb205ac0c692090cde07b41a383751872117c5788b19170a31cc10096c495e31aec61a91bd15e20804b648b0698731204634495980424f2a199d1b1014a09bc2c08355209625649b184f510160484097812d0a3e0ccc61c86ad05de4a5410890e3207a2bc42278b0b16e130e61dd904b0d7646f4585966d18722bc28decb712d922d6a4acd04b0d8609bc2c08355237a5c04a1b936309ea4b14097851f06662564b35866f0cca43b28dec3550d66147c3e1934b079e2564b8196e6a36309bc1aa85812b72197c38e80a522874bb424285c88c5f18bc8a1504b9782) (ReplayFast.packedGroup 6 0x58764fa8129139557d6afa85492c3a1b04afa8129146d587631b95f50d8219040948b7eac2f03f407c8448ac2b0fdcb08c6c10ef957d636086c32bea18dc3208c48abeb1b043618a7f0c662a12af3c6db06550cce19995af2bcb0fdc32755df8da25e2a4b9c2bf12e557760fd9442876f0edc2b28460abb7096c8cf52b180324ac2734ce6926c1574e1fb8616a0cf07fcb554bf597ea00c2815d7990bc540860dd902a9baf162cb524989a04226246eb5021a04208f411c9034a0434084121906685cb0b9417a55c7859628523b0c37d05361d82ae2c02f004e008400c83552e0d54662c69518ab8715d42c08176a8f31c1c385828ea4131614a3c4047808e4822acfc4f526c2147c02b91a6aa1b4d8c2be8e6980ae147a552c4c1245d1746a868aa51cd10efe134800f000a1e143a487811d5a081c2e883bf283d564e2c28524aa1b06047344e67830205ec73340038956000aa6ec03b074a11a4a86947581ca01d288fc1a901ea1d72888d11110961954b5f868f1109444644d886d0d1a1c5a858d111208242c411b9076a2234444122823b20bd4446816823f202d443e1e185dca10b5374a3a507f8d7a20c27cecf9d210a443c2f6911e9f3b3e7483f85e7210d3e762f585e9222139ae735817f02f639fa735ce6b03023e7276aced51c953b967678e3e9dc7006c03d4ed99ca23b640be8ee89da73b4c0be8ee29dab3b940be8ed49d9f3b3c0be8edc9123392471f8e4b095607641d18403112139a673e817b1cd12a960bf8f9a8efb2a943be8a9d0c4a2a827bcca9d146e08045104f6383f207ec5bf4aa58c8218cc3168a988f5b1eb459281f9158d1eb60ff81fb15491df631b863118dd07560ea877d0f59369e7bc8da69b4b36940ad814f1ee53696ac98da49b4336840ad8f62ab2705446fb4da19ba605446d04f7982b6053c7bc4315846608bc18a91e8ab234624927558f86b20672ac5c4b9294d560e0f38601045d55fe2a98176aaef17ec35a557592b204c2ab9c2a50fad55ae1d384a307d5559606480dd09c5558e25796deaabf1c84aa5c57d0b911f2600b87c8a39349ec9d683349d873b0c8e48d8caa8304042e4479983b6098c3cc47c9805a0f723a8c7c90ea154fe025820eaa73040421f84e72936137c2578494aa571c742e45161837e4582a92c1e7056608b2a87c0cb22f1541ea2682330232036c0a3524d81fe4932a80c049234d4c96024813480174c941f5800b001e084aa7dc2471b15537eab482cb29bd53c6158927122d54b0e20492c28cd30eaca47458f8cd2163c38a54ef857608caa74c59b2bea15aaa72c3510ada15c425c83ab04da5bba108c059042153862ea83f90c390ee6357856d0ae20ee4a475407a80e1c62a6cc4b908b1533635986ad0a6d2c3e57e8543161d2b262a78ac8a95719949ef9442a917131c1e194878d0651cc2ee547989f6147aa36c84711350d960da83650f4d51ae2808538a43b55a490e9550a8d31ae4ab147a781ee127c3d349738b9e20ec42589730bbd517eac98654a8bb461cb8d538b88f24e2aa2dc71d0dd9514e14c952aa38f1b3c8e391daa89f475428851c586aa0d24353834b0122455432e91c48eaf017c3ab544da3d208c21e5c46507954e7e25494b6a60b128c1d383e89d8705540a78ec2a2b715dc9cf4f63829e3d8a847c0ef00e936ae0e88fec92d3549444b493b8daa253a497c135125d24de07b8384924f0d541a449058256512246fc54f26091aae20391068caf1b544b48657124e1b5436e893b05c62f54847465792d21b6436e86ab01b2035446f8905126e4c4c2d385770cad24d62c1851e920b25a436e86d911be1b7406c80d52626169c4c383bb120a15dc3558656920b36ac49a48df91be2474482915b10e644e4989858b29c525a646f896900d2019c00f80130a9e04d476449698daa237c034806712d253a42a18ec8a88f052ca83491580d601a4354c6b10d520c9a46fc91511bd1cde39b86e092f320dc8fe93a112e75e9c0f982510515245648a897303fe53c44bc86412d5550de2e688971132226c41b88450e6a562aa16c6db0c4150462bf9572a2131b348844951815e2542495c57f1255503e39094869d5b03a4756403d81ce00f28a8c57522a105c62bd8170930f15dc4c353f38d7e57129dac2ef2a71124611c94fa891f1244383848e912317b444887f6a6f720c444587cd23825ac41c2534b8d7a579a999c6bb10614cae16a82d301c14c8e024807a87b7015c1ed530b84b20d2a982c12528a54b26026807ca553023c991529f811e024c2b84c5385b638546298e2ea52b050c29c8c570a6d4a4e0a1832697eb2fa45fa52678d660c9291ec6ad2ef10ca6194876a803b0d540478091019e0344965801ca41303e405a51f981a255d28e4c15502923692412c57b1049184630886b4a37b0d64985505589da145a822c6db0c391866822861920a946ee0d0819d021e4f42412c825120600c28d8c03102de5bba8c8c6dd2ec142468298e2f047242428bbd7532b05307e2a78c1ea2a316649a24ec59d8a36eca778d8ea29b13d4b3550398e2640e2430c6d910c144c60478091069942861ae970ca1331bfc0d05025a13251a4812509fa14242bc1328ea4a0a3024c898502b83820d2274ed02b213e3a741339032a05740ac13182691d2d40ae74582652055186638990508647)) (q (ReplayFast.packedGroup 6 0x8ecbef8213038a268abefd7d91ae203247288e3b02a238dc0db8e39054a5f6c72a807f01ba17942f58e4b086a393c340916b1c855f760df8e53037a1c4c72357db82b635c48b68e4900fe10dc21f8e4b1c9e03d439757d99ca2056c71d57d784e60b62beac0f10ead5f4ea9297952fa338dcbe7ce3b2f9b054472857cb886e3952a5bc49d100e489ca5b57c9886a3b8c8af57c78cf6393a09fc67d1c8501863c687eb2a51003621a8e4e80131a0472740078366018417e80070fca486c3c3800d0449001e0038009027d069e0d381a91c6e0c7472357a1af42393a903d20700e95f1672781012f8738ec6b8815b1ca15f060258e3d046e158472157bf886e01fabdec4370c0e4ef41fe57bb802a024c06288e51c9a395403d843f1c9e10dc8c18e4aaf73019c07f80e0af6f104472842a181120a843f256f3a40e088a93ec299053e390c93e8e40ab071a0472a5183af6a03d4032849b0116019cbdb8e432b065bcc3f281a9035606947238e531c72023c33f8e570b8e460abdbd30327ba03d424d8e5125865bcc4035583852a0a5c14c829d1c8238fcac18e56af6b1004724804d07fe01f2bd7c3eb0bd639520f4c1e703be0a24bd7835703d25ece1c58e4483d3079c0f48346af5f079c0ef924d05115eb67208e3d1c860a24131824514355e8e033927724f638fc44892d91c815e863408e42af2f03c403a579586263912bc9c4ab07dd0ede25c83b6af230c3472241938112064a910d2212f1f19f472a5747847e08dc11e8e551c7a35c433f92211c9d558e2f684ab244e1e1c1f5800f0fed4bd62399562800317a4ba3800100124bd2207c1bd028e005c72884090822103c7278d7122ea3952bc5ce3b034a4c0471c52d9a5b23954bc3c23b235638f296cc561086e392c9818e4901fe022415380630bda12ac1d18e3b1c8a4b64723807f07fe10fc1f5911f1c9d5e16472867b0cfa393c72182af10e15e0e2f683a309560fc20eac7a906fa06a40ea54258bfa50928b9c42f22e55e061ad80a303412f0e5e18e15081a44125e1c401080e389a5b4cb690aa22f0abbdc5490a9e30fa768c5d11da15c467f68dbb02a63d4275ec15302b2056c75e4b0f86a65c42564cac9161d5dc636e8536935b5dc44d6812913515dc60928127155905b62bd816caecb4f7479a5761aec23cfc2348e4eaec311ac2328e4caebb3224b238c8cae7b5cf469c575980360ff2ba9c6c10672327a09bc04f026d591e02986c32c8d5d4602b8136ac8f0eacb235747854e09043a945418a822a42ba1c6c1067232cab9eccc319655cee6618d6aae6b330c65b5733ae6617a42f58d54ae6734442f38d06aba71a8c35095d2ae5732446618c76ae471b0419c8c8488f311e4af0571b8d820cc469d562380a6588ab8cd719208241dc11c8e06ae335c64120823b1b9d5c6680b82471bbd5c468cf81b9068d271e4f88129138d5c3e5918ac504022ec2b86c23b048237629a9cddd202b3ebc1208db49bbb091c11d8db68ab313b49a985589b9337240e881c9132d372652981c71341033e2d380cf01c126264c48ddd202a37244c48ddd202a3732b85c10126455c26512964114a937764c48245048e08ec6ee4dc9847e3722ac5c40d0802385a2b0c0ff00fd11ee23d85612b1508461ef802f04215c1600c802f07bd5c0e27696e0abaf13d4aeb56e3899216e2ab6c12b23a14b360e39143910e1de40c24ed99ce63b62477c1252ad9239647288eea10b4214aa748efa59a23ba067c0d3019e024c0479142a59b03440678623004a215c38f96e301221bfc96697018dfa1bfc95456fd84ce099477854978d76525a8abc65d22ad51160f982889eeb3f8c0a78f749eab188c2098f549d9b511476656f59cea3e5c0bf8edaa02b0904124824720295bce9139304add70ba48984ed582fe39da6c2cd851b0d39b67368ed4add338f42ed8e48adc7034c0678093011e1b54a2d86ed0dfa450ab67c71f2d9d5b7e91383eaa23f1fac88f56db8122023cb6956d98122023c1a9834aada70d441a55687814e0d4c32e82910526096c08196870061419e1a98275055e0d340dc80e08c7718ec833567b86b659eab64c49709260eec2269386ad8b1f0c1e884f92ba105d61a9817504b65c1a0bac03102ea5bbab61c1732b1d5ad614896b181f602caa45c63529155abe64996af1ac9599e20684192cce354ab57c40d1aa55aae319862d16f55a8e1e38a28ad3f1a9c3829130ad2710dc29c569181e203bc693422183b208e41105689a5020fbab37ca2f16e607ec558502b859640aa95ac059256a0f7a584d6972cde2c22b3fc69b05e559a63608648ac3f10cc32755f58d82193a661d5f50e061c1437c86c1029a055c0ac961f0a92153c66d8cc319d231ec19c8335061e0e6c8d580ff19a201fcb34843f0b9159a63618c3f14fa07fc5af561f82b2055c090961f0e061c14b3f81a0ac3f59a4b0f567fa41631eab3dd32b073559e69409304acef162c8e9566b87ca14cab34c6c10a9204a409389caaccf352c02c9622acc70a9c14c8d2eacc307646b1c299043d33866738d6319c159363f087d89ac716b42d88d62ac8f11fc1f05617888e1124b0b963b890e4c7298dc0eb260a119c98d56378d822dfc0958a04ac631734a0f562b8b42170ab12c04d243d588e361921e9883153c620561f8d821b0c5b3812513e9) (q (ReplayFast.packedGroup 6 0x21c0088025003e001c00780e101c64a2c3b6800b1c9a041c01692d0835f154c230400b8326395c2538025003e001c00780e101c6030471f8063022a38e404381170022041c0058e4b023e394c0d8920f2919002e0c98e57018238fc2f6800a8327003c33a400b835e009400f8007001e038407181931c8e030471f81151c720044251800b0427069471d400b810e13cc00582fb081d06be012801f000e003c07081931c8e030471f81af1cae5d1c7218e45061e0e2c83041af804a030471f800f0ed6395408c8117192e509433b400f801e064c72380c11c7e045408c83cb07e2393c72b84b3095e15cc0d782132fc635c2109ce390796393c2578e4d0966394c2ab84b11cae38ec0798e4304263b8c30d42139c7e0f2c72784b11c9617b454541afae8e390c9798e44801f064c723800f1c8a0c3cbc5400f893203340c98e47018238fc03181151c72021c008801725161d6c3f2876d2406489c0d78e57067612dc2578e4b1c9e17b4109800f0fee5d1c72197b305b9084e24c80cd07d621bc109433b822a38e404380110932030471f806325161db40d78e570fca489c0668107002e3934a468e53097a12cc7258e4f0bda0e9c93683eb042735c41ff807a835f041c0d74193822a38e408382130c2a1db40c981af898212ec729948d1c99064e30a876d04260fc408a8e3906ba030471f8119022e00940158c970e5a179430494251c9639543b5833b035e0044083802d032605a42518ec78aa61184726476b800e08fc1208e432f7235c2396c6770425185610983f1022a38e40d780c11c7e018c0438011003e0094003928b0932038430a8e530e5a12742988e4a8e5b045c10981151c7206bc0438011018238fc03183f12516009400f80070932038430a8e530f120d740158e4f250604047218d71047a19dc2f287830675185624f97c487e3007c012800701c60f2c07084b51c9d084e00f8025000e395c10980e30796038472784b30c190cee19d8e408427395c08a8e39035e030471f8063010e004430587e5244e184472585ed2f064c441f88e4907fe003c10992c900e635c2308c5310c1b1c4c729460b822e045425684ab1ca6047c725433ba972097a060d79501810aa630686150d6902fe64b80bf1cae12ac2f280870db21ad42fd8e5508265e2c39640c1805608b2008c011052a00ac11680110182395c15497908183009414a801f002200b400b802b192e5b9c280822f017f182c30840bda97244ec1a74011852a38fc1538e570cea38fc1538e570976393425f8e4b074e1304729801f2456393c14f8e410532390c1528e47018202fc05e8107005a005c01296e706860cec71c8557291a1dac3b792270ff247947248ec71c7a076400880391ae24c0cbda97aea4570a9c72b8007096a49f23eec4a105521f92397c23d211d19ae3338e4b093a0f2c33d8e551ca219ac38987dd0e5e391c0448e3906863902150ce491c960e8c24e806501260ffc1e58007097248ac72b8e3b2462019c07f97b924ee49ec1578e3f1c82391c2f681a92dbe0a82918c4c3088548ae25c84c3000e0ac4bdc8442a2bf12fc00382b12f72005447288811ca942f607f925a9dc710fc081807e90470ac491847dd879601949818e3b1c9206ac200922a8faf0a8c85e4597820201fa21dc007052a0a74bdc8e42838b08ec11f8e3d22de390a003d7d91ae2001c1ff97e4800f394421d8e4f000e127c72981bf22be38da003ce3b000e391c0de81a3af9a38da003c43b1c9e0f2c0d180071c6e06fc0e28e52800f530c71f843b1c9e0f2c1528006879703d471d41a38bca5e1c725843b1c9e530c71f97d91ae238ec7718437086239547248e510bd216c472b97cf2f0e392c21d8e4f298638fc03181a307961f7494587d71046200c26784630a76154c2d285971ca51f76bc38e4b0762530c71f82a51c8e06e40e093ec879710ec72794c31c7e018c0d180db1c9a5d841d284cf100e200c3ee87d707960a7c14c8e3d1c82390c0f0827304bd3b8ebc38e4b01ba032477183fcaf9f02240458e410e4e3932bc3d4c31c7e5f3c71b81bd1c8e0a940d181b71c72021c21d8e4f1c7603d403197dd1ae2103424e87e5244e037406d9786afbb5f74bf252c188024b02beec43b1c9e1274be78e37036e38e404381a3298638fc0318e3b01ea06f472382a50fca489c06e80db07fe5e1e1f793110bca19dc72b41c5838a5f7472b515f82a238ea21dd4c31c7e5f646b897e71caa5f8472197871c76394421d81511c6d10eebf08e432fb235c421d97e71caa530c71f80c9037a46ac7238e3d22f20a940ec801b22be087a21dc78d0fd65fa4bf38e552fb235c4a618e3f07fe10d421d8e4b1c9217aca9457e1afce3954bec8d711c76530c71f81a3047e0a6407997e907fe10d421d8e4b1c9217ac1d1800b255a5f828afc5e50bd6457c72557e9afb25f946b857e7afb235c421f97e5819201fabf1c0ed1c75000612082a700015f8606094c31c7e17ac25482231ca606fc0e08e3705fa391a968d2d108c15f7e0798e3aa9875f44bec8d712f2a530abc8d7911c8d530e06480db29855f6e16c8e42985706f461541c59ca2032406d97d91ae238ec8bc8151003238dc72281c51c7e0c4c11641c59ca25f646b88e3b02a238dc0db8e39010e065c0649179009638f402681a3054a0764bed8e552dd2) (ReplayFast.packedGroup 6 0x1d561fb85348ea7049c9a8474d805a006c098472d824e04a44e146718ce227b40928b5c8ce3049c09489c08cd7024c03582bb2c0518562a48c408c2318441328267205e11ac81846118c2209a484d846b21391846813846b205118361a883988c1758142e9965e8c0b1c841ac83988bd738b471887131c1517a65e184191c39175632e84e28ae7113c9db855c8ac718942e6948689e718b45c044bf820645c225ecda72e21129e04b95fc88a30f447c1443ba3165af2207c3bb089a2542202c65d04dd02c607e80b087e30d5436192f687971af4b90433b8cba2bc215ec66710bd0ade32b8d24854704cc762421381e6084a150c1810ec1059e1ac839a800b127c07584670aae059c3b7876d0ff21d342288005013509d637e909884af03d4972425381f609d49f24225819608b2111c03b08325e5a110c56302ed07a60ef93c4801f138c00784e70cba46620d1d52523e60a42000c0012f85047e01c80bfacf201d2006c221001300e49034007a3d208ba000c00d0bca02fc00081e91c85000605f800d0bca002472580011cae047c72a88e500ce001c0d18e4f096a01e40708e4905760adc20283a31c7e390411f92ad0f05068e08f9582801b047c72a800d0012392c08f8e55034638fc2f580011cae2394033800703d2390c340823f1c9e12d403c80e11c920adc2028e4100c21e0a0f4c0091c96000472b811f1caa239471d8067000e002c15882571c9e038472683cb093a102c26083a71ca60fac2d79227100e133c9ee81a7809a45e20d1c0011cae047c72a88e500ce001c15d8bd1017e038425a8e4f03d21a04bed40bf823e3954006c0ff02025e82004c11f1caa000472b915f1c8600340808008801b000472b915f1c8612fc08f8e5511ca38ec033800701c20a5415d82b7057a38fc7208e47047e077405f85e5043e1e1c3d595271c7a1a04006928e817f000472b915f1c86047c72a80bf0011000608f8e55000217942f38e4b017e5f1a09fc07b277a5d6205fc1012f91000608f8e55027e02fc72780791ca2000471f81a31c7a08ec44841a3817e393c09f8e4b0956047c72a80791c9210141d183eb0fd2480c0008e3f054e069c08092211c86068c720878325b2391471b82fd1c8e0abc85e41a78202047c72a8223293e08fc11d8e411c8638f40d1c2ab2fad0006000897f027e392c255811f1caa02fc72780791c9210141d183eb0fd6019471d93fd1c820a8c11281a70eba5f7c72193fb034508969fe8e41023e3954a9d952d1c860a2471e824504c62872000c13f023e395433088e500ce000430d82250096077c01885d50ce10896330811f027e186cbe981a284270a743f241a3823e395405f8e4f00f25ba471e813f1c9612ac724840507460fac3f19219020223940038e412f5a076c93b82ad095e393416c82610fad04fe09f84b11c9e02fe08f80be827f047c72a813f0346390c11f82451c7e38f40e2c1df2a7d068e09f811f1caa239421d8e3b00ce001c07f927b2f7249dc72082af1c7e02240ee92d91c8e018c0e28e37035210d417e8e4f044a0f2c3c387dc827f047c72a88e5000e04fc71f81a31c8603fc93b41a3823e5e3a09fc11f1caa38ec003813f03525e14723413f823e395409f811f1caa239421d8067000e03fc93d97b91c820abc72381a305fa184471b41a38f061e243e2836906f61e0c3c2921903ba094c13082d6823f38ec0d1811f1c9e064e21f8596823f38ec003811f1c864c0c07f97bb0426095c0c98e571ca612e42988e5105425e8c8b78e3c842738ec72691830426392a0c9c58b023e390c9818e491c765eec0c984c3000e095c72b833b086e22041d88e510b825ef420a8a632f8238fa19dc11f1c864c0c3358e4884af12ec15897b88427047c72180ff2f7d047e0008007192e047c7258e45086e01fc0a3807d019a14b4185801b111d047e08f8e49034b013495d41939c7616c4728411f8746100424e8e451c760004003814723f60bec72383e90fce1f1498740c1893a100494240bf8cf63952038c3a922e5004608192e91d0e197416c400f89c615fc273400b8206208a000d7d10016000472b82b7022a0af408b834e800302fc3c2800b0002390c1568e3f00c6045471c82ab1c82077400780870022182c3aa80c11c961fdc96c80711ae1030600580011c8604541578e47022e047c30640bf822a38e400580011c860aac72082ad1c7e077400780df0022041c01692190ed2095c0b486531d8d000608c81170056325c0008e3f017e392c1548143046102fe0008e3f2fbe03046b8802b022e04640c98e45022a38e408b8119002200ac18980bf0461064e64b82491caa391418982310c0a55da060c00b01964b5a000d7472fbe003c00580df022a38e4043802d0182394c25680011ae2064c72581a50bca17a4be583fc834b064c72597df019642ec71e867d2f964a3a0c9d7df0bda42ec71e867f2442393a000c00f00c6045471c808700221f94913875b2406000472585ed29961fda000c00f022a38e404380110016037c08c8117005a325c00083ff111e39542138e5080031d4c3ab80010bca00ec72a92e71c91030630597df002e03046b8867d0cfe39548ba8e4e8183003c03181151c72021c00887e50a62392cbdb9562801f04541098e38801738ec0c98e570c16045471c81a5018238fc03181151c72)))) (q (q (ReplayFast.packedGroup 6 0x178c2a68b76a447178c5bb92a30e3e2cec0e88645146a45d631b900ca2e7066413851458b161b1c38c50998cfe0e127cfd5e30dc12bbe33082b4910b159c29c47198e322df2428c1d115dd1c6638c863714691c6637a8b81146a21445b2871916961aec41885e316ee1334414854d0b651c662f18b77258a2d6426493331052216c43a88970b6e1a2c38c837d06ba2cec8b9871f24822e12428c6bb10a219848cb48518bc62ddc9ac8b4b10a2219484c84c307ee4a8c322912d0e3e186c224867f249a431a432c5e30a862dda428c5e316ee150c2f18b770b663e7c4168b850e6a4a8c345871f05962cea37ac6bb110a538a2f1c6f50b161d4c5c291750bc62d2c4498b81146a480c5be45e3a2ea214459491451676178c51a82cb13921d4c5c281c711022d642bf871d2a8a21928a2c75323c62e12428c753170a1bd451a86cf10a22df435d80730e3a162c911922106ba1e3c1a891730d7645d43a98b850e3a1b04127938103f6131c55b914516b1214637a858b10a22cea910d33316f945d63a98b8522ea1d4c5c28df38c46516a2f1c6f50b1637cc59486cf0ea62e1438e8a3524422e044498b4b0c8648c426192471676496c8b9835d0e32225c41b82c7156e0afc1ac8b7d096616043608921124a372c136865d01462d640ce83c3068651142f1525b946a1d4c5c292211702224c5a586f50b16190c91884c30e3a37cc5949247167601cc5be84b30b021b04345885d10b21e4489c824f23b607ec1ae8ab702ce4d0c08185d4a48f553c165937f113537ce9108b810ea62e1438e86f524622df425984c3146a224c5a586430b021b04490892523c62cec03982cb0d1621743c8824f03f62adc1aa82e9268619742ea8b5901465e040808103078606746f9816f07b2146cb4e52318ea62b845c252218b021d4c5c292212457130ca9552218dea162c3668667146a18c441552038d9a460e333943729c544d6390858106b24b1c30246e3a7b21b8a3a9d5e328d11bd637a8a350e3a51045c24737a3760a4a399c6bd0ea51bd639986f5167647944e491830e6e2e142e1857d0afe2d940998127240644ec7a08893146a48845a583d916fa04041e29134a407151c5a5920316f9488651a913b11262d2c03f80731b31480e8f18b2911262e0451a86670b9a392434147378e6647944e491830d8e1cdc9018b8127ae15245b28b7d2f12408a901d18324065bc42a88b4b241f0fdc36c84f50a65480e3638b650a924cea39bc57d0aea2d945b7854909da049c39b5183a306578c5c251e58b02170a8c1c6230dda45d63698a350c622e0237ac37b22ea188caf18b850dea1bb436b832ea2eb460c3999174a307071c2e18581139145d651a82cb10c945ce15f82c707360d5c55b473389861ccc5b2857d0b7d457e32e9342a1f7197455b473389861af42df85810afe15d44e48b5916de049c39990faa2772e0433786671e9944662e695dea1f713b428b83c716f942f635e888aa13b19145c0953d1469426e1658a34a1334cec5c245e98bd2444a84bc12b03092b7e5a48b2d163a2b7c5134f7584024e823c2c6650cce31ca1dfcf751bf9081625a84e6824708dc0ec806304d200fc0428785077e1d243c08729253a0814173812323a1425636c8538a0c3174c33685f082db16940b65057812e452413847f9858e1fe2817c6bb0d7a3002814c66527be5222813cc070d05408e3338562a03f166497f92f50b81405629c810d21c54016318978c9f8b0b2c15e4f7fac325542771c1ff2c32231a763cfc71ece053c6ef4235857208d272bc2cb24fd3956ab888349ca70494b964e518b9a1f12723c6bd26a12be627a93610a3e015c1ee802d075e0ea42998539037e051c88c93ee95a3150c5684adf86be537a568ce4715a215343118adf0c8a2bdc50a8af90b9a1b3433394370d0a538c42e858b0b1a211436a8af31cc613f4b354e4f8d72491a726d381106216c4b5b4ad18a862b42725c1ff1c85392642e88452bbd2b462a68adf142a571c5688e470c8a478c57b8af9158217343688219155a07fc46382e3106a20fc3de87bb060a053417b4e478b522b223a8c04107921d4404d4e438d7e21b437b883b0f76390a722c201106e1ecc721d67f0bbd39062a7934e9c7f1afcbd84e3d8d7e5682426c66510992766092812913b138ee3a685d9237e528271cc60129dd384670984671c21375672e8f7e94bb29746ea8a729c6f015cae083de84cb025413290249c672d1c6f3cb3f1bbb0f1c5a04dd5a7f229741e08a6494bb29749fc49c7938e049c0928b629b971c84a484da78a76369c2214db98e161bfc2e14da7895e11626b8c19d009e066a692c4b10a69325e0878176988340142348e8495e3013c05948918b1a4e8a2adc58d27ea156a444d4eb11112206263886490df21bc4408db904723f12440c243046e36da437cfb11b6a08f47d74823809601f23fcc6370cce4f34a9e47f78d7e45723f4c7e9212e416c11c8e348fd35c346f5824720451f9e3f387e9202a1fdc2d794ce8fef407c1208dd48fd33774123823b1bce16bc6f147e78fce3f0482b85af209d1f9e3f387e904723f4c2d790948fd3371c2d78e328fcf532484547dd96d628b4557953d16d91f161e385dc8f130f5c87d476f8dfa125a3b6c1c723451dae1ad819a8ed35e6c3424761a276579a3aecdcb068d) (q (ReplayFast.packedGroup 6 0x173431285dc9c3f015cba646ab8d76566a205c40b1c521aac88b440ba94a102c70f4b7796ee0bd434e9598a70b16142934ecd8caa1a0a5edd38517b5399687e85870e12125a584cb092cdd05fe7328ecc82f705ec0bf817d1dcd05ee000817b1d0938ce7198b6107822d52732d6f5030205ec73253e58df21c0c2df53df9a76488e9119493295218dc535512798ba16346335011a02216c48934e8984c63a2282cc353052539be042808b1cdd15962b284b920b14f76174834ea2231994888519186a60d1a404c6dd0a7237a43598bf4813b126c23384cf10120272809c3a320252fd68c88bf4a453319c638948318b9404e03284ab24513e3635a8e5f8a0a140c0184e5da1da19fc8574dd59cba375472f846b1f19296e51082c914b5400e80990030bda3f4a9ecd2e901be4d629ebc11327fd4de62ba9378a79b1c742df429f80a2083a12ac1dd053e09527e7c1531f9d4ef603a908d006e00023aec6bf025624c21a7c75d069d12ee25d845a827f10dcbde8607005e04fc065822e8cb3024432c53b7881a514a9dac0c901ba139a32ac4650ca94b3e36192cea3bf0d441a3517fa3be45fa9d0d3a120124e8e2d5912aa74316b4895538b89fa14da9bfd6fd00014ddeb73938e8fcb022414b87e4a6b3040c2734af595a22bd29a8c2f92487490c127534ba6ba555a99dc3c72be61f128d0d1a12ad10c46390839f0622059a98cc0af0cba574298ac4c3204d4c4631b8e4aa61f150c7744ee38b9a3b8a981d42b28654bde97b976d16bd4bde2a6854316814bce35d963ea5cb47549ba52d98596591296bc6cb11814b46264868aa58f0254a2252c18752315a95dc0792a714ab60e69018a07b40f4857823720e54a2e2e995dea50b167c2e1527f838e061293ecebd02ae360e0a88d82a4f308bc9fe82ad0511496e89c871b249b199418552458d7a5ae2918c6652845488e31994a8a44319244c451e5838e3b828efcc571bd1474e59e94690c662cda8d8c3ff00e945962fc92e6827313d48b28138a30f057c0398a8ea12f5a6c84b514dac3a049c0928b6691bf0b8c46f51459052214289dc1250e661a748e8512d9dd6511c7ad51218d7a1afc598510f8d7a1afc5154c1f8a92307a5fcc5470a862fe287dc6ad0a71418636690608817102cac550f98d86575a87bc57529d1240e015890296cb16045b250cd894654521c7c425071d42f639091e4a13b12749604abb8b062aea84dc08d24f1423601a94749fef1b64a7044af895e4e2a00ec02900393f1638e94109abf13d4a864bc381fa58ea5c2c4fd2e292e062008ff696fb0d548d843b1876256125bbc6bd23152dbe0f393b49207005c4814b658dfe4dda5acc6bf2d292d2e2ba9642967703bc98c4b29829a433200ec01500390bae175968e95d31ae435f8b70956f01548ef4a35826204cc02b89869393014c1d5847f07b90e3e01c82472f2d08860dd810f032208821c4c389071e1c322b4c569230d17a62f48bc3082210242018e128bd317a44e4841d082a386a4e4d0f70846383a2f4c5e921f1249698a90d8924304bc0968c1690ef10fc21e95168ea70eecb18470f857208ca185c30b0ea62e1237ac58d23a5178e15f84c30d1513ce57c91ea8617178c5bb84f316762df435d830b1696133431a887686172df4185922309e62cec3879221112e210c5be86bb06162e0433785cd0c4a199c36686f5122e55a42f785f1225a162c594835d07ca08543758ae890ef426c9c0470f8e1e0c2c2798b3b10ae188c43b8b4b25462e045be8a350d763f1243bc5e316ee2d6426484f316760ffc26f8d5f2df51c3e3878b4b0bc62df435d8b7709e6584c59d470f8e1e2df435d84f31676215c3118645146a2e04165886d2c624e0441d83bb09864274a8b8ab6905b455c13747198266049c774470f93922df435d84f31676178c5bb81cd10621f3484d83848617178c5bb854d1696150c5b292c516b213242798b3b03a20c2c5b7858d22f620b44198a350e6a1f5416583830d0e1c3c38c430b8daa1b042f18b771242249427e88770a862d949629373130e2d641dd83d509922df48118b8107ee191429c90150de60434185914c90ef178c5bb854d1695219616596b88fe70afc0b344f390ca2d943f984f524622d2c2f18b7710ee2e1435c92c516b213248a2960f170213cc7cfc667284521de2f18b770fe648c45a5886516ca4b145ac84c909ea1b0c38f86d50dda478c9518b29146a2df45c08219289a2e0433786f50cce42342c584332b11219643287f38fe63e7c5c247f390ee272485e858706b21c7c3f992a316fa2e0451a86bb272e197492d8ab68fe75b3c43b89c916961fcc5b290fb249a2df287dc5e316ee133487d87ed105210ac2dc8155269543ee2f18b7729022df23f9c5e316ee2d2c2668877139242f42c383592d8e0eec5be8a350fe643ec9cb50bd96b259c45c296cf0e3e178c5bb84c9217a162c38c85b30d261b344148b81106e4a8c5a5910f16f942f65ac9671170a1c7c2f18b77099242f45b7858d0b66209c89c94e317024a8c26f9120a17b59c45c288771392550c27e95e12b113e7e35c95e3248921de43b9221105121de2f18b77039205e42dc84cd09922d2c5ac92c516ca04cc093913b170a1b1c7cf8877217944ee38f92a32275496e8c6953ca49b0eec1e296c716c9491e2c6878aa463) (ReplayFast.packedGroup 6 0x23ba7c9c37301c13e363208a909efb19044d14f658c8229fa614c4ff18513d7672e90e69eb31994b7b4f03a896278a761c57d0b853b062cc938a9d7f15fc2e44ea3866a35ea750c35b015e161c0ce4e9fa44651a272fc72102cd35eea1e8d7b217922962c388a4817b02f41954e23ab4e0caa708c6bb283d092e125953c9c1720d442097a69b5b13d46144d95838e219227dc4fb0a41122e24596c69afb36b46be846708ca3a7a6bed0d108d63a8200fc01f1b2a11942358d7c9b5b3a8c870846921a5178e2f1951691330d6c44c4da5a5360a2a6d1d189278919660dc819a8027004c32c4809802620226d0c0131f192fd60098bf4956f004c55b4d8580264dda490c013124135ee0099134982f004c60b4c29802630a2005c0130015331e009906698f3004cb3d4175802605d261cc0131871033e00980ce980b004cb434be9802656025bec01323912bee009920892fb004cb83497380264caa4a9c01329c920960098824925f004c5be492380264142136c01304d924760098afa8903004c240491980262fa226cc01309b1245600996e69217004cb77490180265aca47dc01325bd23c6009927a91db004c9e548e780264a0a070c01301c1238600991408063004c01844fb802613ea46dc201275e3ea2465cb452622298a464c1c7070923162279496917f222c8e0944902424eaa45cd15f014922c622692fe91531974ae448a586b602bc4a8819f089a5b0244cc65d015e0a4243dc73512e61a123d2c2cb14c9195e08b91fa86fb443488185571f590c4642d9744856f0f1c2b141ef980a07bc60a420985e204c2036cfa92ede5d12034c01312464d5c12d8e5e80cf0f3c49a402384561e92010c10324ed007e7088d7a80270adc1be802100da01a4aa693930daa0cb498985390046162c27580131196231446488e711c2538c2e68b591131004e15b802100464e4c31180131216392c4a9401386220824009837d0042007ca7c8135056e553419694c700d2019c44988db123a25f409481ff12310c461048021056e4c4c2c593930c460df4aa6832d0bca1b348c195048413004c010801f29f204d403480671b463b047ac40d987460f22010c0d900422c2c47040d9804223b206bc6b321f501ae3908359073d0086010865701ae0cd41be806b00d20ba41b5832a81af008432b801f002653d449740d5846e31fa063c65d08b502ce10c86312229008647d80b301aa036418881210042004c10480d7018e0b6445843118042004c10480d7018e0b641be801f10f60d6418894f5026a36b4a698e0a90f700840098209003e229409888a903f2382a06ac37d01aa007cae1960081b323ec1be80d900d601a403394c710f6466435386a11c460cac1c5886f00d601a40338ec31172331c11e8c789173053c0a48c7690f70df447d887b04ee4eb243dc37d0e4223eca6380b310f60dac0b348b180d6019c43780691b4a368476482371d8121ee03580671312192445f88b9115207fca4295231161036647d837d0e4201ac03380130042240448a835711e21c3406c887a91e31604478491581ae031c03580670026008416c82091579240603580690d4e1a8419340d9922a036406b806d00d6019c14086752e3250b432448fb80d2019c31dc335097902ce47d83350c7623eca638013003e05e4098806900ce240405989199d7e36240a78eda920305e49b188b08167004c1be801f02f204c4063806b00ce240448c80b30cba466463b8239195d2466009837d003e05e4098890100d601a40338919275a0ba41b582772bce488248cc37d06ae01ac034919905261a9c3509254920305e406a80c700d6019c00f80132b8615fc05980011dca08e46c248fb82f223c60338069003e004c0988ec48c773e4c0bc863b01ae031c16c806900ce007c00989012a2623c231dc0d7018e0b6431d891900d2019c00f801311e30b1c7ae8dcd0262052c705463b91e218ec47d4e0b80d6019c7768d89047a3bc26d6c0d7018e0b64035806900ce004c01082091b5a3b0c4374d8d9e06363411c8ef09b5b0b1c47842fd9b5a0bf47054da380d63b047874d938cda44da474c57726d50df6a6388e906fa019c6c98dd31efa535c6fb4d939b460df411e94d71b25368ea7b88e980d2019c0108da3249e49f44744da3a9ae0df4035806900ce367e4378da502b605446d082371b45364e1be806b1b26054c819823920c9364e03580691eba08e47b24bd9a6a63f046e382391fa524ee1aa8d92919f484439e872e8ea7154c22c437d8ea6008c1be88e7127623b4465c645119d1d4e3a980d700da01ac30d80d90ce91d4e473837d91c20df43a980d70bca036433b862500da01ac801437d81ae031c16e8753119601b4034806717b2369422486cd0cce18941be931491d301a40338ebd1b3e05346c3475397b2238431188e90d7601b403386631062216c34184c30ea6110a49dc93b0dbe0ce27bec06b00ce090c11b8de495df20dc3d9967f118d253e17192d692970d6c057865d0525252631289488707402c1c149498b9a507249dc06900ce12f243dc20f15791ce62e6887a85ff1ce417f48cb919601b403493131bd2162ca798aef127524f61218de4919724f40368069262637a42c58aef129e4e4c38e92a30c46232c4a5920312912bbe57795ab12952bbe036806b1efa56bc3118aeea22f))) (q (ReplayFast.packedGroup 6 0x511606f95caa88313fcaae54378c4a21ea6d0c0cb019a19da049c01b005e024c6d0845ca85b5ad4145512fa25e31241e083c5186544be1e183c5184529ae8978a6a97d707240e38bea8de31c74378542b880e3f9a3c7c78f1b75507e9809273069150760ad8ff0a823430c8458237209d4fee1d98538a7f354c41d488728ab316342ac51a98cde46a2832d0650a6d46a6a6d90f0a34b1b6460b8620a32b17242e181030966138a084d1a921c600b4a2e400582120012896c5c90b821684ae15107812e09c20bfc17f1ae53b2e11c90889ccf4fe45514ddb8db2469480a4c538752465230fd12d02aa053c765441ba20e399c213841b0842384a16dcc5305b6187c6ed4c2990c230a40184f319e623cd42038f3aa7eb53b46cb4f33aec25d9479952499b1208dc6c551079cce441c20e84151c51441e70b8423220d23de47b854715f9419606e87a29ffb00b41ef4a71899a131c5384f859ffa385c0a78f849ccf41947338417083238ba733ce27083e448a535cbfd099230420f8c4e110e1004e0f880130c4116eea348a6a82ff05fc11c8e668a97152c2dd510b80b20f72806d07302a63d9a2ddd0db0b7638127cad00d1c5e053c7ca5065a21644142128e14a03b49249e4839a927b24f4a818dd3047a40ca49ed065127a407286ec05707bd1e3e3c78fea84e709ccb94502789624d625edcbdb2885102e01b803500010f9e1f3840a9bb70b6c6ed4f81a6be56dc7c04bff97fe4372740c665204d249649293f51d02380a2a5c54b1c061024700454b8822152a86ece0721d2103486e53f994f2113c54753f5aa1610046ff478f88323f92127c78f049d4fb635e886d10760f142ee86992805392672496f6a7b715f49c984f526c21b54976842f20294f2e31285cd26754ebe27b8c4b075615c29d3d3c3182e30e29c8ce412cf93ac6232846b1d61431641b880d0bba1a6428b46dfa866431409086dea6f702440468290a6ef407ca984f818cca3e02237c44f08dd456e1a982ef04b60d345878c96989713dc625915aa6d71504a34535783fe582a56ac1c915a94d4e48181732eed4d3e61084c9187d4caea4d938303413f5e11e8fd6a62b545c491833aa5bf5904b8481fb154d178e2f1894aa59f133461652c3824e04a44dd49c3838e270a886d2cf038e57345f34e61a7224b7a034ce6100d122e62c388b88c730d5c31c42658d9a0992153c3ff054d03d607a92c28a37146c88640238bae008a481c02d120539be0438e6e957713e455d53138d7e4dea94fc6bb111530162c196c292a70314602466da53e254a279c6d509e5182e336860a998f023466352df8b065b128c1c637286d2e163578b8484cb18dc8c14257857e09920eac1ab04ad003611c800c836303cc0ea400583620012153c4252ccd000e1538002a5af1afcb1052c3893a4b0a0bad6d902e925f6b76897ca59f27740e889fc938707444e1529b803602b402b95d0a52b0eb4904c05707c146e636c83f709ea438a727c5411c9d2f1e1fc8620931700b41fc920891bf0fdc36c84f5202a4da2452c8f1068d1b7e1dd88a48d73262c9ca45418a82190431984e9148515062a088df0b0a13a48dc9257178e5aaa2a0c6df0a82237c32086330d722a6c41888970cca5b74ada858b217a295236fc6df2d764ea216fc6fb0dfe0a2a13fc27f05bd4a0e50a82c9149d237e9d386df0efa4a0c46f91b90afa13a492a528389d219043198a7f1346290c7b2c12b2e59237e9d384e90c6619044d18a4315221b2c46f4b9f8a9e2e7a2a0c6410c6615047b2527d839216e293dc57d24a93b96940956a9dab1b2c3648bb89ccf3b947338ed51f312e7e2a48b9ea4ef578497a8446a4af161492ac6d907ee13d480a9360a44300b4904c4ff21c5480e2b38534a3cb04ac28c4e9f8dbe3a7a86cc65d259d3d5619a86049c1f16847614dad8d8636b21f3cf5507ce383c20b8e1a97ff2ffc701841321b147260998000a3731b7c9115141a7b6282a89bc0fb15e1440e9fe9102a26b014402a81a0a22b160439091b891df1bec47750f785d25b5222dd2ff21ee116a886c113131d440e11782ad05150e3606580df09c90e1e1c3838c817b043408780bca1a7434c09850e182860caa869c6dd2529419e7028f2502aa3fb218ac2ad062941462279608a08b0f3448e500ba4ce001a313c3f518d102d66b880b52b1d05b627e816c8c2b1854313977aa007263c992844a9fa75a0c516476185d20dacb0093ad2b4e1d827e0c6c309ee1ad27d6d49d08893e361ba837701c13df61a982909c83161435789210a412e8e09291e4853f0a2c14f828e971b050c09848ef8e0e1722439cd5f07ba54c2274c63309d11b9647085c889d31b7c3be86df244613a436e88e50c460fdc36386e50afa4bb46af8963079a050c0188c1710e51b9627488ef0c822a24372957b14fd20260a188088dcb1b7c3be86df24460fdc274864111ca188c7be85810dca29fc97693611abe0f34490887312391b9636384e907ee23bc3208a890dbe1b92477c59928ad18361b5860c90ff04ec0ae46e58dca4ea2274c4e91f1921ce115904489d31904477887306d624ec54486c70b1a153c5c6867b09d121ce477864114aa07442a786410d8e390443f925710e60d7433e913912765464544487fa69e21fc3ea8ba30cfa0dfa477cf8d0c82268c36f93a90a9e) (q (ReplayFast.packedGroup 6 0x3c4c777500180324b827ffcfff2002370c2048dc4a003103420890069fff3ffc6df84232001588600584c10b893de6ad58ab89ec73de4b108f632d1a2ae2b13d2690735588654e8f631629399e9b58e6696cb070447644758b024bfc2cc8b6508ea16fa8cad1951cbd58762c284f2ac27150c8ea4c198cce3062188ce4506211ae60ff97170f42470441c96cb0d36231a180c6cf0d720c027d0cfa12c25586635d86bf168d3e062278f80ac2729541638ad6ac170cbc36b8338973f2e7c5d28543176d087614c8237043958263a5922701821794324476f8df61dbab01cc0f03a22f12aaec623272550de31b910c8247076409182371ac54e6652197731511206e40d81a0a5e32c240e892dfa5be5c2459b81f915ad440629c853509fa46727edc71f02cd3cb64d981c9161136466c893991e5936460ab815b1b213f6637f86fb05ae498447882909edf2bdcb138b609edb5bacaae4dc782a2054c6e342db88364bc416d4ec98cc650da498c6bf03f224c275ec6bf126139ee1fb86d920292de65bc854316cd360e585977a8b7b16642ba85bc88ef4ac49e2447588ea11da594cec91d7a360c59491009b073af46c18d869cb739ec7b78f711cb61f6c7b64e7b82a23f7473d8fd90fb63f6a6cfcd9f127949c616589aa81bf037c93855fd832654aaafbd5252a760a22533ca4b2342299a7fec0171ff957ce333806caa83482ca70807ea5a7550403f4ba381964b4a378c6d70de127965e589e517462d3240dc81b2649470e17691c2a8031bf4a00487190e21882946c4c12519513e33389c6a4531a54a274fa185960b2450d4ed7a98648a2738c4b90b4d1cde1ad873682f705ec7d0817b1ce23b5aaf6ce6b1db2100c73651d78b1a475ca1955e38af222a28ead1d526e9577e33386cd2baf162c41551d5a3aa50ca949c6dd25255756331942297f73fe42648bfaaa1b5434a8b55d18afa1b92a0ac4c32829573631886672b992fae1dd8beaab9b5014bb155cb83a22cda604c58d1811572635f8a30ab6f1af435f8b60a4cf499c29c55ad82562a12ad5cafd025626d22adc4ed0ab54b969729730a2ef545c19d83bb089a45daa45c1ff03f62aa2a2fc5cf0cca522a207d029081e517aad1c89912960eec15592e92a2d56860ff977ea88f162c29a5403a8061a64708537fad0a2ad27e9cfd32d0607ec557500ba88e137a190c6d70d82402c1904f1380024dfc1348f12a7eb04944da529385da4a4a798cf3127e9566e26f8f40ab3357dcaa8558ba946117aac2c6fb0e120e7a57dd58315f5387e2c2812f1c3e564aac1c12f07aa564a1b9c35906e60e62ac0c3c5169d55ee2a392b2a8af1aeca2b4e559caa445aabcc067123a0f5c0978526aaef4ae41ee8522aae30f14246556f8c4a2e0a603cc072e891236266848caac707b4a16555d85d24e9a06cd64d01b1555e2c286db26c20fdc09789210c3a08ac57d55458202125aa9cc25b2b894116bbf830a97eb1acc5fa4afba08a2beaa93c3df21ba2e72a91c587015655baa86c0af06b6161c9d5950d03390f4e2c380ab07a554660b7834caa2b49448465513890a4452a86c10f131d542ea818ab6aa0b0d0ca3b5503805e55e2a7cc285237553de92e911b033553d63208a88a9e70f1c28b54418cce44627acd4612b6e3d629dbd30126894e8e26193a2a23318ac88c53af8d8251029d0c577275d312e2bb8c4a89f308f49d0406789f2019a313c0cd0c4d4e8e2c593a292a7160c4a940bd85e202f29d0c49d276d331e2c593a08ce305e4338460b8d9a182a370c0fb198d15162a286e0a0af0b1c82b53538af64d4aa77c343281953b639083f104ef0dac13b93ac8dcf1b9c43e882f2dc5534619a806a9d9b1994766546989d251a2319c6330c82286a88fd11f07d1440e1ac94d0844f089c881409d81d6027229ed43d11c2143205ac58106b202d21fccc2900621acc1fc853ca1a713d49b08e6921a553ae9b18d5f09ea434e3a690d2a9d3016c018452b8dba14ac19254e58592571a370c12b285e568c3704aeb82562bac48254e181fe0a4a8b9d1730f6d2d1626396ff1689535e36c8be8844f4ff41138da49c47388ca5c54d3a7fa5d22783d6e507160d1a22dc72108b53bd62ba856c95bb3c1c6c882391de9296e56e8a5aa99f2a5c2a18a84a59f17e46f4404980924b3aa13c091011a03140689426a997009c01485d8a993482c8d5828e84ef09dc72f54c7934e29e404b8a2095bb0b2c56e54c3986631742278c709c17382ca2152f9a3124be2a60ca850c6e312213fc05104fd52a6331844f28bd5296617854318452b761638adca9430b4c3725457878e58c298ccc67140a07345f852cfa8ae45e2937c587263146062409180892b528c24a486990d2222a897c2bf2bd93fe626392ce83df44bc0f74ed38d7649ba620cc411ff127d657e8c23012e27d2735ce6b1da60002317c3c70c5d5246624854318cd523695883ad0bb1521622583f509c93bbe9bf8eee875f0ebc2ec49b183a226c2990c5cd0be12fae26193209363071c4d84bbb97762f724ffcbeb290a07444ff54878d7658c2a42cbeb13bd52065e595f9172951d660d8bfd089e3032a2ec3c72b5a1f127fac3f30a69187e30f94c09c1b38347fa81551e5d515e26e85c8a8a710e42e4544b892e511eaea84949ef743ac7f881511ef550ae6dd942b1fc9) (ReplayFast.packedGroup 6 0xc2a3b4c30b0cca2ac459a8acd0d0a1da442d835d23fa0d4c174834704a25e9c5b94acd959a2cd2764cec910d9301e3688667180d2ac65178ab120db18dc5b94ab1a49a2ac451782c706161a1442d88372bba2dca603c35f180d3846a4b942308ca384257dc4f515f53e3631b8a2e917f1afc45f42719236080416482710d7e462c17c81812f55383630f830f1c1922967c688a491e3037c930810325d223c4b32506b81be4b52834d49b00fe4b24aa2506183f2490cb6545e38bc64eac1dd812126e1417e31e8de180e6093a1b2d117106e216c41a91390cce55a481194e31bc20d9434244f78cca1a1223ec4f70aee15c423e93a0a0bb03949e793bc95fb2ae40948afc93b327644dc505ba6222a3a822c50d217a130caeb503f8afa13ca81cd22b270140de2bf915ea02f4b1c9965011a2324e74a90500d86a643da7e7d52523ea0a2a7e3c12b09b13e9e50489fb089e27aa7c4cc3d0a8e3032711c2e91c453a9e9708b2a8e4f0bec8748e0721d63a9c851809308461c9a7b3d039207d3d7e1b794d49e230974b324f05ac6a51b48304eff8f5a288c506820114853b1e7b18cee9d1b3d8c820431f8e1a1a9c1a34007863e001a1e9c25907a5103e33285870cba103a71ac3f70db251ac8dc4dfba29a47226efc127024a2c7a49bc19d1ae20e8607e83a0808f011c40d45b9a936206a0e9c1d3126e16e26ecc35104b20db41a54dcf82c236861ae94ba9b37013c087818d0261340e10c8092998f3bfc78882391b351b7e27686de96eb5aac5ba479b81de4f0401c879a93ab049409489d5270a2e8261fc3b30a652d7e2bf95b8953f382411e90b294fb2d7c61f931114f9296e411954088771afc21d488f9f9e36da127c1ff05964ccc127480994c6150c52f480785920b1c5124805a6d60b5c1058a5b1ec60ce481648039c8641123facf5f1b9e053c7d94727a3ee4232334c6b3236e09bc08e45fd8bfa19a471a824320b519a612482451bb117f68658dfb048e40da2eaccc7202244aa267c0250056202225dc667153d1286197888c884310c459443a1891217549be4319896210cc44741d5896248ea07ac5db29b9036684e804108d60362049c0931f8d038ea0c950a813f1d8c0af40938126559c6ef809f1ece05248c28f04813f027c782815720e5027eab38ddf012601da04dd25125f9024e7e380930192026c83480e3013d026e04d90750e26171c83c40e3822e0c640a3409b81c63f1c04d906d0a62027e83981511ecd026e04f906b01f23a3402095a320e211ac84e87e30fea1d2404d40e3813e41acad190711bbe038c83690730fb6590c74640e38a62403204fd5a320e2027c250849d20f241b4038853120ee3b1cad1963b20e1027e839809f2b1a024c35686b3018a0134071853907522452071c0930d5a1acc18c81170a62438a04fcfc720d2559c6ef804d20e6559c6ef80ff20be0a6cb218e8d010a024c21095a320e20324062815702a23c147b385310f4641b448c80650742447a049cfc72c7e027c83690731f8e024c0a885311ecd027e07c8e8d20e6024cad1907103aa41ac04f846308ce19a4837409fab4641c424e8fc720e6024c21080f5100e201491387f50e924abc04dc0f91d1a3f1c7c48f0501c6032404d809f02f205f42a98c971f4d07567e380f91d1a568c838846b296e03d204fc0e301923e2404d90cd2149024ead1907120ea024c2d78fc6812741d46d0906d2c863a347e3808500ca568c838849f0842038c04981d51006559c2678ddf08c6119c23580ff20de41ac82f804d0d0241dc21e95ea812717f4ad19071093e1084ab38ddf01fe417c14d829720d241740498807100a489c3a4809f260a41ba04fd5a320e2038c06584bb1d5a405c99c82610686590404f44bb88c611ac25d83ab20d5024e21095a320e2038c0668d03099e1a04231846720ee024c83745fda0f258c4ace4093a93212ec39385fd0125590e7e380f92c7d36866d0959cac8305f47d3559da0be03fcace563faace377a6d0d5a320e219fc340907920ee17fc6d04421ab4641c48398423082a10242108ddf20d641b483b80ff00e2417c33f9078a14b3c14852906eac7703fc340905eac63568c33f9070abd70eac1ee50a582f205f47d3810f2149568e080959d9bbe559c7e3558d9f8e056c6ef556782b641ca9abc6bb101d32fe65f870c881f173c05796c90986103a188c62506214b0e14d8684a2e71b441af86672d99092e16381fb049544be2ef85dd03e6568a81ac2c92c9131ce10582d72069278696189e1024a2d02637c99d024a28aa3afc9190ebd31360e687d50ef60e14897959c97070584a5d47a198de1e845c1497d86ba25f25dfc44f22212dde35f87f70dee0afc3dd93ab2ace252a26cc6bd16ed0f4e32e84d907a64c5258bc4d906752a860e49612875f31bc94f91c117060ebc5df93571541281e16396bd03f245ca3d0d31115411e7e35f94170d3647421d7cb8315420ebc0ff8c6e875f1e849d6879f04b60ebc17c47a1954231cc3db883b2b1a31ba1d7c121024a04a45038c4d0b0a13d4b3e83af0a491e7e63993ad04a22c5c5508b83058e07e413587a10f3e470442096cb0d3650d2a7cd4f9041556de4898b0b229955be5968a4b26222f12970c9d702562e92789c6bb2b6d2dd6ab78b7e8e732ce40e88b748d931b2439c95ea9ddf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e34a7183e51bae2c7a5fdd1e30e1e54ec7ed4bc5a47e4f425dbcef71dfa105477d44db89b65d8a5daceff1efd2ece5d990ff082238625d9c403083a3882241c4df090622a25cbc3c72efa53ca5c8c6ab0f412e3e35d95c8971319948224b7385d20e44b684b53866a56dc7944b4783262ca259acd8d2492090c11e8eec95b737540a9801e95ab0b1c1658ada958b40c4831823b2821286614688c893a713d480a49b19cb63f7c7b981491e3926aeb9c8a18911f223c7a7497d82b605446d445e19ff636f40a98f5288ef3ef46da81591db51196a8e847726d103c64d88ad5135503ae23280f101d635d2232cdc301ca3a121f8ce7f1d0a1194741426b972e2ec41358b8f07e2178248dc1a527064da22f0c3c30bc122561e2955a8bc3593c8c7447d8dee3b4c3dd967e88a304a426c42f785ee1a74a2e43f183fe2902135c26b0dde2c2c5db871f14824a8c0ff8bb30c560fc44e981251efd0fc65858bb70e3e1b0c5da9443106a21048ab83f1172e11f43318a2f174d09ae3778ac52e1e09ac5858bb70e3e29049518bb32a7a20fc3dd82f9024204947c389d284d71bbcb87826b2d5a2eda135c6ef17125c3c56282c904d62e5c22889d31236441a228cb890592161435d914b0fee1784128835d0d662252135cb89158a0b24377970f08a2019c0908f7f05f209c45d987b70f66274c95181990f9a04bc37f826b06fe09444be4b239c961bba565cac716162b2a4ded311039d1f0e4de87c313752b969f98c3318ba41446384ae38c0e54b2550ce9b01ee03a46bf4a6982423aea533d3110f4911f60b9847c94c715342a38a7c895b31bc093812913250d9675d8364870320c444b87cd11161f041af965707020b3c2564a61a8f6222a52fd3610dfa47aa23ec47d130d0b7612d8f1105ba0b7a200d3032891036620080d88f37090c3cd44cf802e133a525c127154128e6a9695f6944f1614abc43f98db20fe21c9c3932941004e2eb80128dcb1c84372445b89fa116a1c8c3911e0d13fe27f93fa933318c47244937983e529247bc30929a5234ebbd949091a30ffc47b421180b20842466c3c709b109761b593ad29da397cb72825d25f6557a40ac6d728b615f427a93ef2a62567c29c8ae522c9202609296a086c313b40e789370a8e0584571432d8e421b0ca988e0f2a9635ec3d19513066a1b549ed93f912c50b9645c87a4839f289c51c8a4b102a0cb41ae86bf133216ec46988cd11a220241b0836306aa24ec1748a61124e0d1c0b08831101e221c44587cd102e204c8e08a6314be04a41e5932920aa0bd417282f90b260e941738045039e4832531c5810daa1b0497684f51abe299a404ca3914962054196835d0b761b544cc86c111a6298c0e8835512760ba453083471012161497684f50a4204bc533c3ad03da2472404ca63144e297c40492e4947320548f185ba902b205451c4a658e3e16048ca496982da4d1c2d18c788d3f13b434f9054902b289c171899923a220f40908f8714bd0cb61968a630b7626644698969102a297c8f18a4b03a24e44533481592d2289c1968a630b7604a42a1881514c229942c591e314960744a17939a902b289c2dd9731102a478c3ea91d9149529969a3899892d3289c1968a63133228e44b48a6514be29a49a38a6094cb0cb45318a2714720b8c2dd86d51332161427a853702764c048e3934514c925a65138a391646297c094858b144e25a48ed4b238b761b544cc86c111a6161497684f50a4204bc09690150752240462b4a69a3ba5cc2508c56102cd0cb64cc85bb2a9a2844525832d14721b3c28684c32726188c7408a68942316ec4cc93930b0257f45088a270d7e2c8c6c891a294230dec2dd954d065e0c3c5088b238242289c4cc85810b761c742e1858b2f492b962cf8d25279928462dd939313321604afe8b2893332b9451c8a271646292c4cc8b3514c6049417486bf269605845918a4b133204940e386bf23465a6c1ae8a1103152cd659a8a5f0afa16ec59189991496071c38e86c1272613d42e1858b210a28e4a7582e92b3e180c84a4b35964616ecaa6832f1646266409386bd1496071c51382e923465a6c84b835d03160584508d31329722842591c5bb23c628e4572ca271ca62662532c58d14c1278e9b086fd10ad16ee91185ba919f00e4467821c912b0d541a347a58f4a2f1444a8b9113c6478c60a49e3912a51a45c848958f4a2f1474f8c150e3e22542c58a651646299457289e3112a162c99a4b2398123b0c6074ae59ca62d1a44ac89515ca1ec489c973718252b967818b46912b3a7c60a87a5178a22546078a650a1a160438f86c11b9613cc24296c694cb2d1c41e8c00912b16a43d28bc51d3e305438f86c1105a2fec44a85432c3a300244ad61911291e963d28b9114ca0b2c5828c128f4b1e941bd96032c3220c43e6901914c91e96572835d168e1e943fb44ad85c656d4aa79659236a12b40d590ba95cb51a460a955d182651a460a91e3178a199459189e3038e01b457294bb02c2071cb0c8b47024a450a591d469182a478c5e2858114ca5864566c2cb207115162a28a7c945f174ca1d46ef86162ac4377835716e6173c7c68665145e20ec425873510f6522432e8ecd16a528be5b986bb10d91da680883648ddf1bbc51746df901a206436f46efa0da2dcc59a876916460d7c36786bb0dde) (ReplayFast.packedGroup 6 0x5b4a31801100920284055838b01c6541475040e38d82518c1ac86d50e3e1bb49518587265653dc07192ef23c6262c9cb81950372042487184f52a4e0b94416836d090217a2084d46306b21b5438f86ed2546161c995838b29ee082c3038d9e81c7161c28094bd0c0651aa055c71f0daa1bb405088350416478c1ac96ed2546161c99586c102ce49a493a80e3028e02ac00c834f2d8e04d487e8253213652fc084434f8daa262c95186c12a4e13d448041958b0e5ddc245940c821352cc59440ab8daa262c93486c10dda161c0718147057e4a8c9958623144e5b9401897772a4e02ac5ce81091bb613f41a7410984160b84a66858b0ad20b9445c848f098601cca9790610f5a5be458940e38056005c28094bd1bb630a4301819b260237a2050c0a101c6005c016802b06b24bbc36a86c10e3e1bb4a3585f917d1038e38f92a301c60424137871f2546038c050946306b258741d081952eea2ca20cac38b06b2182c9e884f68213518c1c5871f2c3a0d643608581217a14342cf94f92eee138c1a1960701fa0a2432f40e38e3e4a8c36a86ed02ce299415f87950e3e4a8c8f18a651422028436a961d07b217840ca857b0212038a0cac5e123c60d6438f86d50dda4a8cb0e80a11422059c532819525de4e5c32f8283034204d400c901d0c32405429a81bb1709186615f871f0daa1bb431183fb0bfe25cc0dd86188bc31c7c951961d014228449e88b28832b0afc1ec86d52eee15ec084879501c64f443de40e389be2ca4a7e81950bc1028638f86d50dda4a8cb0e83d90c46518c8f186c1260202843ef8a1102ce299424682bf01c6137c96d8e390c0e47cc2f4861903fe1e923efc48d23f5038ea3191e32602028438f86d50dda4a8c31186c1057e0e2c532848d028e4b6c93286210a5a1e5430c80e30f7b4b740cb47958d7e188c0ff87a51ff24e0230cc6190f2a055c0ad93508f2b3ed47e187131f7d028638f86d50dda4a8cb0e83d928c6478c36086af0d6217e42fd95a91bb6438c0508197247e137c90585e90f4a07fc23b87950716249a3cac93d02ae2cd22f0ca6315b62fe45fb448d822e2182244d2691ebd01260b6801100920bfa17bd20b1035012638f86d50dda188c8f188491c962ee441e8c4480231c7c360801116f622e400891e30e3e1b5437682f710922d8c5bd891f16ae0f1c24485430dde160485e866328a601242d087a312fa1782244c3c723c61c7c36a86ed109200445fd862306b24db442d8489180212343778581217a1434adc8e5f0b422384169865e891b1fcc9684489834a10fc286910509921bba008c71f25460d6424687a500e61e542c3932b091200442868e27099a1bba244d1e30a8e15345b086ef065a5472008d46306b2161c99587a500e61c7c3609157272e082c55984891ba60b1c6c08df704ce00441558dee8f2b1b5437692a30f4a58745aa83d916c2131c2a383c11c2a064c882448d8e3e4a8c1ac86c10f7a587424685f30b0242f4286859f29f2138c08180fd1fb61c3427b865e8be74a8cb0e83d909be4bdc5a285f31bba4412246c71f0daa1bb495187bd2c3a0f641ac8b3f0f2a01cc2a383c51c2a4e0c0c983a10cc6123455847bd8e3e1b0445c4795ac3a2d3a2f9d2a308c60f0cb0e84df07b244121d0d32b0e0e296a0b6c16d0bca0bfe38f82f78daa4e22050c59f06b2160428695b9237a138c05083a082db0bfca38816d23c621243ca86230e3e1b0417b8ac70be61edc4239005162517ce8f188490f2a2b1cadd8af6860b0b8c36887bd0fbe4b5c18285f309d604ec8f642f78b9a07fc463824d107e2b043dd812905ee22e455f47958d7e5732305c359071606840cb834328f113de14994ef051105b62f291e302da482c51c826105fe1c7c36a88571092188c21f843710ee143427b8e4b034a482c3058ba1269e0864786908902ae3f32305c60b04322e645d889d50a8613247a0460b8252155678680011e162e0478444f7a64a044c80a416da3c6518ca3888490dd2188c17f8795049a02cc1ae88350cce1b4438f816d12c230844b49045187629f49a7858d09ee539a0b6c83505c61afc094866704321b442f291e30d8219bc822855502da240c27e8147289a37ac84981531ed5155633382190da2303c2e9860b1e0a219c2aa8c511332309a607cc651862316c2a184c923ad0426bb58108906b1c7c36091568f2b392c33391e30e3e1b043ca915717311e5636691e3208a2ec4b7b964b10b5093610c82e30da217340ff88c7106a20fc3de87950f760c14126814b2b7930260158017237e2fa2600d463071624f491f93d110c747ec59448498daa302217fc2ff06151c5e21790e28cc70d648f185810a1a066c0c985f5a6022ca227bc2190da213244cc96f70d36217443187c1108a20bc18285f5027605441f294470b6d0bfe2f28bfb0e3e1b54376862328c6478c337866309ee0d741c58c010e2e08649458fd51092054417f4717a3c61b3438b91831649300684990c9043208dc90e8b2489ef198c2f2866f17f61c7c36a86ed0c46478c0b382bf1802424c10c86cd208a13dc377885b10b247f489c960529c611342c5858d2a862c82600c71f02ce0afc36a86ed0c46478c60090bd0a1a162c26186cd0e75300633186230dde150c6004c09ad8e13d447c842f13a530062e9868510ba216442291391cc6)) (q (ReplayFast.packedGroup 6 0x170c96d8017091a02c42fd817f00e626cc6c440eba3c61c7c36986ed0086016c09980e70c8a1b0409987a5027a03ac96d923f1ffa123479885fb097e2cd2075c13326021e949f595b101d614040a393b51ffe3d242d685b11e8504f609993010f4a17e4298848d27d6051c9da80eb14c63d22075ca7d17623144531840081cf19143d283d901ce137c7fc80731b2d039e369898b0c8a1b04073853125b6167c0b68f31247e138c2fd81031669039e36085c12aca051c28081170632562202dc0430e3e1b4c376864523c6262c36084f500b602ce8d68dda80b7567c2bb857d0b061c2c27a91e326021c7c9b4957708ca4ac43e4805325b640740bf8cc713fa16344fb40438e3e1b4c37686450f4a478ca31898b0c460484489951d26d24dcc27a891b07ba1f24871805900a6181c5949301037205fc12889e714063e044fb404185fe004438f91e30daa215c021805b258a02cc4e99001110610dc11880e723c60bfc36a871f10ae016c27a8011008602cc4e9842f25da03ac020410583fe07e457640eba602088429b40e7809e5ac48d38d9e80830bfc02d92c50e3e215c36a91e30022010c05989d3085e261c3a683f508b240041188433086e220c9ed83ff01ce010400f80eb02b63eec7db846b07e103ae8268eb120910106a31801105fe0ffc38f805b23c64f6c96286d5008602cc4e98857086e10bc21990010462261c3a683f508b2039c44184f50a0e188c020810501d61f0c4e689e7049a27a2082cd7702b63a2a075c17d1b66056c7d240419cde3ebc0758fbb1f2e3edc4378fb91cea126c020838b074a52b47da83c90ea2058c0fa87d881cf13d428381050432039c0e4813d02c9086637781ff185905967378dbd1b6e36c46e18d751b82010403181d9295a0e940b28724827b08e409e8fc91cee3e647e5888f0e8214c47e8413d82b604f2082c01f047204140ad8fc91cee11a47e54105a0fa3ac484440e78f8607fc4f340b3a58a13d438f88570daa518c8f186c126c24da4217843d07aa513412585392d4a438c0df847b004a48fc059838b2d6205fc56e80011cde046c01f89b304c225cc24c81050352039a082cedd0472361a073c0e7013204143a381f580c655ca08dcd891dfa056c76d41059b163c3c0ad8edc816700ac91f82311669016e008804305fe0414099805b02360fd41f9871f10ae10bc21b83510daa478c36080b32db60e6c604897304320b32059d1e328c602cc099838b166a48fc431411ba3c6518c05983510e3e215c36a86c12442092c6ec811b07160dbca28827b166a302490581a5087e47ec87181f5076e14d208dc3510daa478c36096db0509016e8f19463016604cc38f88570daa082c02d838b166a482c0d2843f086e0004139824b023509ce10589b3055507d6000848f1e6627a408dce6d1db239ac3ed817a80b71c7c8f1835102665b6c02d834923be4c04b1381f50735016eb6d94630e3e082c09991e301660d4442b86d50d821acc178805b21c60d2c21b85f4820b478ca3180b306a2004409980430e3e0bfc42b86d50d82046c08296db04e60a1421b842f07e60fd459a8c0912e60b36166834b23224c040dd94cc859b096c12994e8850b4884604828484e70d4436a91e3247e09cc142d0e30d6613f41a495a7240509ce1a8871f0daa478c1fa839b04335b6c1a8897304e62c3c1a586b3260206ec29b410580220bfc38f88570086518c099811b23c602cc1a886d50d820e2c1b7836d28a2086491f950304f610dc21983f504da04140289259050a029c10789151696462427e858884f748fc8fd90e30a6a1acc27e8567235e46dc9e2820f04f6012c22184b322d2546a10cc261166a482c0d2843f086e19bc91085551e02302411b91fb1cb63c7208dd1e328c602cc38f88570daa082c08d838b166a482c0d2843f086e0864125d30104950866000820b04320aae77e8efb1dee1f6c77c421993661eb410c8ece8237518c38f820b23c602cc1a888570daa1b04b6d811b00b60d24980962703ea2cd421b824b910a14d20fad27505565ee4594405b8d661ac417882ef21c610dc21783f3166a2fa4129805a82371c7c8f1835110ae1b541a591df2602046c35990e3086e2ca2059d1332a661c3c8ef40438e3e215c311801123c604840219369138e0ff44898219049a173412589ad06a6513c059910928820994808836703ea210c42291fd10ba1a0c342849f057e0b344f989792f4e3b3432e890f0f39010e38f88570c4600448f183bb0086271c1fe8913289e4042021d1e30daa0bfc38f8857085e10e421e8011090204841ff86c109ea4b149b083d52d4a438c29c847b020e4c04a2684770916056402196b102ae21ba021c043024205fc73785690c32019498283a70c161f8c2f08de28c33055c6df460b80ca4c141d3931b0fc635e42f0c1d90e5115a60ab8dc08917010c49e96b11ce6122c11c8d811c3a389498d8e2689174224840908326363a4223bc4771ba605547de44778242055c23b4481824207cc91f848109ea1c5c9b44481938e0ff4489821922110ff66ef89cf025226da071c0e318690d3e280802d002e55da0dcc351069a195c1a5419589ea4da429c92c10a6d05b6280879282131d3409983fd18ae13d483240e3802e006c58681468157274c09940a19e1a3c3c20a8f0880934b249c185268023) (q (ReplayFast.packedGroup 6 0x10a08ed1e30e3e046c36a86ed14fa28f43fe866282371b5437688492c39039e020801f0e3e00448f186c101ce046ca8e832d1059046e38f86d50dda188c8f186c1147a29fc54182e329fe455c50a40e78b0e0d6438f86d50dda188c8f186c10a0e04a402190bd0a1a24ac23a8663250a53e42dc858b0b42130c0e787a322ae151ca7e91151dfe0d84367873b1fa6316a021c83d1481010600f871f00221b042d48041105a478c38f86d50dda212495186230086150c53684c915021afc7cf40438e3e1b5437691e31092010c2648a6d107a28ea021c71f23c64a8c07381290086291454c8a7505c60f1c28c40438daa478c4aa858b008615ec9db938a808704a402193cb2731010e0218a3a81cf1c7c36a86ed23c6212495186bf0c46016e7cf8a8080830044020805b039e15342d4871f2c3a0f6452e8a6d098a137c882405b8b521c7c360882c808300442d4801f0e3e1b0441680410252141c0e7854d23c628ec1718a5d0a31010ebb98a6e808304a428381cf0a9a16a438f86d50dda188c8f18463098a0f0495988110fe210a41f2922100820f6cacd4041839e118c2d484df09a5007e008804123c61c7c36a86ed003e28a402186ef1446188c264805b14661b3c333882b0b1616349a38a2c80b728a42f98a308087007c1ac91e314461c7c36a86ed0c461b042c090bd0a1a198c2de92850b1604841968a2d0d9e41145158667222a28cc95183608083004400f91e314461c7c36a86ed0c460c2c02086cf17110106360871f105a007e8f1871f0daa1bb43118993003e4a8c5198a310b9a01040998a2b095a010c514892b28621bba021d33b28ba150c27686ef145a3b0498091508083007c38f86d50dda28c49518a3323c64f6c96286ef14521324020936907761aaa020d2c5145228c42e68623015610bc4c38a2d29520c2a00fc9930e3e1b5437691e30d82073c00f80ab02122e3c02d86ef03921534acb401f839e264c00f8041145612b42a38f4100861c7c26680b19d7e1bba021c1cf098e28a2020c1cf2a3a4d8c51486ef098a07242a69006803f007c02184ac803f007c5e181cf13261c7c36a86ed23c60104125809d1456151c76c409d89ea0d3c871404189860eec0e7862307ca28c40208a2b008754749b184de8083151c86287ed0851007e0e79369145612b42a38f37078a28c2008c71f23c61b0400880410da61bb4322898b003e010c04e85612592526c03f938300fa208c48d85970192005c0a392cf01621bbc97b80e729aa046c35a833f0511046e35a833f06823a7476c89a881cf13f408e81631db255c44df40b1a3c601fc064807d002e051c06685970e3e1bb448d88232706526c96485610d8257f489685c11d7e16f4383870b08b2296c1cd80b10a5226c407382c71551039eaf689b1058e26a2058c6b5067e0c2c0588f331dde2aaa058d5ff1359027638f86d30dda19148f180b101ce4d8c04e807302361abc2fc85f721c60c2c7fe8665176638c208dc0b101ce518c38f91e30d822ca4007848d028e4b6c8fd92691b720e6a04ec0b101ce4d8c021871f0da61bb432286c113c2027409e948b023504f6360871f0da61bb432280430162039c9b189e1013a243409e800f165104f62fc85fb2b522cd42cf85a112e5003e38f86d30dda19148f186c1091a051c96d80c901ba003c2e0409da6c62d042d4862303e6082c1a9809d09d6451c5cb8b3e813b082c13081f32312083c019805100020c2ca558665013a2f6a073c0b10086478c369898b0e3e1bb432286c10dde039c91f813d0bfe181c0b2817f09ea4da402c957682ff082c37792f72c72058c5a089e12bc658f479b4165a3c601cc2a68d991bca119460083fd05fa14c42f5413da1c61acc27e84f5257e058c09e85e882c705944dd40e78dde02c402186bb23c61b4c38f86ed0c8a039c35785f90bf656a4871858b069e3ff497b893d097e17a4b5489ba81cf1bbc05891e30da61c7c37686450d82039c0b189bb0da61b04594848d25b6438cb5284fd02cb2d045258b4282c701cc2a6816d099a389c09ed3b501d7051c59440e78dde02c438f86d30dda19141fd8607165214c407380730a9a24f471693591b8a16bc71340e781621c7c36986ed165214b48f193010dde262c32289bb0392039c97b89e11dd1039ea8e93692aee137cb7f805302f502c68f186d313161c7c37686450d8204cc4e99001110613d41fd86070bf2039c02d86ef016224345a194d700ae24d459f96d7061502c637780730a9a24f49ac84cd1c4d016e2fc80eb0265010e8f186d30e3e1bb432286c10f4a2714039805b008604cc4e985f90162153437780eb9abe55d2058c1330d8225640988dc51abe02860e486ee8087478c38f86d30dda191402d87a500e602840218d98814315342a386ef26c62d8202dc7a50ac24b2403f938300fa208c48d8597019600644898b61176e08b42a380a1046e3c7200fc0410e3e1b4c37686450022478c98887a50086007c2b092c900fe4e0c03e88230b2e032c00c8bb7045a028411b8f1d1e32105478d401f8e3e1b4c37686450f4a478c4c586c100b64b3c05884f50a6e2ca407380732aea015c0278d5f126a536426f801f185a3fe42a68e2681cf256451a40b180b604cc594405b80861c7c36986ed0c8a1e948f186c12602016c09980e701d615fc454820b1d7e) (ReplayFast.packedGroup 6 0x1e9210dcae50f4108665f88c672df630ca101cc6b185e3044a2f8c6683eb222432391a8834f488c0d341d5a936538403d41b9879a4da20d3ca6b21d106969b5856114d6137c7148f4502aa40220cac03125de04c20bfc6ef138607244dc416da6d60ce44ff80931fca3ecc6dd8fe91cfa08e42348a7882cb047400b814300fa04244f192230c3d047608486dd02861084a354109821204cc36181430dba14043ac91c2821348fc01690dd0f92050c36e82ed0d8651ac280858321a60aa4195835d0c06005c03e801f244620540078109039e2e3c31a8a91134657ec52a4109a86e2f6200fcf951b8e007a053c65d05260a7c05388ec81d708e482340e7aa7209ba062c0590096110a009c6d907ee006400985c7234902ce48989ad03f612b2023c04706a2039c7b480e3038a003ca92920b254202cc0758109034e069406280cb0192500487e86e52b6e2d4c0b28eef0c650426071920b1ed20e54a0095852792125c00c92b681d7482c96485970ede0e7a059cf8307a24b22023c0e701c63da402380b3045a4f24068839d021102ce07393731ed20714a92920b0512046c0718019004e08a48bc807d019202cc1ca94010cd21482023cf69038a54949058289001e038c9b5811b06a2039c0758019004e08a48bc807d0192500402386e502c903ae00781c51ed2038c073952524160a249b5811d06a208b49e480cb072e069c39094cf01d62e7c49b8b79071a18445034165ab6e37ec78b8f251de609a4564416399661c3209ec6d9131504767928c0b15f903ae57e80ea823708c411980192a1d0426293804d09f503ae5648f2481cf3da4071839501ce0d6407540e79ed2038c1ca95851f9e038c7b4839501ce03ae80093c881cf3da4071839f0e4209ba071c00f066902ce39095d0815709b41a4409d847653ea02dd5252a760a2a020c2f70265007e6d7815b1eb500462a6805a801f004400f8041001d016e266927c801f478c007899505c6016c38f86d50dda0274a8e84ad23a1003e02d91e30e3e1b54376809d2a3a12b4311800f015602cc5408a3d14fe51243db87b11076038c7ba8a1481c754748f18a3d05c629fc54085cd11ba2364231871f0daa1bb431195e314f64b5c182821b0c960ffc27882032b3102ce055800f00b6478c38f86d50dda0274a8e84ad0166578c0718a4315121004bb98547152224ac0e740e380b6578c8f183c5039e24ac41e8a3f09da29042a187328167478c059883d176a2912055c00f23c61c7c95181cf01560f14059c83d148502ae38f805b23c61b54376809d2a3a03aa007c00f00b6478c38f86d50dda0274a8e84ad0c463cdc05592a3039e151c5318a7f0afe3aec4548a148157478c38f86d50dda016c04e951d095a1364a8e80e6801f016c8f1871f0daa1bb404e951d095a188c36083bb001e02ac059810901c6039e5408a3d14fe51244a487b681c7038c0734109a6024c1c9f592e725b646fc0b640e7951228fc75d82e3142e47941a9865d0a862d7c54340e389da2bac5219549148d02ce35f8995133a268c4d282e30da2173475d89912bc61a7c4cf40ab8e3e1b5437681a500b6478c04e8b28801f1c7c36a86ed034a016c8f1809d1652478c02d871f0daa1bb404e951d25463ff40a380db01ba003c87186af13160f7c00c822d0cea56ba007c05b23c6518c38f86d50dda0274a8e92a313160f7c0298ffd039e12b40d285f916524c04298814723f6036c06494d505b2003c2418a631e923b644d0409d8daa1b0409980ab09ea4b1449a83d7021217e4aba405b8e3e1b5437691e301ce02742a681cf2546016c090874d026602ac0b18437085e261c6d3811b099204f409081c92d36062c04a8c4080b7039c04e854d039e1c7c95186d50dda478c36080b302ca478c36a871f0dda039c04e854d039e4a8c2a186bf0c46016c36086d50a9a073c05986bf26d210f421784391b2e5a940ad9676816715340e784ad024a056427a93691346266c4d283bb087a10bc21c84c9289a158c6f185ed1c35027607385a90e3e1b5437691e30d82027495181cf09be133408e891b1c4e02cc7a08155200d02ce26f811d09ea0484059409d81ce478c071809c82cb132408dd72d1475038e264899b1ca628ea04ec0e70e3e1b5437691e301c6058c08d809d095a0f6452e8f368237478c36a871f0dda039c07181630b521afc311843308720e349b48233095a3c3c79e811b0bda508a0b1c0ab08660422071c6bf0daa1b0408e84f5289a422404e811b01c60484ae7813dae5a2652071d3691e820eec21781252226268c2f68562813b04249b4809d032a1f2495880e282130424055411d826612b47a0411b934a394c52240e781ce478c08d8a7d1342394c135411ba3c6046c9ed80ea82371c7c8f1903f01d712b4b968a3c81cf03ac283813302521c7c36a86ed0c46478c08d80e7039d046e094871f2546046c4668a4282373d9445088a3134626941e3836481d71c7c36a86ed0c46478c4cd8a3b14e624143db87b10f7220ec40980eb254629d42e695212276142496b40eb8a0e073c52e957a81cf151c28384c707823d0479b81932aca46cc07540438f8a1a64a794041803e004402080e723c61c7c08d83590daa1bb436080430b0250f485e850d0cc64a142d087a3222a53e432f89731cbe13dc07e977503aa51aa021c11d23c6)))) (q (q (ReplayFast.packedGroup 6 0x44dc7be91332a6204744c3874d01a614eca6c84591b4e034429a40d3a26e4dac069816d0206461208ec0f5258a004c46f93692a62003c16a8649230a521422340f586a64bb438396c7258a4da437e801305264c2457880c90f4612f407a800f0c7503d69e9833681a70cc43d08d7d14f2340c5cd40d1819a01da029c031122a576a009c0130d860ba402980d10dba13d46d140d1a6d25b1c02a93ef1c7613d45c68758814f4fcc572862917fa30348288c1a80a71b0c27a86dd05d2004c029950325f1014e27a82e90d864f0c00980530b06442c00980530b0a220c9b440538d861b7400984f52312596c107401385d21b7427a86c30026014ca6586b480a7014c06996c7079a13d4ac180d1025a1b74361803123d213d402980d32b065b1c1e680d1025a00c400980a7258a03ec17486dd06a61b0c07a947d085e0fd421684312bc207b419c83232e324aac08e86e10efa1c9a08ec28b11ae1df42ea90e5152903d605380fb05d21b7461b8053258a034cb6384f52b060f34068812d0062004c05380fb05d21b7436181450a6207b41a9834d1e2206341448649298a239ca4e401380a6034cb6383cd09ea560c068812d05d21d64907814501ea00c4115801281eb029ca1340d380a6034427a80d30a3e39a412640d380a6034417486dd09ea1b0c2be85770a3a4fbc8ad80d30bb2006c1da84ff187e45848ce958681a713d43ac83f7241e4584a80844281a34b1417486dd06a613d4361936103724da49f788f90e0e0f5408e937b1b5a092a053c053258a0ba436e835309ea1b0c05393ef01a24d840dc88f90e0e092a068c0a705d24fbca6580530dba13d43618e3b15f607b49d640a780a613d43ac814305d21b0c9e182eb014e034457d8a352b4e5802068c05309ea1d640a28143241e005406880d3285204c429e85a6814f0d4c9b093690e0e0f549bd803080a703ec17484f50d86029c9b180f503ca014c7c1852511d21c1c9b581a70dba562c9b5835314b6059426f922314d6069488e89891ccd059636e82a9062614e2029c1e501ea029c9b180fb05d21b7427a86c300a605949b582a9244629ac29c84df062643a20b2c0f500a608ac0f281d506a6029c27a86c30b0619743c48abb26f600c40a181f503e202bc0b241f585d20dac192405381ea07940ea85e501f60d4c17480a727e64d8c36e84f50d863fdc02985830cba1e249bd81f5252623ea0fac3530cba4dec36e838721c223ea0f8ce870525014e9b583dd00a6137c9118a6b034a422c82790c302463ae20eac1e501f6029c9f9936309ea0754ac98f8326d627fc10c83391fca3fc42ed8fb283ab079407a82e9014e4d8c07d84f50d8607542c293c326d654d44ff804d06723fb44f28ff1084e36ea0eac4f5014e148207ac0fb0c9a029c27a92b9014e4d8c07d888909be03d4a6d866f225204269b58a6a81eb029c17486dd06a613d436193ef291a564c29280f50e0e0ecc12540f585d24fbc05386dd06a613d436195930a4a0f9c38381d50036092a053c0fb05d21b7427a86c3014e19749f780f5021247a40f886470bb2006c1d6953109be19749c1927917a20f9c9d894db0bfa073a0f8c10901ea0ba405393ef0cba03ec27a86c3278617ecb3988732706488c26f83e70f4a073c9b58a6b169a07fc827410981ea029c32e80fb05d213d43618109278659cc43984df03ca186c2e3932307ce073c4c482b124664dac3f3820282130ba405386dd01f6197407a86470e0e04249bb84df27062be40f841098d86562c323938326d604220f8cbff03e9042633787a10f0a3e743f48e6681eb1b0c27a86dd05d2029c32e8707076659cc28f40a781f60ba436e84f50d8603d40538019003659f42ec822105521aa4195836b0671029e07a82e90dba13d436193ef03e2029c8f485d9055214e2053c1f105d203d41a981d502121b74195822104520ba49f785d907f613d4361860306a64dec018812d021e54c407d80a708361e94135936b285a312c60d94752d3109ae27a8934814f137c9da9027014d08a607a82e927de07c42eb917e844303d436e896283e30ba407a86dd0d8613fa084c35326f60ba436e84f50a725dc41d48c5709ea1b0c9f793a71242042207ac35326f60ba436e84f50d86050c07a8057075a0f7401881ed1132093207ac2e92d8e0794a98814306a64dec07d86dd0d860884a80874d0262013c14982290dfa160c2bb860d26d6562c4ff8fe51b763ecc7f88e7d1fd207c412380f4845354c407d822926d6069e26f81a684530d4c0278293028a050c9bd82e925364c1c4a988a48443050c36e831323f6261c71141eb83da3df20f2c64f01f70ba427a86c30dba08841148e6926c209341d681e5001e5644a13891d03da2264b3980fb0df61bb4217853924ba464207dc35304521b0c27a86dd26c256441108e6905d209341d6800f284e24740f6870d05163df407d82dc83cb0ba436e86c304420eb49f7936109ea39a41a9824d025a003c8f5819525521bec0f281ed03d61d7c1458f7d0d520abc6cd81452595093608481308453088417486dd06a613d436187070dfa160c2c2857723d61bb49f783ad0452092e2ec92f90032558a114c6dd0c0617ec96784cf23f6388a110c2e90dba4bb4b639369130e1bf48f586ed27de38ec2fd92cf24ba388a0f8c78f28562e8c0f842198432) (ReplayFast.packedGroup 6 0x101406480dd02d6067c23095c10756398407c4191825e3a840348085011206441a18e93223639e472c81511d2d0646a9c816f00d2075409786c1105a0644a8b931500ae09d20c8c08308e60ec49374083880a020c04580850112515474a8e6f04b205ac1a19235162e3aa475a91670321079653e81290ddd04be0ea81e500d20214097800101163a0c0458085257904be0ea80690116021404481eb1d2a39bc1a1816b1d5204bc042808b01123a5493585a71d6a06463898eb2825f01a47378191011602140448e95068605bc12c825b068a020c0f8892f025e11b406f873683e30214045808300364ebc60b83b512fe19bc757822f1d1d07ae0ea81e588ba037425c81e483ab01a41ad857b02e60672034c069015e021c045808903e2022c0f5895b29062572034c1d503ea02a4057857b010601a448183b90b16014c2819651040624fc0b6894c8407022c044820312ba24b4367835f2495080e99b816d0ff655f449c41f58af6075405480af011602244a381f500d20ee44bb85650cca4d7cb28884b1266226cada41f5810615c4282850300a507560b98087011602240ea81f192ee25b49af8853103e4ca408e8a7c83ab02bc0ea81eb83d605b44b841eb810e022c9aa881d0ffe4cda0f2c3b108bd0756045895d290605cc4ad41bfaebe57bc2818ef483730d544c141a586aa06920d3c085011245249a041a588da260a0bbc00f02c905b6045808501124cc49ad935e82cb24a435f808b01124cf44c641398c022f4208dccbb196219fc66040ab86da5352046c6c316d234e203dc3711f2500c600293770cba54c40688031139211cc22985c08063004c014800526ee4d8c018807b0b42325c1a98d5f00ce02346c2407b800a54c424385c08063001432e83530afa1b0c24991690afa001432e849300524ddc6af953101a2004c09c95372b4e502c002806700a500160098331000a00a4068801309ea00c405587c9014e59d408d936b25fe0d4c0b2807b172a2f2c6068c1b06be2efa0b2c12102ca55940bb938f27e60b8441891d1112e2cac185974b167905962a585c10b4205dc9c7950121f5046e0148102815700c40149531020501764f58bd3039a30ba018c00501a2004c66c803100ba1e94585948080bb0344b3a953109be02ac7f54031806239f400280d11fd201747f5846700f602ae0558fe708123fb2055cfeb014e3f9420a8fec814f0ea4b39405d81a2017426f80050052034400983532a62357c3e4956502ee08249c7407b8f4a2c2c5fe405da5fe137a002c0d109ea4da49b9805d000a14d4053807a800b03449b487c900524dcc27a801300624d8c02e8005028d029e1dd83fb26d61e84053811a800b037427094a700f64c0408183371da23b847f58fef1cfa3e6c0028fe880f714d4629853680bb4d8c014801300ba06fc19b81031dc23fb40a68f5080bb03449b1937309ea4da43e4802900260d4c0bb805d2ef21ab49c7405d802603449b487c925b500c60149309002600c457880c900ba1e8c25e405d80260cda018c013066e4d8c01480d100264c24018810300ba1e9458589e480bb1e3ca1580fd050d00c698487c9263a03240a38ec4805300a42c283530062066a014c4f5296204b408e83530062387c2c280d10026059431c866d0052242c029927306de50f491e9130805313d4a5883bb0b0a387c03d812d0052019c1d490e30d5a1b64a0f80ab0c8e14d42cf84b300b905961a9801d00a60ea487186ad124e30ac9c740f9815e402ca8b407b80f603e40ce411dad8e16149b0801309ea1b5480a83a9025a0d4c0188e1f01ea5c0402940318b0a004c27a86c3011e4c047c3812f025a063408e86d52d8e14e41d480f500622adc37d81ea823b04740478f87025e04b460b801321f2023c09786d91316245208ec11d00260344980864711123dea08ec0130669017602e87a51d3e30645358563075d046ea438ae4820727fc585910c81eb0d4c86c80d109e5034e19a90e881a30344962801301ea495c907927b09ea39ec9b9919d263a46e471a81410b4e034c92a86fd25464c041dd83351da24dac5029373258a0cd43138ed10c4628247d3938681eb03441dd80f502062c2c5c8410381ea4b14009811b02064dcc0b28ed68207040c07a80d107aa004c08e82d5066a19243be917921d65074703411d823a046c07a92c5034a05b476b41a5820603d406883d5079a4b140098353274220946cd8131066a56120b6c01302cb3b547274131a4be0a4a08ec0d101ea046c96283d5079a04c40878c4b26d63b5a08dd2c501a2040c07a83d5079a004c36193630afa116c39085c31c1e167c08e81311c7600944ac89730a5e046c3628e4f0f41046e80096a70cde0d4c0b286490892046c7ce936b2985059636696a70e4219bc21c839b046a3e7472794c2823b040c07a80131d45040e07a80d1258a040c08e936b203e086a08ec0f516160472081c1031616040c07a811d81a20eec5c8410381ea4b1400984f502062dfc5de82e323a2048409288f91409040e081811d1daa2ec463182e30c5a2304090812511f227f208eced50a9e57a2081c6ef16ea572c5aa854f0dcd03d6068801309ea003c36a93d30dfa4d8480a842f065e1bca069ce3522c2483a068d36901a25b1c44140d1a5da1bf4009811d27a6004c46f92ed0e0e4b149b496c701ea)) (q (ReplayFast.packedGroup 6 0x73c13d8581137608643d2427b84f640bc182806d039e4e4c3118acc84f70c1413d8b4900da1c7448686c126c640fca9884f51abe019c1268e41187101b61b78365069e2cb4036801315520b241cb83812e490e5e46587a480db1e9403688ca810b16340424357872e0c12036c06d060a0dbc5a08b4306ae0e5e0078b2c86af16343d29333228901b6036834f0f4a26f43778b2d039a0e540e7406d8f4a073c1b2806d060a1b0498886ef13760d5c38f910286af18dc59682e906aa24ec0b9834d06ba09441ab8aa90616103c7ac8b3e86cb0d3c1b2956e872b40641c3c7d501050d961b281cf06be48e41c0c7cd26661e921b2c1cf0f4a4c4458e43578d76595213dc06d070e09ec1ab8365072a1e921b2c3650f4909ee2f2827b07022b7a13dc1cf070209ec171964b0f7e210c47f900517910e061c08397073a2f221cfc16110110e7635f85e529b6073c3188440872f0e1c1c086bf1062225c407884120190e061c38381039d0e5635d8ec884f72e4c13d87a4871b1b348f741b9837209ba1c3c7a5039e1fe41b78aa8864b1aec19242258cce1b3444591ef2666508c8cb884510b606d49908685054a08921c0cb2d06e3199c165836d86a60ba4043830a85cb1894603406d86e20d3c1b78b2d0df60c14360865d05ca0c2c3d28aa9137619941b681c700d90dc61b78b3f06161e94b0c866506da0d9a1b7c9bd0f490db631b81ce86cf173c7084365839e4c4418543619ece410a1a7c00f06090cfeb7f86ee860b3a7c5a683050f490cb635f8325922e004218cd3ad002609448a6879e860b4c442dd430381d209a416842ff8dde15144fe42fd94162a9c95689a885df29c40e74199a04a06647448e9885db082c74642dd875a125216ccfd71b750b3644d873511e90aae3758e2e823303dc24f8118850f0804721428597ae293c9888b3084f718acad04273a3a21a7472342678b62406212bc6c3231219448e58522802300441c0424b8022404a109c0110425030e00880c2846b0044bea422980221d5a112c0110f4d088600890ba82db0044394411980221d6a08ac01124350096012811702320434b9e942502da3ca2012c1190282009408a82b104420384260960e8443045431181170232088407f8448822b045c08c8221028604340158229044a150408a8f230d023c5a08ac623111a11243118115021a005c015920b0ba2065c4d3820f216108a608b81190442188c63442218c120fdc29886c127ca023210dcd5f0499086635d8d94841347e4117405baa5a016a101cde7078656020e4c1c9038e2f720fad5fd0e16296a0f8d1eb001e0cba0f5cc59112631420ead7672e9e2b4a0d3c1292aa906960e697aa8333409412b82672059064690093d083070ffc90341778c2a234c31287a082db3fc40ab90ea82cb56b451b412f815a2d7207ac1d114f902b653d93111875025e1ac80db06de05ac7af819b033a47149f496d281171994504408980221da2043c6312eb5021636f917710524d22034cb5b1396025c55c401180221b1c0088b0b00d250fc471406990ea4dbc008c17700d200440428125121102160348087010a06240bb80112d362422008c011011223cc04480690022021c04281c7024a060c3bc87d32032230a044c069010a0224164934103321f44464406980d222ac0348177115a1afc00881a7114d0046056801102ca05dc043808b01ea05b44a3896d032229f409787750ee21f0440b855d0abe50e42c586950d3a1b540098537126604ec181412f815a05b407a8177025e251a0c8c96d010e022c042932910421dec99f86ee82db059438e8011010e022c044816d10a6207c0c886910022022c044955912dd05b60b2871d0022022c044816d26be0646043808b12e24ca42ae89650b163b0a0b6c08b0112205c9af9357130103d605680690116022445b80f5103a212c9af88bc81eb059438e801100d222d4043808b265222cc2be80f4815b01a40b688bd00d2004405688b482db021c045816d265e1dc440b93550ef60044041896e82db00440bb8087011624244a1935510421dec40440ad8116520a041c6bb0ded00460b2806906a60044056808302da25dc2ba846d2b7105b6034808b01124d7c332885523fa1dec42d812f117623d44514083832205b404188ae832322f44ae932f264e4cda041c08b01124cbc3bb877b1096020a056c01102ee253449f817702ca05b49bc8946802305dc0458089002225349af884b07c62422008c4fd06a60044349868d02ca15e432e95b9011602249b28190802300442c581650af20d4c32e95b900d2022c04481d5109a4d7a008c1650af201a41a9865d2b7257c42b58011034a02b40eac8bd12ee073499787710ef61de489c88330fa61c5484c85b6834b15e41a981650cba56e4044868d0d2606443329416832301a445e897726ba4cba008c57900d20d4c0b2865d2b72022c0088711222222f44bb81cd23c24cba008c5790ad657c40b2806906a61974adc80ad117a25dc997877b106606440088956832303444b281758d7a1bda056c45702ca15e41a9865d2b72022c044935f249621041ae8175015a3c4c40740ad815a19742bc8e612cba0f5c4a9944a825f021c042954681f305cc750406982ca05dc0d2806904dd020e32d868f0ded01a60ea8069025e020c07c8e71032103e61ad80830b0e) (q (ReplayFast.packedGroup 6 0x341430097931a990cc619883338016056c66b4331874600e41ff85e5048603bc03a873d0fc20fb2157c3ff0bca002c6b58c911a56354421c8039048603bc6a4807507461cf43f0921107d612ac6b686011a1a03a60ec94ae807f0a8400186c100da0abc01f864f1ad500fe036800300161b0c18f8c83190e322c14d8065080632241ec8473090e118c6468c75094600fc07482690e6206a60d48c7a863f01b400587050d821b0c380841d0822351469083d9090e0a4c650826911a10abe63e8cf3082233e2150c14905421b04b0f42a58cca313a150cc931ad60fdc13cc7030e0a1be4380806d054a0c7c02b8229998632fa0e7c2432a2a3ab20b3c00b01de039464e4149801659a46968c93000633ec12180ef1a86059c02287050df21b04674839b02921d0c3d781918f520984402414980ea056c0e74045829232240228c7c82cf1b048b181670872191a0b3c00319f6350c6a98163992600e40058d2d04860a6c38187050df21b0c3808ce90352058c2518d5b2c8e0eac2398ca724120a8465f41639926002c69680ef02c608a2001c2af0005058e2088d6a8297002c120823f1905000e001862302c61a8c350819102ce052c198861d242609e46554331ac22000a0a5c163000606440b383310c460ffc35186a102960dbc63b41678c46002c35186a10df21b04361877d2b6e187492981670671052e1998373029632d21b9c6230d461a841b7d21306af1874b0843338d820cd409d814b0666002c3608cb719624c3439e87e12a520d3e2f2877c866713a431186a30d421a9c36092130c3a0cac3d09733096a4aaa0c8c0032c2a0cc2001c3310e061c1437c86c30e02000c2198c931ad6064465f93d1021a054c66641918662000c219973a80070cc41ff816300161c0c38286f90e020ccc1a78d2d1a96354c01d83a3032232fc0a58ccd04f2343c001873f0e5d09e600587050e02077c1899525020f0a7c1054003801634b40778d530e061a8c35087050d821b0c30e8d0f047a000c6b782791a324a9c7c582fb020e4c04bbb95b684f312d49484191801634b407786c3242606440998d0f27a209840bc872f020e1cfc7c587491a32026413c8ca6869f1b040b18649247e0cc400587050df20ce41a791fb07350d3e3528758866732443618cc3178a31da198d5f500da0c9c64982a5039d0c9e360922286471b0c1d5847307c1058e0b182af1a650c7e361842d243d0abe02c800b0e0a1b0c380820b2a06083c1f084870261058e0f9800b0d82082c68e8c8500760abc69d864f0c9210cc1ff85e51a6a34e40b180930e5e0b5639e87e12a51058e38187050df21c04909815902c50ac611e82992de61cba157c00b1a3a098436086c304924c349d4873f0e920abc2748a9d150a0f1c3ae8a7910d6269c0578c9e855f1b049d486c10a82596452442a5884e10746a541cf9a92107c6b54149807600e467841438a9601b205dc4e90669009630e877c802b0804b1b400b8286005401282af00161a840e78149028a0bec1a785e50d461b0435282b12b624a3432783ff05aa0a9405d815b19a102ee05d815b19a502ee0ec8239001a02ec076922519b90a966728d0d1a8233e407682a506ad0b56a0c897304150ac60a1834f0d8257920a1c00b0d4205241a787030d461be436086c328de187429885c316d200f46b5401580161a840a4834f0e061a8c37c86c10d860054a3781430c3900560a4834f0e061be436086c3002a0fdc0a1c5310ac2170c5b48c90802b0abc00586a1029205141a786a30d821a94ad795b105624a34327814301fe45e400a97b88287002c351834f2b5e0ac415781490286051438187050d8632446618c770266263ca2c836f0885073e0a4802507160b5464280ff039d0b56012838b19b6056c69c414980160abc012834f0d421a9c193838b2bcd002e1a786a50016181c84a82af063a1c1401286f906260e62005c2af00160c4c16a8ce9199a1c0c38286f90e02053c0a48c93246e32fa16ac6c1055e002c189834f0d4a1d64911400b869e0abc01287030d461c1437c86c10d861c0469d88e509d20b4c16a93a9244653041fb97270252058c09995c106e619ac005833b00823eb2169c6c104163b1a157c2af04161b04361833519de3d8c5858f6f0a9234e2157c7030e0a1b0436182af066a0104b9e42af855e03743608335190a336c38187050df21c040aa814f02c61e8c66442af804a0b54169969f0e0a1be43608335190a0e6466d92e3029e332201ec6a30d82188ca379222804b0c7c01e83230e021c1493086c106620d3c35186a10d4a0abc974929903460ccc1cb919b0a6e00940a3431f807a037c1a786c10e061a8c38286f90e020c7ca92926b06650c8e93086c10662082c67792df1dfe4f1c1af8d30807b1a8435386c1007a0abc1568322807b0d3c360880525d24a64a6282610702179436086c307fe0fdc19c97232ea6336c69b8d35093a2e040a783ef1a6633243f181430e92263c01e9742872f1b041c0c64f24460ce469d436f8d461a840058870869f1b04324834e86cb1c0c37c962a869f1b043be834f0d8219bc3c28d6e86af076411c92eb0c1d0d3e2a0866f1ade199c2a0866f1ade2c2c182c66518d909ee7b18cac839f01dcb9e40858a860212036c1cf14ce0c140368b1d001e58640e78b2d0596595a036c35700da) (ReplayFast.packedGroup 6 0x18400a80bf01d200fc01a800301220112074c0030d820ffc32796ae8123082c2f280910c0235946a98cfb0486310a048c6c1100a0dec10585e5012219fc67e824300720c1c6aa40919ace353c67b829d048600e4198873d0e861f843d7956b0606355cb238ca4808b1b0405f803f041600d400a85e5000603a4300864f008a0ffc0488d4e81d35abc222806c808b01142f286a30d421b0430b864f07fe19fc6aa8d4d19fa03049408330817f00d400a80030c0e184c6b2867f1add00fe01a8015000600fc030cc930c02325433f8c8e807f00d400a8003007e353c6a986010cfe355201fc035002a1794001800b0e0a1c0403086011aca5abc036844503d20a4c67d964700720cc401f8d5a80c3098401a85e500061a8c35086c10c2e193c1ff8061012202fc6a6803b01821f8c3f587490e8a4bf41988ca9242a33f205fc67f0069024600596910d82359c6a3829d049634dc19a830d062634fc0d98cca80c3002c382870103d20a4cb23806119ee355c01c8ee50661018633f8cfd1aba00e4198803fa50249b201ac00b19060ccc69540158016005464180031a4e109403686230bca19ec69786131a421114212800b03d233b41c7849d2d11005631185e50006005433e86811ace184c6a7841300da11140f4824900165a4438286c10e0233dc01c93171aae591c652829304d218cc7b1401580061a0464740038292000c01f8623088e0fdc0484003802a4bd46ac8149002a32440058d2b000633e401c842d1aa200fc59d85e5012100560a4842d0016058c00a803500c203b466b4035800600fc0a4842d0d8600d494b801502c603a401c80bf2e6a1b0c4c740e9885a1b0c67980bf006e263c65640bf8d820d3c59d4061800600fc00586c11a4233b41238039069e4c5a01ac01502c6000c01f8149085a018407483ff0016118c268848702ce00d46908ced048e047a01ac167049205f46798c99006a02fa0bec03906621cfc3a48ead19422cec2f285e70cf232a200ac16302920ffc001800b002a118c239848719ea348c0e78ca2802b058c00a964702b6337a00ac6c3252e058c001803f02920ffc00587050d821c04149817d2ea24dac0c88ced193a32c44fa8069002a3de20c8c00326d61c04005870505261b040c88f631931064601f824926d61b04a63417d82ce002c0bc817d19ea348c65182450c1e494494e417d8e061c1436183ab241206820b1c003007e0524216806101d21c0c38286c302c632341d5964708e648240d0817c81d3188c35186a1057603a20b1c163007e002c641800318fa09140a4842d0426239431187030df2064407e961717e61394070817904c216a463d85c303620704643419182c605242168c8b000631f40058c8307fe00fc3608c7502fa05e494e874b244e0d3cab5417d98fa002c6418c7504d21c0438282930d864a5c360975126d63de463b4163829210b464583a70426000c63e800b190601841ff803f08c6121c63a8ead0e96489c9df956b192a179415d867282930c9c01f40e98d82185c3be4091ac2200fa030c03f0c461a8c3508356807f1a84352803f096206a201fc14900061b0401f8d6b19f210cc1578648807f06440a4800304da02440be8439008a00fc1ff82a10e7a1f84908832307fe002c0308d211a02347c1d1823901d101861ff82432cc20184a948d04807f000c0a4803f032209b4048817d087201141ff816303ce485c150873d0fc234d4a948d328543002c0ad8cd7066233420b1c3ff05421cf40b183ff02b6002c66b83318486423a150c00b0e0a1c04145843907fe1f8419182a11a2a54a468b432387fe33cca948cf085431f841ff800b05423484a948d1e85430ffc360824301de0a5c13180750e861ebc168827986f620120bec3ff001634b467d84471aa6090c077803900ea1cf43f0956b25ea356a048c26d032205241ff803f0006002c219842d1a5a33ec022824301de01d439e873f24221d24b308d0f012234643cd926304f235bc3298d5a81230ae467d800b1a5a024407e8ce9194e0d0c94e817d199d024604892e3003d09e600584331a5a49dc23c84631d5a329a136c14907fe000c13c842d032210cc67d800b1a5a179401f87030e0a1be4380969f198632fc18f80fd009e0a8468788cf05f609b4b8d431f99f6002c38286c10e020a4c16ad36b1ec50a863528c5f005652ca13cc19102920ffc001800b0e061c1437c870104f234b467d84471aa6090c0778039198602fc65f8d5b00ae0c8a13cc5e52cd1084e35086a5035312cc2994191807e1b04649864902921a94b95875924ba32120a4c0030d82193c6498cfb1ad609e418f406180163484b308d06807f05242f28003054200fc1ff806118fa33ec6798cf90872011467882d502c7002c67686c10e5e33ac0a98cef066a0c4c6624061807e0ffc15081490bca002c0b18c831926321c645843900ca32241d18061046e064463f406182c600fc6498439191205241508c8b0016320c1ff85e5035231fc03096608353322c21c8c890746019464383ff0bca06463008c9509560fac913800b190606a41098c7a82c700fc1ff82a100161c1437c86c10072058c6908d3d048603bc03a87430f5e0e6c0c88cdc82c700fc198843902c6350a198c03902920a8401f82af07fe179400584470662347c12180ef00ea1cf43f092112cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x945ef4047804a4c441388a50808b000c81b403783fe2bba012c00f006e51a4012403f834e20a201ec125025227b201bc037004a31845b88665063100de5478b0715d20094ae687610f410096012800f006b317482d8b70804b2c2c5d494f516d627dc092894e802b01cc516400d83f60b12005c40f0149000e00a803500061c0c38286f90d821b0c38086a5001601040068759006d0036001800b002a1a8435296928017000c351800d002a009421b86a10d82002c38086490c420714382920b05262014023936b06260b4a012c015006a003400187030e0a1be436086c30e02010401284352c5200de3be8228804b003400586c1004a0034ae98014804b1df401240158d8257d49118003002a5c2c01a87030e0a1be43808228802b01b401a86c1006e0054afa92231a9610546b24037801a01b401a86c12bea58a44448d530812359201ac6c1006a00dc9118d6a806f57d401ac00d1ada002c6958003006a10fc33f8d60806b00346b6800b1a5619f46b540259ade34b433f8d64801b000c3808705001a082c025820f03c25322006c02519860034001800b0e0a1b043808cf91ec6482c149402580061c0c38286c300821c040058705006a0a4c00686c104f50036012858b001a198415a86c10175009601286c300061c0c38282f6806b482c001402580061a843528025240a00fc01280350d8600dc01e80451ac2339c3968a7c808b1b0c2878ce114f900f601f8cbd0d86360a01bc037007a330c65a403f8d8604ca01ec0030d421a9494440378006002c6958d611a9210f43408d6a804b00d436180030d421a940368551004a00dc6a4804d243e14ca01bc6c30aa23584673841714fa0f1417f4025804a000a01ac7030df2170a006c00d006a34e401b8d3b00061b0436186a52e7a4c94086875902ed00de00186a10d861a9421b85392e7a04349924035801a1b0404640258202081200ac0030d865892006c00d0e061be42e4400d80061a8c35086c1001a10fc21a8d3b004a000c006843f1a76239415d836511c10036360864f0d824f7a004c41500d9000e00a800300161b0401a85e5007a00340048c831a263404b48878324221cf401b83ff2926193c696403780161b0c307807519da00cc01b923f026a32c2004c6c1001a00f401a85e5002a000c00587050e020024105923f04c20a7c00c81d7007e5a4402c8d0b0532358c3c392110f561cf4168837b008a0ffca49864f1ac9016600596910e021c14105829f03ae0064130923f0bca1c0c37c86c30d020164030837b012201d401b8135195e32fc08d84f90bfe32da048c73d0e8648443d78d6305a20a5c67f406180b21b04380800b0e0a082c14f81d7003248fc2f280450e7a48446b183390125016636083ff0c9e0a9a022c6c300ea00dc09a9742807f00f4380800b0e0a0024105829f03ae0a3c360800d006a179400a8003191e31fc340867f1ac6324c64a878d0c9e17fc3f583ff00c1003601e8035002a000c00587050d821c04006820b051e00fc0228c8f18fe3214640814b1926193c1ff85e50d820cd417d949f0f1a1fac33f8c950bfe0182022c6c3047a2f14657815519a500fe0058015001a320c695800b0d8605645e28cb0807b002c01e81e1041e015401f8c8319620564695403f807e00f40f0820f00aa0164105826124b200d400a80030d820114124823d1a16326c6828caf1a1e4bf4b048d0702b219fc2ff8d6c808b000c01e9259007e078410780590416098401a80150d82323c63f8c751912052c048403f807a496400181e1041e016402a80330416098401a801500161b0401f8aa1008a323c63a8c890d02024633f92fd19263254b0485ff191501163808703092e179436186b7008a342c6528d4719760a6452e83ff00ea0ac482e874303021ebcafc82d0808b1794340867f008a352c6828d4d09f217fc6a240458bca088c39e873f0fc21d2406092fd194e32a42ff8ca0807f002c6938c83193a347c04d8222807b00d400a800b001200fc01e8d2c807f002c0048ced002a34040ec8c830072000cb488d270d82003401a85e50c9e0ffc307873d2422087cb3185ff060e3482004c6c1002a003401a85e50006002c3828701007e01146478c7f0d0219fcb308c93192a1e3432780090bfe1fac1ff829300c3322cab580c12eb9011601a86c1002a003401f85e50006002c38287012d22011468586810cfe343c688864f001217fc1ff82931a0e183c39e87e124da030468496471a09011601a86c1002a003401f80390bca000cb3092110e7a1cbc1ff949301d2193c6b2831f0446588c6a5403f8bca00540018c7d19d633dc27c86810cfe33cc67d85ff19f90036006803f18fa08f4675403f84860352006c00b190633b411c8d00801300d42f286c10c9e0ffc0048623002a000c005803f190633b46809691001a183c7b186cb0e7a1b8c90894b4807f188c2f2867f007e31f46758cfd09f217fc679403f81ee1b047b1913f056a0a6c24f81b5044231fc01c823480130054001800b191e342c6938cf72d2208f40049660806b000c360877d0c9235940058d2d0cfe19bc6b740158006002c38286c10e02085400a86490efa4ff46498d2d1aca00d401f8cfb0516090c7b18a1d143619fc364403f80161c1438081df020d00d6130820b001634b467d82631a31005601a80150006) (ReplayFast.packedGroup 6 0xc36e8c030d69022633f8e0880c315e400a40358e42011200ac003011201b405f806117be00d40488015098e13345e68bdd0e3a22e2048c0bf00c22f7c044806d0c6a030414283c50121030605f8061006a00542c2811d2d8e4d845998ad3077629a205fc00f006902b6492806c81370d6c1d040898006018401a8015001e25145ef808914a218dc04d8be10c8a224c1fb955717ba2ccc2678285025207fc2a18f4b27a2414a04dc03500c2003c5ef808914a218dc4a086cd0cce1fe4132918315a64f9c07d81b5050a026c5e683c71ca2408c41b849f0996132442d92c30185026e00a803500c2003c5ef8a510ff22b4c2e686370d7646348974089813600540448035001e01845ef8a510c6e103c5f14089806a003c0308bdf011218dc5284089806a003c0308bdf01122f745e684c9002a026c08e8285078e02468148be2811300d40078061002a026c08e828504c22e1c5ef89410daa224ca2d809117c2188c5e68667078e022204dc035001e01845698b87166610ec5284061813601845b5409b80c228b404d88f52666216a04dc061249901f616695b4806f18dc01b82cb28fd0186030809b03a201f41c38fa88137018404d807d040209841bd80ad0416075416b832f205902b601a80150b0201f4100826106f61b5ca2d86230416075416b8e4520661f341c2815b2a56064c6e6409b80fa080400a9035174e0d541748a870d7200dc12887cd21420d1a03ec07d013600540148061015a29f409486bf2666020c44584511d7a216c3dd88390bb60f1c0f985e3184902b604d8015005238f405640bb8c6e093a052c54d00d9026e03e826f002901f603e8b0106f6026c58186251fa6082c50b81d505ae3dfc884824f20660484248409b80fa2c0401a889300da417c50b407d80c201f40368015006a4e4c0148623015a151c9f6407d80fa018401a86d7002a224c048945b0c4600a4097931114de515c5454091815e19747e284d708a501f601a837b27a9018601a80612726188c5448035002a160435f8acc80c3314454482cb171500d601a8b0b16d62a2401a8641006a4904b25887480b30dac13786051cbe0d5417493ad2c020e44129816f04ba25ea023c3552b6500f6263806c804b0f140364015a6d600940308bdf00fa00940308b33024a0164569801500da011c01e889317c208047bf406180c2026c05280911641029604d801500fa071c02c806d008e00f444980250dae516c7e981d50c460e143e688370f66177cb3f87dc8137005403e81c700b200f403680470b52026c9c9406180fa071c00a806d008e00f444987b506be018204dc62303d657cc580409180fa049402c8ac304023af203ec059007a26bc00a806d008e224c4fc802513b62704333831113ed016601e8059004a011c00a806d112627e433389f70d76276c418885b11ea267a02cc025008e0054036889300b22ccc5b681c723420d741af8b2106a61b5c37888f71c45016603e81250d7e01643da8075175101f635f801500da011c449871d004a011403e8be1179a2f8c312866706cd01f60238353024a1afc00a806d11261ed49ab91d100ea44e442082e117565b545d64075838e468c6e792cc807b2dc40128be513f604940e387b5175e2ba437b87d50eda4b347d4835d17062c1a00ac047004a01d403e803100ea4dac62e803d004a2f940e38015024a236c583401580fa00540909363008d005603a8b710d8e15440128b33239e21f43b3803d038e00540af407d807a01d4012867100fa2ccc5b881c70d8e15448e7887510fa3cac3b9876724fe05740d6810b065205a203ec03d0ce201d41ff802526d62f947c48c3d038e069c3b19186807b01d44e089fb0aa201f401e95a513d901f6023807513f61b1c2a891cf10ea1ecc4e093632a62357c090824d2892274203ac02500fa276c03a89f70c6a37844cf407d808e01f42be871d013602440f8409b808e4d8c03ec07d026601d409280470e3a0ffc53d8a890a8e0f1444a8f371fa601141ec407d826601d409280470e3a0ffc0128073002e151c14281c720320b2c32187cd11021ecc60e82f9008a07e457940179b32526c03e807f25a63b6400b80c92b8501d602380252a9a0cbc0238a2d00e64e4c3118025166627040e3901905961f3c440876516a215fc03a93630123086c976407596ba19c42a3815e80c346845b64047808e01d40308a870dde00945ee8c5117764b62030c06100ea009404887b514a24c445ef4091804a2ccc51681cd072a2daa03ac061008e00945908b87174e01d451f408d86a646441a582e102c2405c1794075a55a1f3401b8ba880c300944ed804713a227044cf835f25b227da023c047133e270498889f6808f009402380610d7e01d4569808d06ba2f8c35f80250cca47bc34b956d00260a12046c2e9004a46445f182512aa62f7a03ac04705d2009403a8aff18a202348c88c5504a2518442a81c91cae2a1a046c07500c20d7462a896b0d7e199441891a322221fdc44b81cb03860b0c38d84a5018501d6030804700ea2c049888a1680eb073435f82e900ea020c8d1877b06ba0e7ca5c40758d7e20c43e692ad151101860128b330dde0734a348b71008e2abc03088310f9a406451640618d7a03ec5ae4047804a011c3778b33034a1aec5b54047808e1afc41887cd004a01640e48fa880b3)) (q (ReplayFast.packedGroup 6 0x100c03643a7884601b21d2c53f00d90e8e321806c8743154c22e40158ada00521cfc56f00290e762b880148733166c00a43978b3a00521c9c5a300290e462d28014871f166400a417382e600521c5c50300290e262bd8014870f15d400a438189fa0052126c05704990dbe174836e86e7003c9e94007800e1c3a05ac03501690bb61aa82ec8387305c0e1436fa26222921b2c6bb10d1001e15c800686af493404b824f27e60d5c15893a906cd0d5e9268097049e4fcc43693a90cba525c22692f324622fac43d434f89ae170219cd73705390cce2e986cd145e113c276884f292a5654b294331858e09da194c4c905610c9e9998096864750d49dc9394863f583412743198c6a01b218ad49b20b10c4658492df2bf626ca183c133221a244c77443059b120904776430385025cb456543018c0e2af217fd15d055d0bde276862e85db0bc4a8c405d80ba468c15742eb8d9a364a07dd36b01f50a969b582a4812f4dac04b42e3a6d60bb2034d36b00d10b769b58ea681174dac0454165a6d6059202ed36b00b90b6e9b58dfa85a74dac3d042d1a6d64fd2166d36b2b5507be9b581ee858b4dac3c242bba6d6308a15ad36b17350ac69b58b5a855f4dac5e942a9a6d630ba153d36b134d0a869b589b4853b4dac595429ba6d62d9a14cd36b17490a5e9b58a96851f4dac475428ba6d6277a141d36b14f10a069b58ab884f74dac5104279a6d6272a13bd36b146d09c69b58a4884db4dac4eb425da6d62a1212cd36b12cd093e9b5830b049e4c4404b424fa6d62a8a070d30b01c1092e9b58665163105c60b880148453199c1824223858e0b2c56c421f8afe059a10dc2db00d907ee1e781fa842b15ac00a4213893e1e720c8c3c100d903ee5e096d7173500d607d8e5f042600d4007806b287a143425984dd0321084e01a80fb001e397c035943d281e137426a819180f60cd207dc035287a16046bd90bd0b420e4a01ac00f0b0200d407d80a3287a1c8419a81911cbe4a1403d4191806a0a0c0c840fb8b0201ac14180fa806b00a4007803506b216049b583d9033a4cac911864f03de3e1412c9300812f085404b822918ce28141098bf104e22dfa10ac21317e22dfc10a8a05043609c4633421b96fe08545028125002a4fcc1098bf1043600d4407972d1866205c5de9601002631c40b0971f1891086e58a8b7f042a28140928931153908565bf8213042a09745de883d05c631245ea9362842b09bc6338b7f002a00a410f8c4911a604a4a61855884272dfc1bd88050426088c502837b042a449c98c9085177a004c624812b04d9085610980150446281410d82151865088e1bd822304f2093c750824a84e30494b96969b177a5444b504229842616f45f84213842608a2136c6bf23465a6c1ae81850316058498994bb162908a6136835f177a0d7404b837b263228145bf82291892425c3ae816129763d8a114cc6704da0d7c5de93f3012e0dec502801304522c52136c09718ce28149f995fa812f025c5f8880b044508863ea8174812f088404b8b1506f615ec12e8bbd16fe05ccac78a9d012a281a110c26f012f09b4057809718ce3014110426d80520d649a940978b021c84083809718e219941bd825d1eaa2ef45bf82e306ba0c04367939511361cd4a688721130a0afc4b9838b050258843428a9d0476410a12ecbf104b201645f842598e42160413b81068447088c137802904b23e8c8d1425983a2319a111c223005209ba111c35d06be2ef4174892702c224ec00a8c6704460f2c624424f849e202c00a8029189219740578bf102d605bc0b0898516fe08d445f8b77102e2ef41ae932927ba113412c9180849f0584405801527e630cc127802918925c0c638424f8cbe093a125cc3317e2092c5de832d16fd092e405801505d2249c1ae824a849f202c00a83550b02059c5f8825d049e0d741af834905d22ef212ec1610b02059c5f88c33101600549f98c710cca15cc2c5825d189200a458a94150b8109760b097030029093e619824b977e31c211ac6bf101d08a60d28bf0844716a42c59347224d088610f80f981f2005210fcc4914960214502421b86f619746388665065a2ef40188c4902561d743cf81f304a2039a10aca9d27e6118c41887cd2472154c1a9835d06be2ef417494bb068e31c4a61816104a21a42109ca9d06f62014109835d06be08545de4213842648e210ac2e9153a0b2c4058a0506a60d1c1288c710cca021c3d086db042a1f344644215a3fa41fca1a8c490b963f02109cc710f9644e43e691fd11625afa102c0af06a6197409882932a4648fc98a41fb87ae2472073c3532cca3692023c587015e011c01a8353068e039c1e941eda0d6003c32741eba6f200520f4d0d721a2155c7d541e78d7e11020eac5e9088601b20b6c16d0fc5000e00182dc800f000c00341cf8006133a0e5c0031ed90726001852a8387000c1fc41b180064a520d6c003294506a600186028327000c6144191800644520c0c003117105f6001882c82ef000c8af416980060e220b3c0031b95058e00182a882bf000c18a414b800656420a4c0032a0d04be0019156823f000c4ac411d80064fda08dc00305d5042e0019154820f000c9a1410180062dba07dc003233103b600181ec81d3000c1d640d580064622061c0030d69030600186af17e902fe4ba8f6e8123) (q (ReplayFast.packedGroup 6 0x160c0098585012e15f4385805d0502016675e83030242016202ed3f305d20d24b00834d06ba0944253805c803b4d8403e92ed001e093400e807d012a1c74976954d0dba516c9b0824d00ae13d4054809081834b7cbcf8b0881532484a29864a81231b7406180910752246204ac01326c24bb4137824c811f1aec530407d80164d8412692ec80b30eec9b4404786521bba01ac3a3007a1a2a018c77d0c9200b619a82e280531bbc2a1829a80370a741af91d28017000c402800b1af6000c02c8334801709bc001c24f0036002c01a8029068605cc0b58161012e000ca228379278e48bc15c9477074200c42e782610cca00b415a82af00fa0a0a016c665089e15cca4a90bf214e421c2ca8593050a0964167914e8007006c0148341001600d41a1817302d600741ba86dd005a160401a865d015e51dc001918101be06ba016c02906ba006c0b98bbf001600d404b802906ba1aec0b382fe8053002c01a803100524644128831f012d00a600d8173001600d404b82e906ae00a42768285064a0a62014c097253e0d5c00d834505d20b840b98161012e1aec8e0824f0b9e0bccb7081f311322d6415a401b8016160404b835500360d2c1a4825106ae0b8412785cf286a213c8e095bf0ed5006e005801b005a00d40e0801d06aa00a4359919f271e096c0604029801600b404b824f0b9e00a4176835704a223f4a1a402d8b020d546b84029801600d400d81c1154a162c1ae801d012e0d540298029271e0de435686b105720d5c5e382d3058a0622014c24f05d2072c8cf82c504a22a3200dc00b006a00c47508029001600d400e858106aa35c40ce876b024200b400d95c11b09006e04a801b012e0ba48cf824f04a2173ca1a884f10a64734400905508de0aea016c00b005200d400e81ef005a0dd447085c0805b002c2c0876b06aa35c40148035271e0bc409a402986ba006c0058035003a160404b835501ba0ddc0de86591d4235c40148753122a014c8cf812d049e094419b920903d20bac0f7875505a500a61aa800b0b0235c4750801b006a0074017802d0062070c7fa81ef07b2222432383a106f9006e00583550b0206740058035003a16041aa80a9014600a41cc801b072e038200dc00b0b0200d400e80a90052028c00d402982e200541c580528037002c01a80f907322d94023400b801603e4005838902e6033c005838902e60d543918107011e0d2c1a4827d0d660bc40cf839d002a523c00d80290269023e005838902e60d54023827d0339011e1ae824f071205cc1aa834d0d661ab435882e9073a005422695e10302466cb2982b90c420b4a005c00b1d42002c04b824f0cca011c46282a8808f093c33280970b9e1aec1aa858d2dae00a415d84ed008e09448ff8a8d1b420ad2023c58d06960d341ae82e105d2501c36780fa8017002c14b80970c6e011c207824e808f058400582db012e00a41548a7d05ee093a005c161008e05bc0be872302c2011c0b78587015e19741aa800b04b657140b4813080170dec04b8161008e093c0b7858d011e066c00597370c6e09c20cdc097049e173c2c688971136227441b88190e6a20bc9aa93e3089a254419d83bb03f6130ca4493e1054a0a648bd86870c6e47fc079879882df093c2c680fb2dae5cdc44b881900524f8c15d4047812e011c35d9152808f011c0b0819b049d011e01482e902de0584047809706aa06ec0be8723049e0dac0238319001506ee174858d05764f8c40e881f10962274127866528c24ee438d419b889e4d54b8f802914f9033e6ec86390702033c00a41898d7e0e320c0c355069a0d2c0e093b2819f0e441c980ce82cf0abc1658282816b025c3be80b502ce0b4c03d8ee306ad059e14782610d760b4c1bd8224816b01ec04b82d30b9a1df416a80b51efe1fe414040b5812e09ec22a827680d702d40c4806a816b059c03d960102e60a9c150893104f101ae03d8721066a025c10582d51de61e8c0cd818102e601ac3fa80ff0169066e099838f1d85059e0b3824e83131c842444167870e059c0c4865f275a094403d809705aa066c31192230efa4ea426b91e72cd9066e2e78e0b04961154926418982f201ec0c4833504160b547798133258a0cc20c4c179037601a403d8721071e066c0b081890ef63b0c7d186f6837701ecb9686bf04e20ad456581f920ad066e1c3839f037e17120b2d311012d038e0b282a680f742e403d800f2b6d01ee85e812106b21c8403d839b237a14342c08359033606ec390928501fa35ec0078b7c80f746f428680fd0e421604942943d00f6038c6bd433185aa193c105922320810c0e35d847c85b7025c0ff835705a90b4614082d106050ac6311877d28b61b5c1588a450c6e2ee2158c6310c4a290a0c5c35704f20ac403486f70ef6062c09093632b6d0ac61e791d30afe4d9c1e791d30afe1c8426b888b0dee47343bd8ec304f20a6cadb83af0a2650cc0c284eb02c2005205bc357066201a4158828104f20f4423883bb0b8202dca9882da87a3130c2e0433186ae0f3c8e98721050215fc2e284c310da1cd4198924d0d0d0f3e1ab828104f21bdc3ea81c71f510f361c0821487930ffc1f4406d885601b21e2c40900d90f0e203806c8783103403643b9882201b21dac41900d90ece20e806c80e701cc03643b18c7a01b21d7c54700d90eb6266806c8757) (ReplayFast.packedGroup 6 0x4747cf8a32823b000c07c80fb05f61c7495182b1016e0b2c3458117a0fe216a084d3930005041e00185810e3a4b4a081c179024e04cc7a040b7801e03ec17d8285224202dc09989b9024e040c1d78f408207000c007871d25462ce41588f9e816f03ec17d85810206003c07d828505f62cdc0078a25074601cc1d78025020e01b41ad87ed154e20dc05b4107801e16045128103075e01cc9958e268207000c007871d254616fc59c82b12bbd03ee007832f01e103e604689be80b7003c113805a809b399487e804d1ffa5c14384892328a903d600292b4814b0ebc0528a7c81e303c47018feb02b6439a078cfeb21ce05440ab8f771e460434002932481db07446e140e580e602ea030c3a300c103860398d98811b023407080e517422d84076835d05d203c48c88c4704a21994489879e81e32d8457b8913126103b6007828524721f343e59139188e20c4346939481cb003c14282cb160a311a070ca7f011b023453e80e1001e000c9c986230d760a140728287262212b403a8a1481cb003c142821914550386007828501c22c7c1af80830faa48e451540e383d6000a070c08d14fa000c9c98623001e0a141928e4b147902360078285039a1aec94f935701060e540d291c110821f543bd91a3070a0d7415f95c71456003c142808d01a70944a308a8281a34c4448940cfaa9a000a023c58b0b1a0e2402340c1840638ca05bc3b128cd02d66c783c11e4102ae002975481530c641d18a30814f03948d8409d813a0c12050c07307463672007c00f0005027e0b98926812f406454a40958252069c04f408f81ea0a12024c003012a0b2c007808b011e5d04671809700924eec56740498b06012204bc003001e49c438c828480934b1402480731b890256001800f0116023c4c880050006003c38c9282812304cc774408f8006338c00782c9058e5ce4a3290b7075a1a049d1864514ae3e842858a58811703c41638dc880c300f4ab040438dde268498889fc8053489c3f240139c0a43541e190da80070014009800306ad002e436888b10764734021400380161afc436884b1062225c0018351049e00a4030407d8b6648a43c5407b8a8609ca035c353189901a61d2805d804a0172001c0030025019e28b82f50d36195202ec3192805016614f81df05bd00561ce948f0029000e00280028063216c42c91fd22720c8a001c00306a60d5c018805880070c9c1a982e9012e093c2e786bb0006225c02e828b050a21b442583230d2e55b41ab405d90b6025c001805d011623d41534061ab6e474202ec897049e025c35d886d109620ec2e78357118e0d5c174835306461a5cab6825c80b30a1419682988063000c35e880f108220c444b8357006204ac8e88029049d004e0058012808f05cc00a402d87761362009c805005a004c00293ad049e56dc12886650f3d00c6136832d051500b6018802d00263af41008096806309ec0b28012805b004c00282cd05ba10ec07140298d360b8434b8322803709443cf4013803609e405080051f46004c03580290b1602da014cfa3101e44e414d80290795006e0098279000a3e8c443880f0ef244e400d807b031606142c5802982c2580419c824e803700147d18279110e20bc3bc86ef00360e04016858b2b6e00a4b50927d02c2011c0308014805b001414d8fa30a86519200dc6ef000a3e8c443882f0536150c9ba4013800a3e8c1e791d2800b0164018922300b2004c1ab800503e6390c04b401380b200c4009864f0059001602c800500ce025a002c3bb000a00c402c953104d60422002c0130036016403e80050b0600c402e8059012e54c41dd806680bb0cdc04b8723020605dc0348fb2803701f4002805d003619742429531011d006e00284f5003624d2047c0590062004c04b80691005006e002821f00ba001424383bb00b201f4018801300364d6482c808e803700c402e807d276a01e40028487077601642c18013096612d4047835305260cd43278169003643bc38990f0811f025c034918e80fb0164005401b9fc637f41df81550f463c7a002c05d0062137c02c801300fa001404791d300365e74140408f80b254c41dd93630242023c04b407d80ba00c402c801309be21cc09e80b480d31aec44382d1105e08043778279014a49f2033d2f3049d017602e80590062193a02ec0590026034a018c031002613d473d805901a20b4c04b877d0b9a016404b86bb05aa5762018d3610e1613d40688059002600c471a86d923724c0408b811c80b3016436a801300ba274c0348067014d01a600992ed0dfa07c2033c0130daa274c02e800f09ea160c0338e6900d20cbc0f8888d0df6192ca098915035101a6009871d03e1017636a800f00260dcc4e986fd25da10bc2504059801e004c1978a5e803b3b646b983a702f5004e009801d0dfa1c2c2be858500b2003c42b862300ba1aec44386f70ef21f5440192df06220d7458480691e5a0e12034c9b305920bf4404816112bd017600e857d00b2003c2c2801309ea1b7412b910d05ae3e847d88cd501810166009880500b213d436e80ed2759016600e8583002616149f980970afa01740b0888700b21de403e8103030e0614092806880fb1bf49d68b730156097a02cc5850026016202ec01d0026161404b805d00b309e402c82a080bb004c16a805c80b3080402c405d803a)))) (q (q (ReplayFast.packedGroup 6 0x3c28a41779256000a0b8c983000505be449800282d74a8c0014169801e5da20b3d58900050596a04800282bf45f40014159801e241a0a9c6ed0005053e3758002829b1c74001414b8dd2000a09cc6d70005047e36a8002823b1b4c001410f801e2fba083c00f14a903ee007828481e7003c52640ef801e2cba074c00f179d035600789b8818f003c4cb40c5801e277205ec00f17cd02e60078b388157003c51240a7801e2cda04ec00f17d90266322800280db003c58d406b801e0b5a02fc00f14a5015e0078a56809f003c553404b801e2b5a01dc00f141d00e600180f1242637446fa82451c521ba4322809d0072000c32293fd0512013cbaa95c1041100e68df811e806738a46f1823f1be900b6000806f007200cc016803b001e03c4b05805f029500ee083901b0482413a016c001007200cc01680fb0006003c36b945b00de112c22486ed00ae0ea4a0d80df05ae1bf437f803b12320014801810d021e0cac370819c805b00b47ee815b218100ce01680f1006603ec189804a8067003c078832f007201bc00080f1061201ac036851b006501b60378039089501ae0af805f8a36112a028c00304561b5c02b80e9017a065201cc003005a00040788645007203ec028831300960ab4055822e809743040a98f708073000401c8239000a012a01cc0030c8a188c016803900be547ca3f405f946628c4bcc95508073003c078803903b2017c3bf878124221cfc8d880b9250d017e00781d90072188c016805f040e098416b863e80bf188c01686bb270100b6016806b00be0bec07d406b800a0004025cbc50095018e42b800280bf08f4077803903060872025d04d02b63eea016c005005900ee0078dc9234e401c0a98f56805b00b41dd800d08a2011a019c163089100b6037844b000600b4019803b0c8a012c028d08902b63f32025c0f101de017c09c8c5f27fa08bc11882950626012c7c790f5209a42a489281b303b6098c916404b82a612ec7c8403b800603c41248243209e406c322904d04620c4c0a98f6080675d54000402d978a0002014c0030dd21bac927814b03c604749eb400180060534002802d0c8a053c130806b03e6059478d804b1e7e00a401d8d9701de540c107803300a2031400084b706a6018c11e8f0d27fa031c14f4063a3620034023873f0e921d7404c403b805254fc03540298006012c79f81651e3601ac0a6802d01e23d0437480d503be07847868f1500c600ec6cb8437087a0edc79d8f351dce3d0c9cf80f3035612a4014403b80d6078478a81df1e1a00bc00c804b1e7e059478d814f04c205340168623000a32e411e803b1e6a0f84231847f0002102c4359251014d00ee11e80ef0076059c8d8404b809601b46cb404b80d6012c1078003029a00b421b8f3b094605a490c806b029e098432281d703c23c543eb815882d3053401684371e7610f479a962f1e81059e0ee873d0f2e484412a95d51ac50596035806d2356365a036c06d1e8101ae77d816500d63c6c001800f029a00b43228005001a53c40ff82291e8d059600182bf1df6053c0a6802d0c8a01ac12182371b2e3c349fe920b051101ae001814d005a19140358a990cce05663378f4680d7000c007814d005a0014023814f0c8a03c43758623197201ac7cf8a5680d7002c7cf8a7502b24eac32e8a93134a01ac0414159808a29d20a7c00f0006053401686451e82188c0028cb905ae3c6c7d0820b1df6027496f92830592002c9bf8a0b15a2284cb4b95df1f89027600782cb25bd00b6001800f1e8a03c4016814f1e36582ca2d8ee710ae498406f82d70c6e443413a93ab10f2426c13f809c829f08fc12482451e1a365c0e28efa805b00b40a7815780064e4c548414f805a001453f85431e8100b6002814d1e8a18940068047029e0424549802d2e2505461fb8a92829f3d040028543008d05360028f41075e011a098c00f1f41011e0238a7d026204f65708002826302dc001804714fa003407880d10dae04ae0018df3024b003c14280370d7e5014b8e8a8281a3003c1974047801e011c142800d01a24c441968a3c81a3011c006800f050a0cb45d040b7811a27ba047c08d1339011e007828501e2023c1ae830f03a247640238133016d023e00785a9001a026c099808f011a26740688ee68137003c14286bf03a20ba41aa83490dea05ca023c7d3105e45ec2db8381008d0036006812d0006003c00680f10a8604947a08127013604ac51289b9166e18dc89186eb0c8a2ce433387f9056e2a9c0978b2e8257150c095409b8a8604ac0078a25137201cc713920b1046158404d8eb7209a43041348aa6824b00340928543025b003c14281d114560e545b04125801e0484006812523ae0a14095c1d1200d049607d812502660e240998355200e04ccbbb8041021a54247134125801e04cc1c480f1001a063c6cd80412376389c8269007029e07447c78a2506263b2a08ec1b122b2082a05bcf57016e401a083c1032116091c1228de3246e2b12081c23b047208dc7149237218502de0a681511dcd01b60ad81591dcd0036377811d001a28ac0548a31004a40a4185400d823a02dc039810300060e8c16580730e3a1a2c42e87910fde00340368aad008a0c2c101902880db0ebc012806c82072d841d78e270206041c4e2411d80062b8400180fb05f61c7495182b11e26) (q (ReplayFast.packedGroup 6 0x5c149da807f015900260d281650dfa1bec067801901b6032406e819f003a4aec8b680f10012044421b86771eba008c03b920b04ea010a011c019001200740d2843702ca1bfc29a80d72041002600c80c9034a00748b681650df61bf406792bb00120434a4d876e803b00640cf81a5019e007404c93b501e2008c075401d8092007404940498032037406d867702ca1bfc37e802d009212f40678005036e0504bbb81851fe5012600c819f019e00143338a931502015c2a18ae6805b06f425e401d8032037406d8677033e2a7c332830b262208a2004c019033e037406481650df6033c9da810301e20074a4d808100124a3c82c401d81ea02d200cc1a5003200b421f80f1087a10dc00e81650dfe1bf406780050082482c40d8043215e435486d8ea5009209845c04043819e01440c581850b62010a028cfe51dc23f9c73e850f01b100b600e802d157a07cc82580190222069402880cf000a01540348e3f14f901a6002854301f63114165813480ab1bbc2a18b6080a3007401680050032412c7898111034a188c021813d04ca20c47258829017221445b14043834a188c0678b22805b006408880cf000a048c0028f13034a188c0168005019e2a4453f8e3d146100b62e688311f3e521c42184c30776398c1f281d480330074021805101d600640d28623019e0014789820b157a4e040e181d900d204c200cc0eb01e2059437f86fd0df6033c00280130962139c07e801920b2083c89a8055012600b482582d925ee4c440c540138186004a028c01d02ca1beca4d80430012208c82c40098416001406781650df6069437e92bb01e200f4a4d876f067e188c32585e500a240f408280092075010e96481a50c46033c002801d256a2af4887802302ca1bec08680f1090e41649188043227a287a021c005019e0292011c1a50986033402183a7004e008c03880888087436c0388e5c803b0074067811b033603c40b280ff01d600141ec8ffd00d6051ca8682a2803b033c08d819b01e2059407f80eb000a0f647fe92b500d61bec08f80e71222263ca86825306860eb400e804281ff037c07f411b8236001478982bf034a188c15e41358cce188c09a94e3027b162c2c685ab070203c42198166826b226c44f87350faa099c344411b8222033c002811b02472a4c5198e3d1501046e08d8111000a311404e80cf18c6150c6d5411b800a044406793110dde2d8c2a18183249a43b203cc3c507560ee407890ab00f237c2089cd1b2701044604c815e81eb057c075802701ea0c02086c2ef09be03c207fc0ff22de526c0d94103a0964a3c81e40ed823e44048b8853481d703ac00483a71bfd03ae86a83b51c0903361e283c11c09032e5f980f08187030c70083b3219d030e1d583b91bfd02d600483a7078a37fc9528e00804703c41d38df08033008c00c864a805f1af435f80f8805b023c1d79066805703c405a83ad03c9009e1d383c51c01008e00c802f005a086a00cc023004e00ac00c8c17023a00bc07589190206032c0618005003200ac086968101da04d45a340cb8196009c0158019182e047401780eb12320334061822b2bce03b433a9680821b0334917410381d6006401580052e0a075409a8b2901db14b408d40eb8056008c064814701d603440b240eb829e12f2011c0cd019603ac33a802281d703440af4051a21e29741778eab216a41ec0919046805b0014b824029811a27c2000c029000238dc075800100524e0c028802c80a729cc1008a1280a300a4000805300a2001471b80eb808e03ac1d7910480a700149c18e3703aa053409995c10b02315c2df4051800a38dc477814d178a04740a9938303aa181c02880531bc6374411b8df500d604cc1ad817081d704cc0238a5d075e0094a8b806b02624302029c3b31d964132019c03301f5014670980eb20f500ce012819101d100b603980a51c4d00a6078802d005200140198051029a053c7138e290892011c2a181510c4a055a028c0050002014409e813280a300140148047005a00cc887806302d6389c31185431f3e2a4a019c005000200cc07840398dfa1bfc0204029800a00040788029006704cc992920b03620d54086881b0dfa0142014c039000200b40768de301e200cc6fa82371ba201549279503247e5064105802927fe014c0eb81e11c2605e40c68ded0e9e35fa076c039000200b4076809901be45ac7158bc51ba208a40ff800c81db378c0818bc51ba1022e0e8854301f50146031843728d500e60008039230a032c00293252eaa044c088822f02c6043484a4039800200b400280390116026408e82ad24260144a92817b0df61bfc03581ab05210146045816f2426374409980ed06b603c418683090132014422540ed961203b40c3408b855a5d54117400f801e022a0f7c00f13b107ae007830683d3003cba040e7801e039a0f1c00f0445077e00792f080072b3400141b98372000a0eec2ab0005076e0fa800283b3003c94141cb801e2b520e1c00f135505fe007817e8383003c47841bf801e201a0ddd039000506ce0078fd88363003cb0541af801e1ce20d5c00f253106a60078c7281bf003c06f41a5911a000a0cfc00f24c1066e00793d8832b003cae5418f8642000a0c5c00f2219062600794c4830f003c96f4185801e37220c1c00f29e10606a95800282fb516c001417b8006) (ReplayFast.packedGroup 6 0xba408f8001004e0d4c9268007221e28ac0558a3300ea150c0e886cd1326224400a4007800a004c000800701722d8c0d782cb2489001e009830b249a009c1a9801705d2021c165801e800300140098027000e05bc08e8353002e007c37782e903a200040468a2a800300140098027000e007c0b786ef03a20d4c165801d0c6e01540008b6100be07aa02ac00500a900060028013004e001c0b786ef003e0744165801d0c6e005c1a9807916aa016c26481330002070476f4079800a2d8202dc1d105d22d54b7184c9105201fc406835d2866027a00ec005002e009c1a980131dd63f8409980df033e07041b780012a1a028c26480892c262d3a003c005023a024400e8073074601e400380511e724e0c70b4051800a0302003c005074601cc1a9865d14b60284003810b02650076002801705d228ac054801d06ba4644128830b0cca28c4012931e803b0014515801714620094057805100b64e0c00e405b800a01a471b8f84803f0014009811f02fa1bbc00b80fb0156150c04d80ad02a63d2c0088bc52122016c00f40b3800a047c0a980111c5d02b605580a58c6e029a04dc0050dde03ec2a1813302fe3ba2048c00502fa0292046c54323aa00540484027800a026c0098f130106009c07d8aad05920234bcf86ee811b001455680fb02fa02b409c82e5163d020e0538ab30592020c0be80ad027245cc5924083800a029c78986ef032a5ae2013c0050026026c04186250c6e02b43778543002e009c007808d2e4902b60be816f027202e40568b268107042400280131e261bbc2a1888b1c8e020c99988390d321a543ea8829112e177c2c781870a86391c277888b0eca0744b92975703a6468c0ae82c30b220d7c08a40af800a43cc71b8f2e815b001405682c9155a2ad435e8916815b00141af917306fe08845b1409b8212001403580130dde02941d680010b2e02140e8800f19aa5ae2042c04f01560b1c04b40138212004a00ac38900be005203dc38905d200561c08173073a06b400a405f810a02bc0444013800a004c07d807b0026017c98880bc812b071c04a409780e637da049c00514da29fc01e812a807f07442a1803f23aa069c2c583810ec621fcbb840138212047c009809302a61bfc35f82351062474489c88410f9a1a6c17086970646025c0ad8a9501763192049c0050212004c1398a7c8027001435f81d1002e004c9dd808d2e4a406471e82bf03b2023c536961b040902360e887cf0fa61d94417815d26ea16d409d83810b165dc2009c11f0d7e054c37d86ff051a00142a18013002e074435f972523b240640ec835d14fe026c4368a830d0219fc43d408982e60e240ce408196f60e5405c407f83a20e0c9a640799c6e4b246ce403f83a2150c01f85b480ef0bec00b40718a860792003c1dd000d01a6706800680b70c4c0034059829e001a02bc14b000d01461878006809303e409280b6808703ec01796b8807734a4b5c403982c2156c0b9402fa9ca03ea016c3af00b900ae8ae8022804f02ac07d81871c7d008e26480ee8033482c38387091035005e06880068027023c07c9311016d003e16482cb1415002609982610012003c03582c9002e004c0464017841626cc7784013838e41fcbd4400f81f6002413081330026005c00c81f9041601ac76d800f1de1006600b8133001203ec0c2930f00bd005e099800901f6004c1308017018e0064010c3af227500660b78057030e3dfc08340178266002407d801304c207e417c87b71076005c0b7806b04163bc40f1953d0261005e17c87b9102603ec1d7943301c5004e05580d50026053400c8073075e005a00ed2c91e7100660b780b90ff2029a009c6ef02fe4c3a004c009002612b44e3802f2b99004e25682c704c201ac8c98913016618dc0d4903301320ebc07280f88023482c01c8274801307bc09380fa800f059437d86ff0012006400395250022016406f909b0345004600480072a4a0694067800500d600740108011074a008c0138013033207a403c90ac804f181c3254013a936004c01380ca80470714571821101850046004806b000e5494008909f041a302a008c1a50012001c71c90ed00d642bc008803b0cca072a008c06b001242bc0d280071c7243b401086bd0596199c50580111419008600280cf00d6069407d802115ea571c8574021800a033c53e801d00d6069431183ad02d2044a00ec0070012047c088801904621c3c0804007803200240b286ff0df6047c00e81cf0042008c08880072d15008e010802b0416008a015c64b0349008e010801d0012059437f86fd0df6069406780050c0217ec115802301e24aec26f80ed0026504c18e831b1c6e064c0e48b9d06c202cc793402380d639741e290df0cfe42b2010c0230012059437f86fb034a00ac04c80210312071418a402ba7e2016a010c1650df61bfca10801d0032002401580df0042050a015c01d002600140b286fb256a0f640e780cf20b2252c09b84870055008e0b286ff00120accb32401d8012059437f81a50c0e4ff400e831d06360d1a00ec009034a04fc25e4007a7fa001c18b91f10702016c1a681b92afd006600481a501b6007400c80230c0e04fc016818e8047006400e811f1856499a00cc0c901b600240d280cf000a0064119401d8192036c00481a5019e047c00281450292006611680990c0e))) (q (ReplayFast.packedGroup 6 0x279c0c884d8803f001405b8021001900760028001003e002400c82cb003a008c012865d122604cc0f581db01c10096035820b136640ca011c005003e0ebc05b401d800a006400f8009016e0074006401f802a001400f80010c46006400680091d7e130c02481ff0002188c012902a803f0004311800d003200240ff801f000a29f41d68036803f00948c74019801a002c00c801ba622003200cc005001e027407d800d0252000404c8009075e01cc00d801900660f649c18e148037001400a80fb001e027404c83af00120034094801b2706526c2cb8ee9009a3afc0c5401b800a005403980fb075e003409480e102662f1409781871ba5003e00f80130036003c0068017000a005407d812f01d2199c09c86bf021e0ccc03d4019800a00cc1ec8f36801f0014009801f01f6003406280090bca1afc00080190c46008c2a180bd02ee03a4ab6875d1f8e41fc407869b03fa0ef40074023800a004c00f80fb001a44ec062401f801a002408f8667002a054c31181e6803b0ebc039809480370034005801b0cce000431181e70019006e00d86670026003402581870252000431184da8037001407d8667002617941058f6f00d65394b9f401580b20002009c00d26220022007c6cd001e1afc17384ef0e55003e44b88430cce1c542f785f10952019410b816d079100360048013003600340088b7a801b003c2cb8005001a00140098b610002016400a801e801f00140098b610002016400a800f003a007e2e48ebf070e0144b19401d800a003c006c6ef075a0032007c001002a003c00982cb00b201cc04b8dc500d607b40e3812f1389006e0028667001e18c416580131e2635a4ae68b2506da2aca00cc64b0001005600280150002004c7898ab316c20ebc04c95cd16f5005600080050026003c5b08015075e02641b88b7a802b004c592800f05962c141854013801e0b2c00086230d760052008c0990001003e00280a7001e02ac07d80010022009404c80b9022e4e92008c0a70002003c0558011013202e488b947327490046053800100b2188c00780ab0022216c01a868b01de130c1d680b080230014000862301f620dc40685dd0d320ebc002851101f5003e00280a7001e02e407d8001013200b2007c0ab0bca0b2c05c86670d9a0564163804f05820004311835300ee01b4174800f0b9a09948c19569036a0da418587c7006204643414009800a00040058009141628ac31180111462004c04c8025280600140058a2b000200245058011002602641d74013800a0164515910f1466199c022830b14520ccc071401180161bbc51880010016004c00c82bf00210066002910f0c460056926885e80270014b164011800a00040058009141628ac00881f30c46004c926900f0cde026402e4013800a28ac05581cd1326500c4a596a28013002c008800104c206fc03580131fbe00240ef4013800a188c0df80ab221e004c004c005037e443c31181bb0b020022009ce4d0ddd002e00280010022002c00c80150036004c53f401b800a25d40128450802b00148878099003608044ba937f1c7a1b3433380151611006e0028a7f1c7a05dc5844019800a002c88780110002006c04c80bf0022014c00086230252006433394570262217a00dc0050016443c00980050002188c0178a6d007a4e02005c0050002015c005801b002629b401e80470126137a00dc005001600043118013003a29fa009c129075e09ca005c0170022000431180990976002c009801b003b0014047840f1505006e00080590022197404c84bb03e604a471e804501ce006c54a4015869e162c8cb4013800a29fc71e81771521002e002910f0c46004c00a826100321b3400580f314e6235453b81f72846217c8f791970f3e03dc1b182128017002c9c6817511164744a118a9b10961eec8e6869d00cd006654c800b14e9004e0028012802b0014094801394da29fc1b38a82802300140008623002228ac5188365231e28cc04c80248023000431180051c8638fc53f400f94620b2c05340078cca217a000c109000a0004003812901f607940e880170d7e003c432800501f629fc9ab91a310820d7417480d32321003e0028001000e04a407d81e503a21afc0214007802e001408486ef0002003c003815503a2022c05580a50165001e00281090dde04b408486ef0a86003c003835d05d200e4493400f800a0424377800f0001001e002800102121bbc003800f81f205fc256854322ea07aa003c0050212005c37780070022003c1d68013001a161c26f4011800a443c8a080aa801f0424003801d00d61bbc007804f037e431c31b8082801f01ac00781d10075001e002835b000204243778121003a005400392470f1600341c483810b16085425781a0800f001408486ef09860eb403180112e5e112c00383bb1caa06bc0408a32802b007400c8014803b00140008109002e04e4090807100aa054c51580110c6e01a200cc68d02121bbc2c5858d07120f34002835b0002042400b86ef02424eac0d0920b095e01a4006868100550056002800102121bbc090801503a24eac07d802301de01f41e380a6802b1bbc2da925b104d004e09c809100d6000409080730746004c042800f1bf1004e002920b259200649959069032e0cf402890f280030424000400794622deca6f80a68003001400986ef002e) (q (ReplayFast.packedGroup 3 0x24005801b003d002e004800f0016006c631400b80320034094803f002d00160058003800e001400080090c4600640068025001e004416580bb18c6286400185811401001600c800f000e00240088543000a0e5400f400b8032002400680bb000e002400882cb1bee060c1148e30800f001c00581290019001e00980010012188c00e800d00321afc16580611262008435f8007002a30c2010c6bf000e2c4a005c00d00321afc000800b0c46004c165800700410016002808a805300140954027800a0102012c0051e25005600a812e804700140144021800a311a00fc005188900760098005003a003405b8913003e) (ReplayFast.packedGroup 2 0x640038011001e0014001800500020024006800b0176007c094809512622804588858106b6009c33782291e9900160378001800e00440078013000a000402b8023003e1604006802909860602002c6bd0012001400c801502b6219200ac00d025209ca009c00f0017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36233 : (runProg 6 (evenMask 217) (s36233,get4 s36233 0) p36233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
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
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36233 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R (R Z7470 u80 80) u108 108),(R u1 Z4 1)⟩,⟨Z882,(R Z5042 u114 114),Z882,Z882⟩,⟨Z1819,(R Z5666 u114 114),Z1819,Z1819⟩,⟨Z2646,(R Z6841 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3866,(R Z7614 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1115,(R Z5152 u84 84),Z1115,Z1115⟩,⟨Z1960,Z5982,Z1960,Z1960⟩,⟨(R u56 Z2897 56),(R Z6939 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4246,(R Z7804 u108 108),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),(R Z5286 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6406,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),Z7094,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R (R Z4679 u114 114) u117 117),Z663,Z663⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5408 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2390 126),(R Z6727 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7499,(R u65 Z26 65)⟩,⟨Z941,(R Z5071 u84 84),Z941,Z941⟩,⟨Z1835,(R Z5711 u114 114),Z1835,Z1835⟩,⟨Z2665,Z6868,Z2665,Z2665⟩⟩,⟨⟨Z284,(R Z4049 u84 84),(R (R Z7648 u28 28) u108 108),Z284⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6074,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R (R Z4298 u90 90) u117 117),(R Z7843 u108 108),Z440⟩,⟨Z1388,(R Z5319 u90 90),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z6506,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7130 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z704 u80 80),(R Z4914 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1659,(R Z5467 u114 114),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z6750,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3530,(R Z7302 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7529 u28 28),(R u1 Z42 1)⟩,⟨Z980,(R Z5095 u84 84),Z980,Z980⟩,⟨(R Z1865 u108 108),Z5769,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2684 56),Z6889,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4122 u84 84),(R Z7723 u108 108),(R u7 Z316 7)⟩,⟨(R u56 Z1189 56),Z5212,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2023 71),Z6166,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4437,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u93 Z1485 93),(R Z5353 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2254,(R Z6586 u108 108),Z2254,Z2254⟩,⟨Z3353,(R Z7163 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R Z4944 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R Z5504 u117 117),Z1723,Z1723⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6787 u80 80),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3575,(R Z7409 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,Z7581,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5130 u84 84),Z1076,Z1076⟩,⟨(R Z1923 u117 117),(R Z5833 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4166 u84 84) u114 114),(R Z7754 u28 28),(R u71 Z333 71)⟩,⟨Z1235,Z5250,Z1235,Z1235⟩,⟨Z2078,(R Z6330 u80 80),Z2078,Z2078⟩,⟨(R Z3092 u64 64),(R (R Z7072 u28 28) u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z599,(R Z4568 u114 114),Z599,Z599⟩,⟨(R u63 Z1562 63),(R (R Z5376 u90 90) u114 114),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2323,(R Z6674 u108 108),Z2323,Z2323⟩,⟨Z3427,Z7210,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4992,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u114 114),Z5627,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2585 u54 54),Z6811,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3642,(R Z7442 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7481 u80 80),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5052 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5681 u114 114),Z1823,Z1823⟩,⟨Z2651,(R Z6847 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7623 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R Z5166 u84 84) u114 114),Z1123,Z1123⟩,⟨Z1966,Z5998,Z1966,Z1966⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6949 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4263 u90 90),(R Z7812 u108 108),(R u1 Z392 1)⟩,⟨Z1369,(R Z5292 u114 114),Z1369,Z1369⟩,⟨Z2138,Z6426,Z2138,Z2138⟩,⟨(R u126 Z3208 126),Z7099,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1634,Z5436,Z1634,Z1634⟩,⟨Z2396,Z6734,Z2396,Z2396⟩,⟨Z3503,(R Z7274 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,Z7507,(R u65 Z30 65)⟩,⟨Z956,(R (R Z5077 u84 84) u90 90),Z956,Z956⟩,⟨Z1839,(R Z5728 u117 117),Z1839,Z1839⟩,⟨Z2669,Z6876,Z2669,Z2669⟩⟩,⟨⟨Z290,(R Z4058 u90 90),(R Z7678 u108 108),Z290⟩,⟨(R u7 Z1149 7),(R Z5196 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6098,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4307 u90 90),Z7848,(R u12 Z456 12)⟩,⟨Z1392,(R (R Z5323 u90 90) u117 117),Z1392,Z1392⟩,⟨(R u107 Z2226 107),(R Z6517 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,(R Z7135 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4921 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5482 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6756,Z2454,Z2454⟩,⟨Z3546,(R Z7328 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R Z7542 u108 108),(R u65 Z63 65)⟩,⟨Z989,(R Z5100 u84 84),Z989,Z989⟩,⟨(R Z1869 u108 108),(R Z5777 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6893,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4130 u84 84),(R Z7729 u108 108),(R u71 Z320 71)⟩,⟨(R u56 Z1197 56),(R Z5218 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2044 56),(R Z6194 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3020 57),(R Z7049 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4446 u114 114),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5358 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u12 Z2258 12),(R Z6614 u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3373,(R Z7167 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4948 u90 90) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1734,(R Z5594 u117 117),Z1734,Z1734⟩,⟨(R (R Z2506 u80 80) u108 108),Z6793,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3613,(R Z7415 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R Z7588 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5134 u84 84) u117 117),Z1088,Z1088⟩,⟨Z1931,Z5845,Z1931,Z1931⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6922 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4174 u84 84) u117 117),(R Z7761 u28 28),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5256,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2082 u120 120),(R Z6342 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3106,(R (R Z7078 u80 80) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R Z625 u29 29),Z4582,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R Z5390 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,(R Z6690 u108 108),Z2336,Z2336⟩,⟨Z3443,(R Z7223 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z851 65),Z5007,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),(R Z5634 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,Z6816,Z2620,Z2620⟩,⟨Z3649,(R (R Z7447 u28 28) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R Z7486 u80 80),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5061 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1827,Z5691,Z1827,Z1827⟩,⟨Z2657,Z6857,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R Z7628 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R (R Z5172 u84 84) u114 114),Z1127,Z1127⟩,⟨Z1973,(R Z6014 u108 108),Z1973,Z1973⟩,⟨(R u57 Z2936 57),(R Z6967 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4271 u90 90),Z7822,(R u65 Z421 65)⟩,⟨Z1374,(R Z5298 u114 114),Z1374,Z1374⟩,⟨(R Z2157 u46 46),Z6446,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3230 63),Z7104,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z685,(R Z4904 u84 84),Z685,Z685⟩,⟨Z1643,(R Z5448 u114 114),Z1643,Z1643⟩,⟨(R u63 Z2411 63),Z6739,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3510,Z7286,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7517,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,(R (R Z5739 u114 114) u117 117),Z1848,Z1848⟩,⟨(R u56 Z2673 56),(R Z6880 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z294,Z4082,(R Z7695 u28 28),Z294⟩,⟨(R u71 Z1165 71),(R Z5201 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z6126,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R Z7023 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4342,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),(R Z6534 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3328,Z7145,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5488 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z6764 u80 80),Z2472,Z2472⟩,⟨Z3563,(R Z7400 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R Z7561 u108 108),(R u65 Z67 65)⟩,⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨Z1893,(R Z5817 u114 114),Z1893,Z1893⟩,⟨Z2731,(R Z6897 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z325 71),(R Z4143 u84 84),(R Z7742 u28 28),(R u71 Z325 71)⟩,⟨Z1203,Z5237,Z1203,Z1203⟩,⟨Z2057,(R Z6294 u80 80),Z2057,Z2057⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4474,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5365 u90 90),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u12 Z2262 12),(R Z6638 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3380,(R (R Z7192 u28 28) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z777 12),Z4958,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1749,(R Z5604 u117 117),Z1749,Z1749⟩,⟨(R u57 Z2515 57),Z6801,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,(R Z7420 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3854,(R Z7592 u28 28),(R u12 Z158 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5141 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5858 u114 114) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6927,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4190 u90 90),(R Z7768 u28 28),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5266,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2100 57),Z6370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u108 108),Z7084,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z632,(R Z4635 u117 117),Z632,Z632⟩,⟨Z1584,(R Z5395 u90 90),Z1584,Z1584⟩,⟨(R Z2346 u125 125),Z6713,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5641 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,(R Z6829 u28 28),Z2635,Z2635⟩,⟨Z3656,(R (R Z7451 u28 28) u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7494,(R u65 Z22 65)⟩,⟨Z926,(R Z5066 u84 84),Z926,Z926⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨Z2661,Z6862,Z2661,Z2661⟩⟩,⟨⟨Z268,Z3883,(R Z7633 u28 28),Z268⟩,⟨(R u7 Z1135 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6982 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4290 u90 90) u114 114),(R Z7827 u108 108),(R u65 Z428 65)⟩,⟨Z1379,(R Z5308 u117 117),Z1379,Z1379⟩,⟨(R Z2162 u46 46),Z6486,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7120,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4909 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5458 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2428 107),(R Z6744 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7294 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z973,(R Z5090 u84 84),Z973,Z973⟩,⟨Z1856,Z5761,Z1856,Z1856⟩,⟨Z2680,Z6885,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z305 7),(R Z4098 u114 114),Z7713,(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5206 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6149,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7029,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4355 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5347 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6554 u28 28) u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3339,Z7150,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4939 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5494 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6782 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3569,(R Z7405 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,Z7565,(R u65 Z71 65)⟩,⟨(R u93 Z1051 93),(R (R Z5123 u84 84) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1919,(R Z5823 u114 114),Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z6905,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4149 u84 84),(R Z7749 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5242,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2069,(R (R Z6309 u28 28) u80 80),Z2069,Z2069⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7064 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4506,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1542 126),(R (R Z5369 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6658 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R (R Z7198 u80 80) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),Z4981,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u114 114),(R Z5613 u117 117),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2556 u114 114) u117 117),Z6805,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3632,(R Z7436 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3861,(R Z7596 u28 28),(R Z189 u76 76)⟩,⟨Z1108,(R Z5146 u84 84),Z1108,Z1108⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6934 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4228,(R Z7799 u108 108),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5272,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R Z6386 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z7088,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,Z4666,Z652,Z652⟩,⟨(R Z1604 u127 127),(R Z5401 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),Z6718,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R (R Z7253 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z875,Z5031,Z875,Z875⟩,⟨(R u107 Z1805 107),Z5656,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2642,Z6837,Z2642,Z2642⟩,⟨Z3670,(R Z7463 u80 80),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7472 u80 80),(R u1 Z6 1)⟩,⟨Z884,(R (R Z5043 u114 114) u117 117),Z884,Z884⟩,⟨Z1820,(R Z5668 u117 117),Z1820,Z1820⟩,⟨Z2647,(R Z6843 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3868,(R Z7619 u108 108),Z194⟩,⟨Z1118,(R (R Z5153 u84 84) u117 117),Z1118,Z1118⟩,⟨Z1961,Z5986,Z1961,Z1961⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z6940 u80 80),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,Z7806,(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),Z5287,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6410 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),Z7096,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4686 u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5410 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6731,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R Z7268 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7500,(R u65 Z27 65)⟩,⟨Z942,(R (R Z5073 u84 84) u90 90),Z942,Z942⟩,⟨Z1836,Z5715,Z1836,Z1836⟩,⟨Z2666,Z6869,Z2666,Z2666⟩⟩,⟨⟨Z287,(R Z4051 u84 84),(R Z7650 u28 28),Z287⟩,⟨(R u7 Z1145 7),(R (R Z5188 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6078,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z446,(R (R Z4299 u90 90) u117 117),(R Z7844 u108 108),Z446⟩,⟨Z1389,(R Z5320 u90 90),Z1389,Z1389⟩,⟨(R Z2186 u108 108),Z6510,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7132 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z705,(R (R Z4915 u84 84) u114 114),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5469 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z6751,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,(R (R Z7303 u80 80) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R Z7530 u28 28),(R u1 Z43 1)⟩,⟨Z982,(R (R Z5096 u84 84) u114 114),Z982,Z982⟩,⟨(R Z1866 u108 108),Z5772,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2685 56),Z6890,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4123 u84 84),Z7725,(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),Z5214,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2030,(R Z6174 u80 80),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7042,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4439,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1487 93),(R Z5355 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2255 12),Z6594,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨Z761,(R Z4945 u90 90),Z761,Z761⟩,⟨Z1724,Z5590,Z1724,Z1724⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6788 u80 80),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3579,(R Z7410 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,Z7583,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5131 u84 84),Z1077,Z1077⟩,⟨Z1924,(R Z5838 u114 114),Z1924,Z1924⟩,⟨(R u56 Z2826 56),(R Z6913 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z334,(R (R Z4167 u84 84) u114 114),(R (R Z7755 u28 28) u108 108),Z334⟩,⟨(R u57 Z1239 57),Z5251,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),(R (R Z6333 u80 80) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7074 u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z603,Z4570,Z603,Z603⟩,⟨(R u63 Z1563 63),(R Z5377 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2325,Z6678,Z2325,Z2325⟩,⟨Z3433,(R Z7211 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),(R Z4996 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u114 114),(R Z5628 u117 117),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R Z2586 u54 54),Z6813,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3644,(R (R Z7444 u28 28) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R (R Z7483 u80 80) u108 108),(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5057 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1824,(R Z5683 u117 117),Z1824,Z1824⟩,⟨Z2652,(R Z6852 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,Z7625,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5167 u84 84),Z1124,Z1124⟩,⟨Z1969,Z6002,Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6955 u108 108),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),(R Z7813 u108 108),(R u1 Z398 1)⟩,⟨Z1370,Z5293,Z1370,Z1370⟩,⟨Z2140,Z6430,Z2140,Z2140⟩,⟨(R u126 Z3209 126),Z7100,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4714 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1637,(R Z5437 u114 114),Z1637,Z1637⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7508 u108 108),(R u65 Z31 65)⟩,⟨Z958,(R (R Z5078 u84 84) u90 90),Z958,Z958⟩,⟨Z1844,Z5730,Z1844,Z1844⟩,⟨Z2670,Z6877,Z2670,Z2670⟩⟩,⟨⟨Z291,(R Z4059 u90 90),(R Z7689 u28 28),Z291⟩,⟨(R u71 Z1158 71),(R Z5197 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6102,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7011,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,(R Z4308 u90 90),(R Z7849 u108 108),Z459⟩,⟨Z1393,(R Z5325 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2228 107),(R Z6518 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,(R Z7136 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),Z5483,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6757,Z2459,Z2459⟩,⟨Z3547,(R Z7354 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R Z7553 u108 108),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R Z5115 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1870 u108 108),(R Z5779 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6894,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4138 u84 84),Z7732,(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),Z5220,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2046 56),Z6214,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4450,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5359 u90 90) u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2259,Z6622,Z2259,Z2259⟩,⟨Z3375,(R Z7168 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z772,(R Z4950 u90 90),Z772,Z772⟩,⟨Z1735,Z5596,Z1735,Z1735⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,⟨Z3614,(R Z7417 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5136 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,(R Z5848 u117 117),Z1937,Z1937⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6924,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4181 u84 84),(R (R Z7764 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5261,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨Z3115,(R Z7080 u80 80),Z3115,Z3115⟩⟩,⟨⟨(R u93 Z628 93),Z4621,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1580 93),(R (R Z5391 u90 90) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2342 u125 125),(R Z6694 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,Z7226,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨Z2623,Z6817,Z2623,Z2623⟩,⟨Z3651,(R (R Z7448 u28 28) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R Z7488 u80 80),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5062 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1828,(R (R Z5694 u114 114) u117 117),Z1828,Z1828⟩,⟨Z2658,Z6858,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R Z7629 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5173 u84 84),Z1128,Z1128⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨(R u57 Z2939 57),(R Z6972 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4274 u90 90),(R Z7823 u108 108),(R u65 Z422 65)⟩,⟨Z1375,(R (R Z5299 u114 114) u117 117),Z1375,Z1375⟩,⟨(R Z2159 u46 46),Z6450,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3231 63),Z7107,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z695,(R (R Z4905 u84 84) u90 90),Z695,Z695⟩,⟨Z1650,(R Z5450 u117 117),Z1650,Z1650⟩,⟨(R u63 Z2415 63),Z6740,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3512,(R Z7287 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7518 u108 108),Z35⟩,⟨(R Z968 u84 84),(R (R Z5083 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1850,(R Z5741 u114 114),Z1850,Z1850⟩,⟨(R u56 Z2677 56),Z6881,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z295,Z4083,(R Z7696 u28 28),Z295⟩,⟨(R u71 Z1167 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z6130 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4343,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5344 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6538 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3333,Z7146,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4931 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6765,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,(R (R Z7401 u28 28) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R Z7562 u108 108),(R u65 Z68 65)⟩,⟨(R Z1044 u29 29),(R Z5120 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1898,Z5818,Z1898,Z1898⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z326 71),(R Z4144 u84 84),(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨Z1210,Z5239,Z1210,Z1210⟩,⟨Z2058,(R Z6298 u80 80),Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7060,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4490 u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5366 u90 90),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨Z3382,(R Z7194 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z778,Z4959,Z778,Z778⟩,⟨Z1751,Z5606,Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R Z6802 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3618,(R Z7421 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,(R (R Z7593 u28 28) u108 108),(R u12 Z161 12)⟩,⟨Z1103,(R (R Z5142 u84 84) u114 114),Z1103,Z1103⟩,⟨Z1951,(R Z5864 u117 117),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6928 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),Z7774,(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5269,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),Z6374,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3121 u108 108),(R Z7085 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4650 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1585,(R (R Z5397 u90 90) u114 114),Z1585,Z1585⟩,⟨(R Z2347 u125 125),Z6715,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,(R Z7244 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨(R u107 Z1793 107),Z5645,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2637,Z6831,Z2637,Z2637⟩,⟨Z3658,(R (R Z7452 u28 28) u80 80),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7496,(R u65 Z23 65)⟩,⟨Z932,(R (R Z5067 u84 84) u114 114),Z932,Z932⟩,⟨Z1832,(R Z5703 u117 117),Z1832,Z1832⟩,⟨Z2662,Z6864,Z2662,Z2662⟩⟩,⟨⟨Z269,Z3884,Z7635,Z269⟩,⟨(R u7 Z1137 7),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z6050,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z6987,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4291 u90 90) u114 114),(R Z7828 u108 108),(R u65 Z430 65)⟩,⟨Z1381,(R Z5314 u90 90),Z1381,Z1381⟩,⟨Z2171,(R Z6493 u28 28),Z2171,Z2171⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7123,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z701 u80 80),(R Z4910 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1656 u80 80),Z5462,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2429,Z6745,Z2429,Z2429⟩,⟨Z3521,(R (R Z7297 u28 28) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7523 u28 28),(R u1 Z39 1)⟩,⟨Z974,(R Z5091 u84 84),Z974,Z974⟩,⟨Z1857,(R Z5762 u114 114),Z1857,Z1857⟩,⟨Z2681,(R Z6886 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z306 7),(R Z4099 u114 114),(R Z7714 u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5209,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6150,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7031 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,Z4362,Z493,Z493⟩,⟨(R u93 Z1475 93),(R (R Z5348 u90 90) u117 117),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6562 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3341,Z7153,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),(R Z4940 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R (R Z5495 u114 114) u117 117),Z1712,Z1712⟩,⟨Z2482,(R (R Z6783 u28 28) u80 80),Z2482,Z2482⟩,⟨Z3570,(R Z7406 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z7566,Z87⟩,⟨(R u93 Z1054 93),(R Z5125 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1920 u117 117),(R (R Z5824 u114 114) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6906,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4150 u84 84),(R (R Z7750 u28 28) u108 108),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R Z5243 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2071,(R (R Z6310 u28 28) u80 80),Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R Z7068 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4523,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1546 126),(R Z5371 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6666,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R Z7200 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),Z4983,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨Z2576,Z6806,Z2576,Z2576⟩,⟨Z3633,(R Z7437 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3862,Z7607,(R Z190 u84 84)⟩,⟨Z1109,(R Z5149 u84 84),Z1109,Z1109⟩,⟨Z1955,(R Z5970 u80 80),Z1955,Z1955⟩,⟨(R u56 Z2884 56),(R Z6935 u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4230 u114 114),Z7800,(R u71 Z363 71)⟩,⟨Z1341,(R Z5273 u117 117),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6394,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z7090,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4668,Z653,Z653⟩,⟨Z1606,(R (R Z5403 u90 90) u114 114),Z1606,Z1606⟩,⟨(R u126 Z2384 126),Z6723,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3458,(R Z7255 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z877,Z5034,Z877,Z877⟩,⟨(R u107 Z1808 107),(R Z5657 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2643,Z6838,Z2643,Z2643⟩,⟨Z3671,(R (R Z7464 u80 80) u108 108),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7474 u80 80),(R u1 Z7 1)⟩,⟨Z885,(R Z5045 u114 114),Z885,Z885⟩,⟨Z1821,Z5670,Z1821,Z1821⟩,⟨Z2648,(R (R Z6844 u28 28) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7621,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5155 u84 84),Z1119,Z1119⟩,⟨Z1962,(R Z5990 u28 28),Z1962,Z1962⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z6941 u80 80),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4254 u90 90),(R Z7808 u108 108),(R Z386 u80 80)⟩,⟨(R Z1365 u28 28),(R Z5288 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2128 121),Z6418,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7097 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4688 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),Z6732,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z7270,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7502 u28 28),(R u65 Z28 65)⟩,⟨Z943,(R (R Z5075 u84 84) u90 90),Z943,Z943⟩,⟨Z1837,Z5725,Z1837,Z1837⟩,⟨(R u56 Z2667 56),(R Z6870 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z288,Z4054,(R Z7663 u108 108),Z288⟩,⟨(R u7 Z1146 7),(R Z5193 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6082,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4300 u90 90) u117 117),(R Z7845 u108 108),(R u12 Z452 12)⟩,⟨Z1390,(R (R Z5321 u90 90) u114 114),Z1390,Z1390⟩,⟨Z2187,Z6513,Z2187,Z2187⟩,⟨Z3317,(R (R Z7133 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R Z4916 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2440 107),Z6753,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3534,(R Z7316 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R Z7535 u108 108),(R u1 Z45 1)⟩,⟨Z983,(R Z5097 u84 84),Z983,Z983⟩,⟨Z1867,(R Z5774 u114 114),Z1867,Z1867⟩,⟨Z2700,(R Z6891 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4126 u84 84) u90 90),(R Z7727 u108 108),(R u71 Z318 71)⟩,⟨Z1193,Z5215,Z1193,Z1193⟩,⟨Z2041,Z6178,Z2041,Z2041⟩,⟨Z3018,(R Z7043 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z538 107),Z4440,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1490 93),(R Z5356 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2256,Z6602,Z2256,Z2256⟩,⟨Z3359,Z7165,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z4946 u90 90) u114 114),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1726,(R Z5592 u114 114),Z1726,Z1726⟩,⟨(R Z2504 u80 80),(R (R Z6789 u80 80) u108 108),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3610,(R Z7412 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3832,(R Z7584 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5132 u84 84) u114 114),Z1079,Z1079⟩,⟨Z1925,(R (R Z5839 u114 114) u117 117),Z1925,Z1925⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6918,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4168 u84 84) u114 114),(R Z7757 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z5252 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R (R Z6334 u80 80) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7075 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z606,(R Z4575 u117 117),Z606,Z606⟩,⟨(R u63 Z1571 63),(R (R Z5378 u90 90) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2332,Z6682,Z2332,Z2332⟩,⟨Z3434,Z7216,Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨Z2613,(R Z6814 u108 108),Z2613,Z2613⟩,⟨Z3645,(R (R Z7445 u28 28) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R (R Z7484 u80 80) u108 108),(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5058 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨Z2655,Z6854,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z7626,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R (R Z5168 u84 84) u117 117),Z1125,Z1125⟩,⟨Z1971,Z6006,Z1971,Z1971⟩,⟨(R u57 Z2933 57),(R Z6961 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4268 u90 90),Z7815,(R u65 Z415 65)⟩,⟨Z1372,(R Z5294 u117 117),Z1372,Z1372⟩,⟨Z2145,(R Z6434 u108 108),Z2145,Z2145⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7102,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z683,(R Z4715 u117 117),Z683,Z683⟩,⟨Z1639,Z5441,Z1639,Z1639⟩,⟨(R u63 Z2404 63),Z6737,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3506,Z7278,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7512 u28 28),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5080 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1845,(R Z5732 u114 114),Z1845,Z1845⟩,⟨(R u56 Z2671 56),(R Z6878 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z292,Z4071,(R Z7690 u28 28),Z292⟩,⟨(R u71 Z1161 71),(R Z5198 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6114,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7012 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4327,(R Z7851 u108 108),Z473⟩,⟨Z1427,(R Z5340 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2230 107),Z6526,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7141 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5484 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z6760 u108 108),Z2461,Z2461⟩,⟨Z3548,Z7375,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R Z7557 u108 108),(R u65 Z65 65)⟩,⟨(R Z994 u28 28),(R Z5116 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R (R Z2716 u84 84) u114 114),Z6895,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4141 u84 84),(R (R Z7737 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R u56 Z1201 56),Z5235,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u56 Z2047 56),Z6226,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7054,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4455 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5361 u90 90),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u12 Z2260 12),Z6626,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3376,(R Z7169 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z774,Z4955,Z774,Z774⟩,⟨Z1740,Z5600,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7418 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R Z7590 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5138 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5853 u114 114) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u63 Z2836 63),Z6925,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4182 u84 84),(R (R Z7765 u28 28) u108 108),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5262 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u108 108),Z7082,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z629,Z4623,Z629,Z629⟩,⟨(R u93 Z1581 93),(R Z5392 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2344 u125 125),(R Z6698 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,Z7240,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z854 65),Z5013,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R Z5638 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,Z6824,Z2632,Z2632⟩,⟨Z3653,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7490,(R u65 Z20 65)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1829,(R Z5696 u114 114),Z1829,Z1829⟩,⟨Z2659,(R Z6859 u108 108),Z2659,Z2659⟩⟩,⟨⟨Z247,Z3881,Z7630,Z247⟩,⟨Z1129,(R (R Z5174 u84 84) u117 117),Z1129,Z1129⟩,⟨Z1975,Z6026,Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u90 90),Z7824,(R u65 Z424 65)⟩,⟨Z1376,(R Z5301 u114 114),Z1376,Z1376⟩,⟨Z2160,Z6462,Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7113,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,(R Z4906 u84 84),Z696,Z696⟩,⟨(R Z1653 u80 80),Z5452,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u63 Z2417 63),Z6741,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3515,(R Z7288 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,Z7520,(R u1 Z36 1)⟩,⟨Z969,(R (R (R Z5084 u84 84) u90 90) u117 117),Z969,Z969⟩,⟨Z1851,Z5745,Z1851,Z1851⟩,⟨(R u56 Z2678 56),Z6883,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z296,Z4091,Z7707,Z296⟩,⟨(R u71 Z1169 71),(R Z5203 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6138,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7026,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4346 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5345 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6542 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5490 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6779 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,(R Z7402 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R Z7563 u108 108),(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5121 u84 84) u114 114),Z1046,Z1046⟩,⟨Z1899,(R Z5819 u117 117),Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),Z6899,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4145 u84 84),(R (R Z7744 u28 28) u108 108),(R u71 Z327 71)⟩,⟨Z1222,Z5240,Z1222,Z1222⟩,⟨Z2061,(R Z6305 u80 80),Z2061,Z2061⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7061,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4498 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5367 u90 90) u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2306,Z6650,Z2306,Z2306⟩,⟨Z3384,(R Z7195 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z782,(R Z4960 u114 114),Z782,Z782⟩,⟨Z1753,Z5609,Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z6803,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7422 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3859,(R Z7594 u28 28),Z164⟩,⟨Z1105,(R Z5143 u84 84),Z1105,Z1105⟩,⟨Z1952,Z5954,Z1952,Z1952⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6932 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4202,(R Z7787 u108 108),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5270,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6378,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3123 u108 108),Z7086,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4652 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1590 93),(R Z5398 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2377 126),(R Z6716 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,(R Z7248 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z868,Z5019,Z868,Z868⟩,⟨(R u107 Z1796 107),(R Z5648 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2638,Z6834,Z2638,Z2638⟩,⟨Z3663,(R Z7459 u80 80),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7497 u108 108),(R u65 Z24 65)⟩,⟨Z938,(R Z5068 u84 84),Z938,Z938⟩,⟨Z1833,Z5709,Z1833,Z1833⟩,⟨Z2663,(R Z6865 u108 108),Z2663,Z2663⟩⟩,⟨⟨Z270,Z3885,Z7638,Z270⟩,⟨(R u7 Z1139 7),(R (R Z5181 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z6058,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6988 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4294 u90 90),Z7835,(R u65 Z431 65)⟩,⟨Z1384,(R Z5315 u90 90),Z1384,Z1384⟩,⟨Z2180,(R Z6494 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z7124 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z702 u80 80),(R Z4911 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1657 u80 80),Z5465,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2431,Z6746,Z2431,Z2431⟩,⟨Z3524,(R Z7299 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R (R Z7527 u28 28) u108 108),(R u1 Z40 1)⟩,⟨Z976,(R Z5092 u84 84),Z976,Z976⟩,⟨Z1860,Z5766,Z1860,Z1860⟩,⟨Z2682,Z6887,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),(R Z4107 u117 117),Z7715,(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5210,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z6154 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7038 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),Z4422,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u93 Z1476 93),(R Z5350 u90 90),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u107 Z2241 107),Z6574,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,(R Z7154 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R Z4941 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,(R Z5497 u114 114),Z1717,Z1717⟩,⟨Z2488,(R Z6785 u80 80),Z2488,Z2488⟩,⟨Z3572,(R (R Z7407 u80 80) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7568 u28 28),Z88⟩,⟨(R u93 Z1060 93),(R Z5127 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1921 u117 117),(R Z5826 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),Z6909,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4151 u84 84),(R Z7752 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5245,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2074,(R Z6322 u80 80),Z2074,Z2074⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7069 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4539 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1553,(R Z5374 u90 90),Z1553,Z1553⟩,⟨(R (R Z2319 u46 46) u61 61),Z6670,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,Z7204,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),(R Z4985 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u114 114),Z5625,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2581 u54 54),Z6807,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3635,(R Z7439 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3863,(R Z7608 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,(R Z5150 u84 84),Z1112,Z1112⟩,⟨Z1956,Z5974,Z1956,Z1956⟩,⟨(R u56 Z2885 56),(R (R Z6936 u28 28) u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4239 u117 117),Z7801,(R u71 Z364 71)⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6398,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7091 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,(R Z4674 u114 114),Z654,Z654⟩,⟨Z1614,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,Z7265,Z3472,Z3472⟩⟩,⟨⟨Z878,(R Z5036 u114 114),Z878,Z878⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨Z2644,(R Z6839 u28 28),Z2644,Z2644⟩,⟨Z3672,(R Z7466 u80 80),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R (R Z7479 u80 80) u108 108),(R u1 Z12 1)⟩,⟨Z887,Z5049,Z887,Z887⟩,⟨Z1822,Z5680,Z1822,Z1822⟩,⟨Z2649,(R Z6846 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z7622,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5165 u84 84),Z1121,Z1121⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z6942 u80 80) u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,(R Z4261 u90 90),Z7810,Z387⟩,⟨(R Z1366 u28 28),Z5290,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z7098,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4695 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1633,Z5435,Z1633,Z1633⟩,⟨(R u126 Z2394 126),(R Z6733 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7504,(R u65 Z29 65)⟩,⟨Z954,(R (R Z5076 u84 84) u90 90),Z954,Z954⟩,⟨Z1838,(R Z5726 u114 114),Z1838,Z1838⟩,⟨Z2668,(R Z6874 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z289,Z4055,Z7677,Z289⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6094,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6999 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4306 u90 90),Z7846,(R u12 Z453 12)⟩,⟨Z1391,(R Z5322 u90 90),Z1391,Z1391⟩,⟨(R Z2188 u108 108),Z6514,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3318,(R Z7134 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R Z4919 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5481,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2451 u127 127),(R Z6754 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,(R Z7322 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,Z7541,(R u65 Z62 65)⟩,⟨Z986,(R (R Z5098 u84 84) u117 117),Z986,Z986⟩,⟨(R Z1868 u108 108),(R (R Z5775 u114 114) u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6892,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4127 u84 84) u90 90),(R Z7728 u108 108),(R u71 Z319 71)⟩,⟨(R u56 Z1195 56),(R Z5216 u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2042 56),Z6182,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7046,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z540 u76 76),Z4443,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5357 u90 90) u114 114),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u12 Z2257 12),Z6610,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3372,Z7166,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z770 12),(R Z4947 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1729,Z5593,Z1729,Z1729⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6791 u80 80),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3611,(R (R Z7413 u28 28) u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,Z7586,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5133 u84 84),Z1082,Z1082⟩,⟨Z1928,(R Z5841 u114 114),Z1928,Z1928⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6919,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4170 u84 84),(R (R Z7759 u28 28) u108 108),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),(R Z5254 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z6338 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7077 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4581,Z621,Z621⟩,⟨(R u63 Z1572 63),(R Z5380 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2334,Z6686,Z2334,Z2334⟩,⟨Z3437,(R Z7217 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),(R Z5006 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5632 u114 114),Z1771,Z1771⟩,⟨Z2619,Z6815,Z2619,Z2619⟩,⟨Z3647,(R (R Z7446 u28 28) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R (R Z7485 u80 80) u108 108),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5060 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1826,(R Z5687 u114 114),Z1826,Z1826⟩,⟨Z2656,Z6856,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,(R Z7627 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5170 u84 84),Z1126,Z1126⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨(R u57 Z2935 57),Z6965,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4269 u90 90),Z7821,(R u65 Z418 65)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨Z2151,Z6442,Z2151,Z2151⟩,⟨(R u63 Z3229 63),(R Z7103 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z684,(R Z4716 u117 117),Z684,Z684⟩,⟨Z1641,Z5447,Z1641,Z1641⟩,⟨(R u63 Z2409 63),(R Z6738 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3509,(R Z7283 u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,Z7514,(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5081 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1847,Z5736,Z1847,Z1847⟩,⟨(R u56 Z2672 56),(R Z6879 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z293,Z4079,(R (R Z7693 u28 28) u108 108),Z293⟩,⟨(R u71 Z1163 71),(R Z5200 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z6118,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z484,Z4330,Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5341 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2232 107),Z6530,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3326,Z7143,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),Z4929,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6762,Z2463,Z2463⟩,⟨Z3550,(R Z7398 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7559,(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R Z5117 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1879,(R Z5784 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6896,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R Z7741 u28 28),(R u71 Z324 71)⟩,⟨(R u56 Z1202 56),Z5236,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2052,Z6286,Z2052,Z2052⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7055,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u12 Z551 12),Z4462,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5363 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u12 Z2261 12),Z6634,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3378,(R Z7189 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z775 12),Z4956,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1743,(R Z5602 u114 114),Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R Z6796 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R (R Z7419 u80 80) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3840,(R Z7591 u28 28),Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5140 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5855 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6926,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4184 u84 84),(R Z7766 u28 28),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5264 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2093 57),(R Z6362 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3119,Z7083,Z3119,Z3119⟩⟩,⟨⟨(R u93 Z631 93),(R Z4627 u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1582 93),(R (R Z5393 u90 90) u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2345 u125 125),Z6710,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,Z7241,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z856 65),(R Z5015 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),(R (R Z5639 u114 114) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2634,(R Z6825 u108 108),Z2634,Z2634⟩,⟨Z3654,(R (R Z7450 u28 28) u80 80),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z7491 u28 28),(R u65 Z21 65)⟩,⟨Z921,(R Z5065 u84 84),Z921,Z921⟩,⟨Z1830,(R Z5698 u117 117),Z1830,Z1830⟩,⟨Z2660,Z6861,Z2660,Z2660⟩⟩,⟨⟨Z267,Z3882,Z7632,Z267⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,Z6030,Z1976,Z1976⟩,⟨(R u57 Z2941 57),(R Z6978 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4288 u90 90),Z7825,(R u65 Z427 65)⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨(R Z2161 u46 46),Z6466,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7118 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4908 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R Z2423 u43 43),Z6743,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,(R Z7293 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z7521,(R u1 Z37 1)⟩,⟨Z971,(R (R Z5086 u84 84) u90 90),Z971,Z971⟩,⟨Z1854,(R Z5748 u117 117),Z1854,Z1854⟩,⟨(R u56 Z2679 56),Z6884,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z297,Z4095,(R Z7708 u108 108),Z297⟩,⟨(R u71 Z1171 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z6142,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2965,(R Z7027 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z491 u90 90),Z4350,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5346 u90 90) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6550 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3337,(R Z7148 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R Z4937 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6780 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,(R Z7403 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7564,(R u65 Z70 65)⟩,⟨(R Z1049 u29 29),(R Z5122 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1902,Z5821,Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z6900,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4147 u84 84),(R Z7745 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5241 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2067,(R Z6306 u80 80),Z2067,Z2067⟩,⟨(R u121 Z3048 121),Z7063,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4499 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1541 126),(R Z5368 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6654,Z2310,Z2310⟩,⟨Z3385,(R Z7197 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z811,Z4964,Z811,Z811⟩,⟨Z1756,(R Z5611 u114 114),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6804,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R (R Z7434 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3860,(R Z7595 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R (R Z5144 u84 84) u117 117),Z1106,Z1106⟩,⟨Z1953,Z5958,Z1953,Z1953⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6933 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4226,Z7798,(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5271 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2115 121),Z6382,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7087,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4659 u117 117),Z647,Z647⟩,⟨(R u93 Z1591 93),(R (R Z5399 u90 90) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2380 126),Z6717,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3455,(R Z7252 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z873,(R Z5030 u114 114),Z873,Z873⟩,⟨(R u107 Z1799 107),Z5653,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2640,(R Z6835 u108 108),Z2640,Z2640⟩,⟨Z3665,(R Z7461 u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7498,(R u65 Z25 65)⟩,⟨Z940,(R (R Z5069 u84 84) u117 117),Z940,Z940⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨Z2664,Z6867,Z2664,Z2664⟩⟩,⟨⟨Z271,Z3886,(R Z7639 u108 108),Z271⟩,⟨(R u7 Z1141 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z6062 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6993 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z436,(R Z4296 u90 90),Z7842,Z436⟩,⟨Z1385,(R Z5317 u90 90),Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z6502,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3303 126),(R Z7128 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z703,(R Z4913 u84 84),Z703,Z703⟩,⟨(R Z1658 u80 80),Z5466,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2432 107),(R Z6749 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3527,(R Z7300 u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R Z7528 u28 28),(R u1 Z41 1)⟩,⟨Z977,(R Z5094 u84 84),Z977,Z977⟩,⟨Z1863,(R Z5768 u114 114),Z1863,Z1863⟩,⟨(R u56 Z2683 56),Z6888,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z312 7),Z4114,Z7722,(R u7 Z312 7)⟩,⟨Z1182,Z5211,Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6162,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7039,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4427,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1484 93),(R Z5352 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,Z6582,Z2253,Z2253⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),(R Z4942 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1718,Z5501,Z1718,Z1718⟩,⟨(R Z2501 u108 108),(R Z6786 u80 80),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3574,(R Z7408 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R Z7578 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5128 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1922 u117 117),Z5830,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6911,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4162 u84 84),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5248,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R Z6326 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,(R Z7071 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4562,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u63 Z1560 63),(R Z5375 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6673 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R Z7205 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u114 114),(R Z5626 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2582 u54 54),(R Z6808 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3641,(R (R Z7440 u80 80) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3864,Z7612,(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R (R Z5151 u84 84) u114 114),Z1114,Z1114⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R u56 Z2888 56),(R Z6938 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4240 u117 117),Z7802,(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z5285,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6402,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z7092,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,(R Z4675 u114 114),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5406 u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6726,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,Z7266,Z3488,Z3488⟩⟩,⟨⟨Z879,Z5040,Z879,Z879⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2645,(R Z6840 u28 28),Z2645,Z2645⟩,⟨Z3675,(R Z7469 u80 80),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36233 ok36233)
