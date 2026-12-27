import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39100 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 8781623039076013375510) (lf 90117)) (node (lf 88859811120685952419553286) (lf 116561923440716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 116556688949300) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960551) (lf 1130534358689366042) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 15033171979) (lf 1044936279760633894) (lf 1155211)) (node (lf 3154468903) (lf 1116992771199516700) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1116998268757737530) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 1130514569895690302) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 116553870163979) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 126450682724392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 109959619362888) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1044936277747367944) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 9150449846254446313516) (lf 6644392003) (lf 6644392003)) (node (lf 15638225061) (lf 138001058430984) (lf 15638225061) (lf 15638225061)) (node (lf 3359031) (lf 936833394820726804) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3359091) (lf 8191327230915257237530) (lf 1204363)) (node (lf 57727112224777) (lf 14630764634) (lf 57727112224777) (lf 57727112224777)) (node (lf 981896882577490058) (lf 1035927976698921014) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16040902862) (lf 138001058660388) (lf 16040902862) (lf 16040902862))) (node (node (lf 918813498284261508) (lf 105562444922908) (lf 8191327239711350259754) (lf 918813498284261508)) (node (lf 91880723694654925561987088) (lf 105560230330396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1117009263874179130) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 1130534362850115672) (lf 1040507) (lf 1040507))) (node (node (lf 116558232961156) (lf 105560230330379) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 136347495383080) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 8486484175180238897236) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 936830095748923404) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732817) (lf 12214255668) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289283) (lf 9150566939844758159404) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257831) (lf 1130494775330652172) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 6272631656766815633428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 6494001601647080685604) (lf 4630814725)) (node (lf 1417261) (lf 112155286634524) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 8043699250522946633782) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 1130500274902138922) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 3489988619) (lf 1044946176573243466) (lf 1302667)) (node (lf 1387172460461703204) (lf 1008926169741606940) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 972894631594852500) (lf 9150485886046581620800) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153058959399813308) (lf 7010429355525432049672) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 50029725442067) (lf 1117012562409111563) (lf 50029725442067) (lf 50029725442067)) (node (lf 12886466718) (lf 116555346772008) (lf 12886466718) (lf 12886466718)) (node (lf 12913288357932668928030) (lf 1117012562409242714) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 828750301761896460) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (node (lf 1892553) (lf 100064014286900) (lf 1892553) (lf 1892553)) (node (lf 7047028777) (lf 1130507970007253012) (lf 7047028777) (lf 7047028777)) (node (lf 3244363) (lf 828755799856988180) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061023700435124228) (lf 1138728) (lf 972878685588357156) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 3892740124) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 981884782781349942) (lf 16040730831) (lf 16040730831)) (node (lf 1126035161941164210) (lf 1130522265537675312) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11879456905) (lf 7113965579) (lf 1044953874765250648) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 864785690750451752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332425) (lf 9150593972437638709312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 6494001586253917896712) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 14227767324) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 1008900880973856812) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709622460577) (lf 137999850315814) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260715) (lf 855785093665898508) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1116998268757737524) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609034) (lf 1130525562327777302) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 936856484565254164) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3359083) (lf 828750302701420570) (lf 155655)) (node (lf 15436406946) (lf 136353133035596) (lf 15436406946) (lf 15436406946)) (node (lf 58829979623499) (lf 1035951066443415604) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735143) (lf 1130500274231050272) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 868363) (lf 8781532975879558823974) (lf 1155085)) (node (lf 7449468967) (lf 116553870163996) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 1008916274136809530) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 1130531062570352702) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161240211) (lf 7114014727) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 918834384642424872) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 954875279644983372) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 8781695088973470040072) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 1032232) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 900814491930394668) (lf 15235326147) (lf 15235326147)) (node (lf 129757943185572) (lf 114358337101832) (lf 129757943185572) (lf 129757943185572)) (node (lf 3522871) (lf 6125039689778361270292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3252619) (lf 828752502127362080) (lf 1597587)) (node (lf 1400875) (lf 15033417824) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 7527136373262611120182) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315726385) (lf 1130525563267301412) (lf 7315726385) (lf 7315726385))) (node (node (lf 253969) (lf 119852807454731) (lf 972878686393663536) (lf 253969)) (node (lf 11879678096) (lf 954873077803057180) (lf 11879678096) (lf 11879678096)) (node (lf 12544308436063486623812) (lf 1117012562409111610) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056411) (lf 5460866824533992112136) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1117002668079775816) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 1008911876090232872) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305037) (lf 8486511196778003169364) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 8781316788803793485836) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808796176) (lf 13690830900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758963909) (lf 1116987273641803820) (lf 13758963909) (lf 13758963909)) (node (lf 16040911015) (lf 1130507969470382092) (lf 16040911015) (lf 16040911015)) (node (lf 3522881) (lf 7453223277486374420500) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 8781397866791225835556) (lf 13221568645)) (node (lf 24741897609229) (lf 136347495235612) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9150503894947532996662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 138002669322282) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 136348770959400) (lf 1044953873154637912) (lf 1187857)) (node (lf 1499191) (lf 1035951066443415580) (lf 1499191) (lf 1499191)) (node (lf 1777875) (lf 9150503900445091135552) (lf 1777875) (lf 1777875)) (node (lf 69826438225983) (lf 5682272789415183171592) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 123153758814219) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 119853881704488) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321375) (lf 123153758896224) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 7969714092754625363980) (lf 3277089) (lf 3277089))) (node (node (lf 6644097059) (lf 12214681654) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 116553870164020) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1044916485665652756) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457357) (lf 7453277320681902964756) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152083120300038) (lf 1138740) (lf 8781695104366632828964) (lf 9740205152083120300038)) (node (lf 103915460010125) (lf 119852807651356) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 1008906380545622070) (lf 1827023) (lf 1827023)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 9329164340) (lf 8781695132953935151192) (lf 14027202705)) (node (lf 105015777091751) (lf 1008900880973791272) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346960968) (lf 1116998268758081600) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293443) (lf 8560036922513145774088) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 868380) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695665) (lf 7379517379178834346028) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 138002266234954) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440941) (lf 8191327223218675843084) (lf 3440941) (lf 3440941))) (node (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012041) (lf 109959619084340) (lf 15638012041) (lf 15638012041)) (node (lf 109412288176132714901618730) (lf 1130493676758532122) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3162463) (lf 8560262109091584475156) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 286739) (lf 3506539) (lf 7969714100451206758426) (lf 286739)) (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 8456585268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130514567882424352) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 42334217805837) (lf 1032203) (lf 8781623047872106397734) (lf 42334217805837)) (node (lf 35737416622121) (lf 136347495383068) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1008918473160097850) (lf 1745107) (lf 1745107)) (node (lf 141303956054201) (lf 1130525565817438282) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801122323) (lf 136348770959418) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576115739) (lf 100062672109608) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825607806998102042) (lf 1008918473831350348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 6051198665889813790732) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 918828889097732140) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7010483405318030360596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3449251) (lf 909828290536620064) (lf 872488965)) (node (lf 58827831861283) (lf 16643981418) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495254455082844172) (lf 864791191127326774) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 202317388120112) (lf 101166210785318) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 385031) (lf 7113768971) (lf 8560262124484747264048) (lf 385031)) (node (lf 3959857203) (lf 1035940071326973980) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 1117015860944044090) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056413) (lf 828739306377019400) (lf 2056413) (lf 2056413))) (node (node (lf 1252030385236402182) (lf 112158642372619) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 69823216705567) (lf 105561572507688) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034767) (lf 1035944469642133588) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 828747003226963980) (lf 3244315) (lf 3244315))) (node (node (lf 105563922088080) (lf 15435874356) (lf 105563922088080) (lf 105563922088080)) (node (lf 14295867589) (lf 864791188308672564) (lf 14295867589) (lf 14295867589)) (node (lf 8121032807) (lf 1130534357749841932) (lf 8121032807) (lf 8121032807)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 8560054952304818077732) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 864785690750451740) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 8486457137089800208438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 1130534359763107882) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 94567328989228) (lf 972891881472720958) (lf 2214731785)) (node (lf 34638307581975) (lf 126450951569436) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023641) (lf 954868681233039424) (lf 2023641) (lf 2023641)) (node (lf 14093884496544365527102) (lf 7969687068957837836296) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407194820755) (lf 327708) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926222913568) (lf 123152416636968) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1117019159881777254) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8560027917512914272268) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 13690830906) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 136347495383092) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 1130493676490096662) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424597) (lf 882806691967041556) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13422895236) (lf 12885426183) (lf 8191147093527231856678) (lf 13422895236)) (node (lf 8707655931444491223180) (lf 864791188308672540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 1116992771602710582) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 138002266783818) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 94566456066088) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 918844283602698312) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 936845488643506184) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 426024) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545760) (lf 819749697295401004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181492323) (lf 1130484879457419272) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 828744804740546580) (lf 3260721) (lf 3260721))) (node (node (lf 94569074278532) (lf 12885934144) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502109321) (lf 112157300195380) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 138001058578458) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 7969687076654419230742) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 7969849208440028119066) (lf 1138821)) (node (lf 57727649128487) (lf 123159932829786) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410282221763) (lf 918834384642457654) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958118) (lf 1130534359092019232) (lf 1958118) (lf 1958118))) (node (node (lf 112709673787525) (lf 100059182235655) (lf 8560081977201117233194) (lf 112709673787525)) (node (lf 35737416605713) (lf 954868679756480540) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794259) (lf 981901273039798330) (lf 1794259) (lf 1794259)) (node (lf 1153058410315055288) (lf 118761215451224) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801122309) (lf 981890281211904064) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 119852807700520) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 1035940072937799756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257891) (lf 1130485979237498892) (lf 15638257891) (lf 15638257891)) (node (lf 3244351) (lf 8191075026037589147668) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8781505950983259668512) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 3489988636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 7822320307239519846454) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 1130514568285077542) (lf 958515) (lf 958515))) (node (node (lf 81605370723245044590002182) (lf 9329164316) (lf 1071961177267748926) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 981901273039798300) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 8456585274) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105533) (lf 6051198663690790535176) (lf 2105533) (lf 2105533))) (node (node (lf 12282224791) (lf 116556688949259) (lf 12282224791) (lf 12282224791)) (node (lf 96114251522628260181950494) (lf 112157300195368) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 8486511200076538052698) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391773) (lf 7969687071156861091852) (lf 3391773) (lf 3391773))) (node (node (lf 1008911880453079184) (lf 12214288438) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 981884780365135924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500754985) (lf 1130493676355878932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457353) (lf 7969741118750436147220) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 229383) (lf 7969786163542802956324) (lf 188423)) (node (lf 97318390292621) (lf 94565113888796) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 8265123229802647207990) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 1130511270421233712) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 105557411659787) (lf 972891882278027338) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 136347898544156) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023647) (lf 981890278997311552) (lf 2023647) (lf 2023647)) (node (lf 141303889002688) (lf 6493992579054663139336) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 119857170497674) (lf 475164) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691389089) (lf 8456585256) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 137998776573974) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457321) (lf 8560054939110678544396) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 15435874362) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 954868679756480564) (lf 14564270277) (lf 14564270277)) (node (lf 61030076801099) (lf 138001058545686) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178841) (lf 1044936278552674324) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106507) (lf 14227767307) (lf 909828290939273254) (lf 106507)) (node (lf 3288719403) (lf 981884780365135900) (lf 3288719403) (lf 3288719403)) (node (lf 123709085524113) (lf 981890277923356730) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040055) (lf 138003608961118) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 105557411708939) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 109955995041832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 981894678385999944) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 13422362664) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 981879282807029804) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1130493675550572552) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 6272586620770541846548) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1008922871206674484) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941709) (lf 138002669191194) (lf 1941709) (lf 1941709)) (node (lf 3440993) (lf 7969849206241004863510) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 6051252716781923729434) (lf 155653)) (node (lf 88859811120685952352403462) (lf 123158993305676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 119853881704500) (lf 58829174317131) (lf 58829174317131)) (node (lf 8523735147) (lf 1130493677161185312) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269899) (lf 15033524320) (lf 1071957877524906022) (lf 1269899)) (node (lf 4228243499) (lf 100064014286876) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 105561572507706) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 138002669486142) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 116557561364538) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 8456142888) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1117002667207360584) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 1071957875511640072) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 15435874344) (lf 10805829787) (lf 10805829787)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 15235326117) (lf 1130507969201946632) (lf 15235326117) (lf 15235326117)) (node (lf 3408183) (lf 7969687075554907602964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3391859) (lf 8560262112390119358490) (lf 1335435)) (node (lf 57727649128457) (lf 126458870415456) (lf 57727649128457) (lf 57727649128457)) (node (lf 981897982089117834) (lf 100062672142390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976937) (lf 1130507971080994852) (lf 7449976937) (lf 7449976937))) (node (node (lf 7527046280383705464964) (lf 112155286536203) (lf 8560262121186212380714) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1116998268757737500) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 116556688949306) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 1130531064717836382) (lf 1007723) (lf 1007723))) (node (node (lf 14228299922) (lf 105562445267008) (lf 14228299922) (lf 14228299922)) (node (lf 35738356244535) (lf 8456192040) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 981901274113589332) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 7969660049559096819724) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 475188) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758931139) (lf 1008900881645305900) (lf 13758931139) (lf 13758931139)) (node (lf 16040911075) (lf 1130496974353940492) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 6493992585651732906004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 828753601907441700) (lf 9463472261)) (node (lf 26941055131685) (lf 116553870016540) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 138001058709546) (lf 1007699) (lf 1007699))) (node (node (lf 1695883) (lf 100059182333959) (lf 118761215950936) (lf 1695883)) (node (lf 1387172460461703188) (lf 119853881704476) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990909030104334484) (lf 7822338327135587500096) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975227999) (lf 8191020976244990836744) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738724379) (lf 119855223881739) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550622) (lf 1117009263874179112) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913288357382577569822) (lf 119855224012890) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785))) (node (node (lf 6644080675) (lf 119858981978166) (lf 6644080675) (lf 6644080675)) (node (lf 1892547) (lf 105557411708980) (lf 1892547) (lf 1892547)) (node (lf 66527500509225) (lf 1130514567077117972) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293515) (lf 7453250299084138692628) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205138888510980100) (lf 11543085067) (lf 1044936279626416164) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 109955995041820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695947) (lf 8486511180285328752694) (lf 1695947) (lf 1695947)) (node (lf 991349) (lf 1130525564072607792) (lf 991349) (lf 991349))) (node (node (lf 14026940553) (lf 9329000500) (lf 1071975472529522776) (lf 14026940553)) (node (lf 105015777091763) (lf 900814488306286632) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769429) (lf 1008911878103760960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 828753600028393480) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 14630469660) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 94565113954348) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191888) (lf 138000118751274) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 114361558466572) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 112163071557696) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 105561572507700) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176133265261609002) (lf 1130531059885998102) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 936859783100186644) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 7010483408616565243930) (lf 286727)) (node (lf 126456052375714) (lf 13691240524) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979639883) (lf 1117015860944044084) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927759) (lf 138001058627616) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740152582149) (lf 1138794) (lf 972891879862108198) (lf 24740152582149)) (node (lf 7449600047) (lf 119852807700508) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 109959619084346) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988130267224) (lf 1130534361105285182) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7748434236364146507923) (lf 7114014731) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 954863182198259752) (lf 16644513974) (lf 16644513974)) (node (lf 12765696389844703002650) (lf 981896876067078220) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293453) (lf 5534689831825006821388) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 11543150636) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 127558517031076) (lf 138002669043720) (lf 127558517031076) (lf 127558517031076)) (node (lf 3359035) (lf 6272613642368306118676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3375481) (lf 828753601639006240) (lf 1597603)) (node (lf 25841543503907) (lf 15435907174) (lf 25841543503907) (lf 25841543503907)) (node (lf 1495254455082893380) (lf 7822284278442500816950) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 202317522370664) (lf 1130534359360454692) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 385041) (lf 119856096296988) (lf 1044936280431722544) (lf 385041)) (node (lf 12886352016) (lf 1008916274136809500) (lf 12886352016) (lf 12886352016)) (node (lf 12544308436063486623764) (lf 119855223881786) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 5682227753418909384712) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10256632915856606773254) (lf 112157300195339) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 1035933474257109032) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1008922871877861460) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 6051225687487578062860) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652048) (lf 14227767348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112713432342661) (lf 94566456573996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1130514566540247052) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 8191093040436098662420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 828755800930730020) (lf 10000375941)) (node (lf 26941055082509) (lf 8456044572) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 918834387998048310) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395718072385586) (lf 1130522265135022122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1140957193) (lf 94561490010123) (lf 1071984267011932264) (lf 1140957193)) (node (lf 34638307680295) (lf 123152416636956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827033) (lf 8043735284817523802176) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529118) (lf 5903633718300100444168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590831888008332066826) (lf 1117019160754192486) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1117012562409111592) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 1117015861346893920) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 828752500785184780) (lf 3178789) (lf 3178789))) (node (node (lf 3422904355) (lf 12214845494) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745221) (lf 119852807700532) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712016073) (lf 1130534358286712852) (lf 16712016073) (lf 16712016073)) (node (lf 3490125) (lf 8560081965106489327636) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9664798852) (lf 12214951990) (lf 828755801064947750) (lf 9664798852)) (node (lf 130303739076749) (lf 136347495333916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 1035927976967716918) (lf 1958095) (lf 1958095)) (node (lf 8523817079) (lf 104465953628222) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 100059450884103) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 1035922479140667432) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272277) (lf 105561572851776) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 8781397851398063046664) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 16643981340) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197630113) (lf 7527091331768779194412) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397715736690848) (lf 138003608412254) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3457325) (lf 8560262104693537964044) (lf 3457325) (lf 3457325))) (node (node (lf 10773096719422698307588) (lf 126456722931776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013061) (lf 954875276826345524) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941613) (lf 1130494776270176282) (lf 1941613) (lf 1941613)) (node (lf 3211615) (lf 8781623037976501747732) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548883) (lf 3539307) (lf 8560009910810986151962) (lf 548883)) (node (lf 22542605918217) (lf 14227947604) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 136347898544180) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 138002669240352) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 80999653353768227677749252) (lf 1138814) (lf 8781695105466144456742) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 8456192028) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 112157300195386) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 1130531063375659082) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29139004465157) (lf 8456192011) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638576050203) (lf 100064014286888) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 9150593979034708475980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 6124985642184786214924) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 666609718516678668) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506491) (lf 7453205263087864905748) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 114361558630432) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1032298) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9150449851752004452406) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 101166210834470) (lf 974965) (lf 974965))) (node (node (lf 385055) (lf 136347495137291) (lf 8781695110963702595632) (lf 385055)) (node (lf 3557187619) (lf 112157300195356) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 123153758814266) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056381) (lf 936825697433911304) (lf 2056381) (lf 2056381))) (node (node (lf 10256632915856606773254) (lf 1008922874092453972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96111964126363120197550110) (lf 918844280247222312) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 1035944470984310868) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7010456379322219577356) (lf 3277083) (lf 3277083))) (node (node (lf 123156108132496) (lf 868404) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289221) (lf 900819985864507444) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 1130485979774369812) (lf 7047274569) (lf 7047274569)) (node (lf 3260741) (lf 7010510426915794632724) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 828759099465662500) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 918828887084204060) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 954863183674900534) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 101166881923120) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 999913479236993086) (lf 3288473609)) (node (lf 65425170161703) (lf 126452293746716) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777815) (lf 9150539929242110165056) (lf 1777815) (lf 1777815)) (node (lf 17249018081) (lf 6493974564656153624584) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871821664394) (lf 11543085084) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421881) (lf 123153758814248) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018337) (lf 136347898544234) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 828753600296828940) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 14227767354) (lf 12013838499) (lf 12013838499)) (node (lf 1477237858288345156) (lf 8456192052) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 61030211084331) (lf 1130494776001740822) (lf 61030211084331) (lf 61030211084331)) (node (lf 3473749) (lf 909828289731313684) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13422952585) (lf 12885426187) (lf 8560081975002093977638) (lf 13422952585)) (node (lf 8707709976289488486540) (lf 900819985864507420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 900825483422728250) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 13960151157) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 981884783653765174) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 100059182432296) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 954873080621727816) (lf 16711950553) (lf 16711950553)) (node (lf 3547567) (lf 8191147077034557440008) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 12214255656) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595480224) (lf 819749698637578284) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 1130485978969063432) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 5903651739295679725588) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1117004865827602484) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 1130507970409906202) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 8191048005539336503318) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 8191210137324945391642) (lf 1204357)) (node (lf 57727112241161) (lf 126458467762266) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 954863182198292534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902862) (lf 1130494776941264932) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 100059182235659) (lf 1044936280029069354) (lf 112711552868493)) (node (lf 4362477613) (lf 981890277923356700) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1008922871206674490) (lf 1728707) (lf 1728707)) (node (lf 1121531562716496056) (lf 138003609157726) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10182836931262867980292) (lf 1008911876090232839) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957843482) (lf 123151745237032) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029609626) (lf 1117004865827848268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 35736342749213) (lf 11543593004) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953832472922519257092) (lf 954857687458938924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 1130488178260787212) (lf 16040927463) (lf 16040927463)) (node (lf 3277119) (lf 8560009907512451268628) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 936859783905493024) (lf 2483134469)) (node (lf 11544125578) (lf 100059182333980) (lf 11544125578) (lf 11544125578)) (node (lf 130306155323589) (lf 8265042165009354391606) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007735) (lf 138002669289510) (lf 1007735) (lf 1007735))) (node (node (lf 1187979) (lf 94560953106443) (lf 114362364133444) (lf 1187979)) (node (lf 12282388627) (lf 1035944469373550620) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 136347898544186) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941725) (lf 6124985639985762959368) (lf 1941725) (lf 1941725))) (node (node (lf 100066162565266) (lf 1008926172627337306) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691372703) (lf 1117004865827602472) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364451359) (lf 1008926170412744794) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440925) (lf 6051252709085342334988) (lf 3440925) (lf 3440925))) (node (node (lf 123158188531856) (lf 105565330604086) (lf 123158188531856) (lf 123158188531856)) (node (lf 1646787) (lf 1008906378532012084) (lf 1646787) (lf 1646787)) (node (lf 57731273269289) (lf 1130494775867523092) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490121) (lf 8191102047635353419796) (lf 3490121) (lf 3490121)))) (node (node (node (lf 319495) (lf 229387) (lf 8560081973902582349860) (lf 319495)) (node (lf 95119232770189) (lf 1116987273641295900) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8486484158687564480566) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 1130514568956166192) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 112159514787892) (lf 8191327257303536304202) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 94561490010152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826967) (lf 9150566950839874437184) (lf 1826967) (lf 1826967)) (node (lf 3162371) (lf 828752500516749320) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 12885426204) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197744825) (lf 819749693805723692) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556769312) (lf 137999045009434) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162411) (lf 828759097855049740) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 868410) (lf 15235080355) (lf 15235080355)) (node (lf 15638012101) (lf 981890277923356724) (lf 15638012101) (lf 15638012101)) (node (lf 61030076801067) (lf 1130507970141470742) (lf 61030076801067) (lf 61030076801067)) (node (lf 3277145) (lf 1071957876316946452) (lf 3277145) (lf 3277145)))) (node (node (node (lf 221195) (lf 14228217940) (lf 114361558679590) (lf 221195)) (node (lf 3288719399) (lf 1008906378532012060) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 1008911876090232890) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 138004280049768) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 105562444922938) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 112155286732840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 1008916276150272072) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 909828288926007304) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 13690830888) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 94565114003500) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 1130494775062216712) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 828747003763834900) (lf 3473717) (lf 3473717))) (node (node (lf 88858040197222780681601030) (lf 13422641224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 1035944469373550644) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941677) (lf 972862189759823898) (lf 1941677) (lf 1941677)) (node (lf 3490145) (lf 8191210135125922136086) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 6125039693076896153626) (lf 286725)) (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 1117012562409111604) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960527) (lf 1130494776672829472) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 15435874315) (lf 7969849215037097885734) (lf 1400971)) (node (lf 7449468971) (lf 105557411708956) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229187940496) (lf 954873077803057210) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496543863466164312) (lf 1130522266477199422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 119852807700491) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 100059450884136) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 954875278302806092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 972891877848842248) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 868392) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 900814490588217388) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 1130511267736879112) (lf 15637979301) (lf 15637979301)) (node (lf 3424567) (lf 8781343814799604269076) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3424627) (lf 8781623041275036631066) (lf 1597579)) (node (lf 10920940892388331929636) (lf 15033253984) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1679437) (lf 1116992771199549494) (lf 1679437) (lf 1679437)) (node (lf 7449976881) (lf 1130514568150859812) (lf 7449976881) (lf 7449976881))) (node (node (lf 918828891648401546) (lf 116557561364508) (lf 8781623050071129653290) (lf 918828891648401546)) (node (lf 105564995944592) (lf 105561572507676) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972369429) (lf 1008926169741606970) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007707) (lf 1130534363252768862) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 105561572507659) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 954868679756480552) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 9150566961834990714964) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 8191020978444014092300) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 12885426228) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 1008900882987483180) (lf 14295802051) (lf 14295802051)) (node (lf 15504007335) (lf 1130500272888872972) (lf 15504007335) (lf 15504007335)) (node (lf 3440961) (lf 828752501322055700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 936839992964333604) (lf 10000343173)) (node (lf 26941055131661) (lf 123151745089564) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8486421108292781178934) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 1130507971483648042) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 100059182333963) (lf 122059750834270) (lf 1695903)) (node (lf 11363716796102272647188) (lf 1117012562409111580) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 990910679573102740) (lf 8265060184905422045248) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 69826975227967) (lf 8559955857719852957704) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738740763) (lf 119856096591962) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819284126) (lf 116556688949288) (lf 12819284126) (lf 12819284126)) (node (lf 15101321435) (lf 1117012562812010586) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 7453205258689818394636) (lf 3211553) (lf 3211553))) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 1892559) (lf 109955995090996) (lf 1892559) (lf 1892559)) (node (lf 16712016103) (lf 138002669142036) (lf 16712016103) (lf 16712016103)) (node (lf 3342667) (lf 7969759133148945661972) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 11543863340) (lf 7969849213937586257956) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 112155286732828) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1008906379203444790) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 1044931878425788464) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 136347495333899) (lf 1071984268622545000) (lf 11879587985)) (node (lf 101717107957927) (lf 918828887084204072) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 1035933474525855808) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 936839991085285384) (lf 3252619) (lf 3252619))) (node (node (lf 1279039888305635348) (lf 15033171996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115557105825) (lf 1116987273641361452) (lf 106115557105825) (lf 106115557105825)) (node (lf 8302034753247350751392) (lf 138000521404464) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326251) (lf 1044936278015803404) (lf 3326251) (lf 3326251))) (node (node (lf 29139809902627) (lf 116561118134336) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638143177) (lf 918844280247222324) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 1130534358420930582) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 972891878654148628) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 7453205266386399789082) (lf 155659)) (node (lf 15436529831) (lf 119860995244116) (lf 15436529831) (lf 15436529831)) (node (lf 58829979607107) (lf 123153758814260) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523735119) (lf 1130507970812559392) (lf 8523735119) (lf 8523735119))) (node (node (lf 42333143965709) (lf 16643981319) (lf 1044949473900167206) (lf 42333143965709)) (node (lf 1450033) (lf 123151745237020) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 954875276826345530) (lf 6107586627) (lf 6107586627)) (node (lf 141303956185305) (lf 1130534361507938372) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 9329000506) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1008906378532012072) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 9150566957436944203852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 8043699245025388494892) (lf 1728707) (lf 1728707)) (node (lf 129757540286628) (lf 1130525561388253192) (lf 129757540286628) (lf 129757540286628)) (node (lf 3391803) (lf 6493974571253223391252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 873787397950750852) (lf 3408249) (lf 855785095008075808) (lf 873787397950750852)) (node (lf 58827831877675) (lf 136354877866086) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495254455082893324) (lf 8043645207327418089526) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1657385143260479536) (lf 1130496976098770982) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 647185) (lf 123151744991239) (lf 8560145030894435418160) (lf 647185)) (node (lf 1466419) (lf 109959619084316) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1035951066443415610) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105595) (lf 5903588682303826657288) (lf 2105595) (lf 2105595))) (node (node (lf 1252017190627065862) (lf 112159515033676) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705591) (lf 105560230330408) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008927827197329612) (lf 9150593983432754987092) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162395) (lf 6125012663782550487052) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972919820304) (lf 14630469684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295834821) (lf 1116987274044571692) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266394278) (lf 138002669076492) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178821) (lf 8560027921910960783380) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 936842191987621924) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 819749693805658140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 8043735279319965663286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1130525563669954602) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 94561892663303) (lf 7969876249829001691198) (lf 2214731789)) (node (lf 34638307680279) (lf 1117015860944044060) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716441) (lf 8265096213702441074752) (lf 16577716441) (lf 16577716441)) (node (lf 14093884496544902529086) (lf 828744803935240200) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897477251082) (lf 136347495776267) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 119855223881768) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 1117019159479009382) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 936838891842076684) (lf 3162407) (lf 3162407))) (node (node (lf 6644129827) (lf 12885426234) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 123151745237044) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080093896) (lf 1130488178931875862) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375445) (lf 8781442893991406600212) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109960827576452) (lf 475147) (lf 828759099599880230) (lf 109960827576452)) (node (lf 6936768500368374268044) (lf 8456142876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1035927978309894198) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 104465953677374) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 100064886734902) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 94565113888808) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 1116998269160849472) (lf 14564368585) (lf 14564368585)) (node (lf 3416479) (lf 828755799051681800) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 1032220) (lf 1302559) (lf 1302559)) (node (lf 7121298999747529801888) (lf 8043600165833586163756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746396616225063072) (lf 138004682154094) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178801) (lf 8781623033578455236620) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 12885770304) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035269) (lf 981896874993221684) (lf 128107132035269) (lf 128107132035269)) (node (lf 893035) (lf 1130496975293464602) (lf 893035) (lf 893035)) (node (lf 3244383) (lf 8781695095570539806740) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 828753601236353050) (lf 548899)) (node (lf 57727112241189) (lf 136353669906516) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 864791188308705334) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 1130525562998865952) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000833945388945089052676) (lf 94560953008139) (lf 828759099868315690) (lf 81000833945388945089052676)) (node (lf 26941055115281) (lf 900825483422728220) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295916739) (lf 1117004865827602490) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315186392) (lf 1130534361910591562) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 46731190509573) (lf 9329164346) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439015923739) (lf 105557411708968) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 1008918475173527628) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 6272559594774731063308) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 116559775957036) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 918828890439909420) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 666609718919331852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 936836693355659284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 972878685319921696) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 16644030584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 864791192469504054) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 138001058676774) (lf 958563) (lf 958563))) (node (node (lf 647199) (lf 136348770959388) (lf 114361961480254) (lf 647199)) (node (lf 3959873587) (lf 1117004865827602460) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 126450951569466) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 5682263782215928414216) (lf 2105581) (lf 2105581))) (node (node (lf 100615985488019) (lf 116555346771979) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608856825886) (lf 981896874993221672) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034719) (lf 116556689129556) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293467) (lf 7453178237092054122508) (lf 3293467) (lf 3293467))) (node (node (lf 123158188531870) (lf 16643981364) (lf 123158188531870) (lf 123158188531870)) (node (lf 13758931077) (lf 918834384642424884) (lf 13758931077) (lf 13758931077)) (node (lf 7047274537) (lf 1130488178797658132) (lf 7047274537) (lf 7047274537)) (node (lf 3342661) (lf 7231871355800711905300) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 981879282806915100) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 9150539923744552026166) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 138001058758704) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 8560262132181328658494) (lf 3288604689)) (node (lf 65425170161687) (lf 136347495776284) (lf 65425170161687) (lf 65425170161687)) (node (lf 1827027) (lf 954868682575216704) (lf 1827027) (lf 1827027)) (node (lf 17249018049) (lf 828750301493461000) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 426012) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421873) (lf 126450951569448) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818520) (lf 137997837049864) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309863) (lf 828755799320117260) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 14630469690) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098123517960) (lf 900825483422728244) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 59930565173291) (lf 1130496975025029142) (lf 59930565173291) (lf 59930565173291)) (node (lf 3490133) (lf 114361558532116) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 12886040640) (lf 855785095410728998) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 918834384642424860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724066449) (lf 918839882200645690) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 13960151163) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 100064887128118) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 3892740136) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 8265123239698251857992) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 8560081958509419560968) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 475176) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933327044768) (lf 864785690750566444) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024035) (lf 1130488177992351752) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 6051225691885624573972) (lf 3375413) (lf 3375413))) (node (node (lf 30239321546787) (lf 116561655005256) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107668971721) (lf 112158642372660) (lf 128107668971721) (lf 128107668971721)) (node (lf 892973) (lf 1130511268944838682) (lf 892973) (lf 892973)) (node (lf 3375457) (lf 828753600967917590) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 7969903251635556663322) (lf 1335429)) (node (lf 26940786647049) (lf 14630600794) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 981884780365168694) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958094) (lf 1130496975964553252) (lf 1958094) (lf 1958094))) (node (node (lf 112711552835717) (lf 3892543499) (lf 1071957877793341482) (lf 112711552835717)) (node (lf 35737416572945) (lf 1008911876090232860) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 1035944469373550650) (lf 1728659) (lf 1728659)) (node (lf 1153058409375531192) (lf 138004280246376) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10182981046450943836164) (lf 1008911878976176192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104749883086422042) (lf 126450682773544) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 112158642618444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277077) (lf 7231790286609372577804) (lf 3277077) (lf 3277077))) (node (node (lf 53328528793629) (lf 136350985551916) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953868501719538221060) (lf 8265123224305089069100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777063) (lf 1130491476795719692) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8781370836397368541204) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 999913477223727136) (lf 4630618117)) (node (lf 94569476931722) (lf 3892641820) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1130525563401519142) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 94567328481320) (lf 1044942878038360132) (lf 1302673)) (node (lf 100067571941522) (lf 1117009263874179100) (lf 100067571941522) (lf 100067571941522)) (node (lf 990910679573217476) (lf 7822320312737077985344) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941693) (lf 6493920521460625080328) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 119853881704459) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 981901273039798312) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756454942) (lf 1035947768177016922) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473693) (lf 6125039685380314759180) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (node (lf 1695945) (lf 1035927976698888244) (lf 1695945) (lf 1695945)) (node (lf 8121032777) (lf 1130500273425743892) (lf 8121032777) (lf 8121032777)) (node (lf 3162443) (lf 8560036929110215540756) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 1138716) (lf 8781442902787499622436) (lf 1122313)) (node (lf 103915460059277) (lf 94566456066076) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712335) (lf 981884781439172662) (lf 1712335) (lf 1712335)) (node (lf 1859763) (lf 114361021456432) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 116553870114827) (lf 8560262138778398425162) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 819749693805658152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568621060246) (lf 981890280339488832) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3187075) (lf 8560027915313891016712) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 13422362652) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 900814488306352172) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 137999447662624) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 7969786150348663422988) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 16643981370) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1008911876090232884) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1130514567211335702) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 7969849205141493235732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 352267) (lf 14630469643) (lf 972878685722574886) (lf 352267)) (node (lf 4228259887) (lf 1035927976698888220) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 1035933474257109050) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 138004682702958) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 112155286781963) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 116553870114856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 1035937872572366920) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 114361558433800) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 14227767336) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 1116987273641410604) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 1130496974085505032) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485))) (node (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443753096) (lf 116555346772020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906480301) (lf 1130525562596212762) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 972891878788366358) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3539303) (lf 6272613645666841002010) (lf 548869)) (node (lf 12215181474) (lf 13691076684) (lf 12215181474) (lf 12215181474)) (node (lf 58829040083011) (lf 119855223881780) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960495) (lf 1130496975696117792) (lf 7449960495) (lf 7449960495))) (node (node (lf 1663115) (lf 868359) (lf 936856485773213734) (lf 1663115)) (node (lf 4228243495) (lf 112155286781980) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 981894675969933370) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 1130525565012131902) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013756563) (lf 119856096297018) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 900819985864507432) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 9150539935839179931724) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 8560262102494514708488) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 16643981352) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 9150485875051465343020) (lf 14161584323) (lf 14161584323)) (node (lf 129757943185604) (lf 1130514566271811592) (lf 129757943185604) (lf 129757943185604)) (node (lf 3473719) (lf 6051252713483388846100) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3506547) (lf 8781695098869074690074) (lf 1335443)) (node (lf 10920940892388331913224) (lf 136354475212896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 42336231399437) (lf 100064014319670) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944113) (lf 138002669273124) (lf 7449944113) (lf 7449944113))) (node (node (lf 918828891447050372) (lf 119852807454727) (lf 114361558761520) (lf 918828891447050372)) (node (lf 12886352044) (lf 918844280247222300) (lf 12886352044) (lf 12886352044)) (node (lf 48933972254741) (lf 119853881704506) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 1130534363923857512) (lf 1007675) (lf 1007675))) (node (node (lf 14228299908) (lf 105562445430848) (lf 14228299908) (lf 14228299908)) (node (lf 69823350956087) (lf 981890277923356712) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 981901275455766612) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8559955859918876213260) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293649) (lf 13422362676) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747322053) (lf 9150620983040286703660) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 138001058463756) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 7010501419716539875348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 8560036937906308562980) (lf 11074084997)) (node (lf 59926672416811) (lf 7113867292) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 918834386655871030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 1130514568553513002) (lf 811091) (lf 811091))) (node (node (lf 113260302041226) (lf 112155286634507) (lf 127557308973160) (lf 113260302041226)) (node (lf 1387172460461588500) (lf 119855223881756) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967054547) (lf 918839884214009920) (lf 14967054547) (lf 14967054547)) (node (lf 69826975096895) (lf 8781316786604770230280) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738707987) (lf 123152416636939) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1008926169741606952) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 1035951066711900256) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 936836692818788364) (lf 3244321) (lf 3244321))) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (node (lf 126457663258818) (lf 112155286782004) (lf 126457663258818) (lf 126457663258818)) (node (lf 15638257865) (lf 1130525562193559572) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 828759098391920660) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152082650513412) (lf 425991) (lf 8560262117887677497380) (lf 9740205152082650513412)) (node (lf 130304007577741) (lf 116553870114844) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 9150593966940080570422) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 1130531061630828592) (lf 958517) (lf 958517))) (node (node (lf 14027071633) (lf 8456142859) (lf 8781650096957661364312) (lf 14027071633)) (node (lf 101717107957911) (lf 981879282806915112) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 9150620994035402981440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 8191102041038283653128) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635340) (lf 15435874332) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288670369) (lf 94566456131628) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 138001460928574) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375405) (lf 7969849200743446724620) (lf 3375405) (lf 3375405))) (node (node (lf 29140078338083) (lf 119859653066816) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270217) (lf 1008916274136809524) (lf 14564270217) (lf 14564270217)) (node (lf 109412288167125515646877738) (lf 1130491477735243802) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 8191327227616722354196) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 936836693758312474) (lf 286731)) (node (lf 126456052375714) (lf 123159530176596) (lf 126456052375714) (lf 126456052375714)) (node (lf 99739700883462732043010058) (lf 126452293746740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1130511269347491872) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42333143932933) (lf 16644137080) (lf 8560262118987189125158) (lf 42333143932933)) (node (lf 35737416622125) (lf 7114014748) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 981896874993221690) (lf 6107586579) (lf 6107586579)) (node (lf 141303956185273) (lf 138002669584458) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190509587) (lf 136347495383051) (lf 46731190509587) (lf 46731190509587)) (node (lf 16644571321) (lf 1035927976698888232) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 981896877409255500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 5903624713299868942348) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 105564659515436) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 8265060173910305767468) (lf 1859779) (lf 1859779)) (node (lf 129757942939812) (lf 1130531058946473992) (lf 129757942939812) (lf 129757942939812)) (node (lf 3440955) (lf 828750302298767380) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3424633) (lf 882806692772347936) (lf 1089541)) (node (lf 58827831894059) (lf 15436071014) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124496039062568972) (lf 8265006136212335362102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 202317522370608) (lf 1130500274633703462) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 253963) (lf 123154631229468) (lf 972891880533196848) (lf 253963)) (node (lf 3691421747) (lf 954875276826345500) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 123152416636986) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056429) (lf 6493884492663606050824) (lf 2056429) (lf 2056429))) (node (node (lf 1252030384766599174) (lf 1117004865827602443) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 69823216705583) (lf 1116998268757737512) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1008922873220038740) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 6272586616372495335436) (lf 3195163) (lf 3195163))) (node (node (lf 10625756967207516225552) (lf 15033172020) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490495621) (lf 100059450884148) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 1130525561656688652) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 6494001592850987663380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 7969759141945038684196) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 94561892663324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 8265096208204882935862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 1130531061228175402) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 94561892663307) (lf 7969903271426765963326) (lf 3288473613)) (node (lf 30239992635415) (lf 123153758814236) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054487) (lf 8486457142587358347328) (lf 14967054487) (lf 14967054487)) (node (lf 14093884496544902398014) (lf 5903651732698609958920) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590957989897410068490) (lf 136347898544139) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1035951066443415592) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 126452293779558) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 13422362682) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 7114014772) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084387) (lf 1130491477466808342) (lf 61030211084387) (lf 61030211084387)) (node (lf 3391829) (lf 855785094202769428) (lf 3391829) (lf 3391829)))) (node (node (node (lf 109960827576452) (lf 1138746) (lf 936845490656772134) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 100059450884124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 100064014712886) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 138001461477438) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 864791188308672523) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1116987273641295912) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 918844282260521032) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 828759097586614280) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 11543085096) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595545776) (lf 8264961094718503436332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1130480481410842632) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337))) (node (node (lf 11611185285) (lf 136352327729216) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 1008918473160097844) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742797) (lf 1130500273828397082) (lf 7315742797) (lf 7315742797)) (node (lf 3277151) (lf 7010456384819777716246) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 114361558581274) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 14228111444) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 900819985864540214) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 1071944680097038368) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 9328558108) (lf 7969786166841337839658) (lf 81000834017446539126980612)) (node (lf 3288703017) (lf 918839882200645660) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 112158642372666) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186360) (lf 118761215402072) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46732801187861) (lf 981890277923356683) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 116553870164008) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 1035940071595622476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 119858310889516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 954857686116761644) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400238713586335782) (lf 1130484879725854732) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3211583) (lf 7969714097152671875092) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 936853186835628064) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 94560953106460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 7527172402059630149686) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 1130507971215212582) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 8455946251) (lf 972881985465417790) (lf 647215)) (node (lf 3959840803) (lf 112158642372636) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237829) (lf 126452293746746) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105565) (lf 5903624711100845686792) (lf 2105565) (lf 2105565))) (node (node (lf 12282159251) (lf 1117009263874179083) (lf 12282159251) (lf 12282159251)) (node (lf 96114251527134608588390430) (lf 1008918473160097832) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701903) (lf 1117009264277127252) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375389) (lf 936833394283855884) (lf 3375389) (lf 3375389))) (node (node (lf 1008911880453079184) (lf 1032244) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295801989) (lf 954863182198259764) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755017) (lf 1130491477332590612) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408201) (lf 936839991890591764) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 9328361479) (lf 936845490522554404) (lf 73735)) (node (lf 97318390292645) (lf 1035922479140667420) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 954863185017077814) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1130507971886301232) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 3892740107) (lf 8560262135479863541828) (lf 9731940489)) (node (lf 65424633159703) (lf 8456585244) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728663) (lf 8265123235300205346880) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 6125057697579801018376) (lf 17248821441) (lf 17248821441))) (node (node (lf 119857371897994) (lf 12214255644) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691389105) (lf 136347495776296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315872) (lf 137998105485324) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424553) (lf 7969759128750899150860) (lf 3424553) (lf 3424553))) (node (node (lf 11476983971) (lf 15033172026) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 918839882200645684) (lf 14027399365) (lf 14027399365)) (node (lf 59930564976683) (lf 1130500273559961622) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539285) (lf 999900282278887444) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 13422911560) (lf 882806693175001126) (lf 1138699)) (node (lf 8707709976289488437388) (lf 954863182198259740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556881) (lf 954868679756480570) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 16846028984) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 105557411708935) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 105557411659816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 981894677043822664) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 8781442887394336833544) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 12885426216) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 918828887084318764) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 1130491476527284232) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 6125012668180596998164) (lf 3391797) (lf 3391797))) (node (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 981901273039798324) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 1130514567479771162) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 855785094336987158) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 972891879056801818) (lf 1597573)) (node (lf 57727649128485) (lf 136354072559706) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982156300426) (lf 1008906378532044854) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040902862) (lf 1130500274499485732) (lf 16040902862) (lf 16040902862))) (node (node (lf 774698310208405636) (lf 105557411463179) (lf 7969849217236121141290) (lf 774698310208405636)) (node (lf 4362477609) (lf 1035933474257109020) (lf 4362477609) (lf 4362477609)) (node (lf 14698569923) (lf 116555346772026) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 138004682899566) (lf 2056315) (lf 2056315))) (node (node (lf 10000416900) (lf 1035933476740448320) (lf 10000416900) (lf 10000416900)) (node (lf 12953559213) (lf 7114014760) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 1117004866230616140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326229) (lf 7453151215494289850380) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293663) (lf 11543756844) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490495683) (lf 981879283881033772) (lf 13490495683) (lf 13490495683)) (node (lf 16577798375) (lf 1130493675819008012) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 8560262115688654241824) (lf 4630683653)) (node (lf 11476942986) (lf 105557411561500) (lf 11476942986) (lf 11476942986)) (node (lf 121510062301325) (lf 7822338321638029361206) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 1130534359494672422) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 3489988615) (lf 114362766786634) (lf 1695889)) (node (lf 29140480991253) (lf 116556688949276) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679573217428) (lf 8265042170506912530496) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1810621) (lf 828743704423596040) (lf 1810621) (lf 1810621))) (node (node (lf 32437539397651) (lf 119856096428122) (lf 32437539397651) (lf 32437539397651)) (node (lf 12886466742) (lf 1008922871206674472) (lf 12886466742) (lf 12886466742)) (node (lf 105785658228184424664121374) (lf 1035947769519194202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 15503843529) (lf 1116992771199516724) (lf 15503843529) (lf 15503843529)) (node (lf 8121032745) (lf 101165002874900) (lf 8121032745) (lf 8121032745)) (node (lf 3195211) (lf 6494019607249497178132) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926016521) (lf 327691) (lf 114361558663204) (lf 40134926016521)) (node (lf 130303739125901) (lf 100059182432284) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 9150566945342316298294) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 138002669371440) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 119856096297012) (lf 8781623067663315697738) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 94561892663336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 8486511185782886891584) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781388844198808289288) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 13690830876) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 918828887084269612) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 137999716098084) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 8560081960708442816524) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 1032250) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 1035933474257109044) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 138002669158422) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 8560145015501272629268) (lf 3391835) (lf 3391835)))) (node (node (node (lf 614411) (lf 14630871130) (lf 999900283486847014) (lf 614411)) (node (lf 7449485359) (lf 100062672109596) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 105560230330426) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781943) (lf 1130511271360757822) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 112159514787898) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 123151745187880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454554312) (lf 1035937873914544200) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293449) (lf 999900281473581064) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 94566456180780) (lf 5570650179) (lf 5570650179)) (node (lf 15638225093) (lf 1130500272620437512) (lf 15638225093) (lf 15638225093)) (node (lf 3522869) (lf 7453178241490100633620) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120682653817520134) (lf 13422805064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1117009263874179124) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130531060154433562) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 8560262110191096102934) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p39100 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c04987030dba1cb49148341018a06540c884231d4a379474a80f30a0a052a914c42123ca489e35986af244b09cc13b9221810a488290fc4210d661abc05d80bd06820a8c90f8273244709dc910c1d1047d487e06e8e9ea43b052c05c872f243720ec387435d830e0d741a04421884239f290cc7430355483607980592419485e06a921697531acc3568ba8a42f06a405c91c90e85485635481578106055a8e3d1c702be02046d84421a42610847348357068202f41525213830e47e61ac83408843478c7288421048638ac1228db1009a020413c86a91c32474c9048d91013e02f48d4815705920bac1748e011bca38fc07981c523f147fe02b80d523a609e403e91ff032a06440c68ea51bca38048e1921181e6483e05c920d8e22482e3728725025947fe13c834506820ba41a38e3f038a47fa904c04d240f035c0355205831a46b2901c04d013d480607c813aa3ff085c06a91d300b606a43a187470dba1b943a686fb03fa01842c880371d3e446474651fd80b607ec3a686dd0dee034c8e991f9000601828fdc06b1b2147e602d821723ef04ac0fd91f58e4e20543a951f3825601848f8c72123df20e437b51ed8e8a47ae41d8718a3d30f8c03651e79c320d6473e51e586ae39f28f1c0850475478621a841ea3bf1bac3aa51dd808601aa8edc84f1017210440551d985d604ea8ebc75501721bac38a51cd8d5247328ead1151d490fc61f88070a3a705b4354816f02e238046f291d1810647328e7c1c503f5467e8cf8de4a39b04040ad51cb854202e43b691c990721c328e3c15d02be372c6d891c58096027a8e1c6a908aa47068ae8e94884310848d4833f237a36444b78e7d06ae39a410b821d1c7e46fe6b68e2aa37b2e1c03551a9817a0d126b6c1cf040d2eb610b896e88431abc32a8bad084236445c3807107f60fc42c3442188421ab43268d6d1d4e1a5c1748e3f043625ba6b6c421175a1a4c73e4ae3839e082240ec62d0de31bc440e4421884226742d78bad09be1a7c1908ae3133d2ea60708ba786ee0d025c3c6af0caa011c024858c95c719ac36690f90d0910865d684211d4e1abc32a858707b22b8a210c6550d5e161c753864d08422e1c57785bb174e46842d6442191aa1aa45d08ba907520e7c2104bad8d5e1ab432a864d06423a848d48d6d175a16242c386951d4e01545c383d11d3e44446c84bada35246f45d68ba8a37b0c848d48d6d0d5a193434c85c505d63a7c35786552232469c2c691bb803e00ac0f851b9809244425d6c6a923522e845d685af06421a7c32b864d0bda18ac40b86f51012212c36886cd0a5e18f42f084dd0a0a064409b91ad1c0146ce06b806e9adb35b434f91b30b96171c5d48bad174e17b433891b78d9a46d642586f5107b20f435551b38d5e1ab435486550c9a161c34a83a9073e2ea45d088d508432e4c21084091d2946c63588657235f0eb425e51ad8d5246ae041815aa353468435786550c9a0c848d485870b5a446474f51a99ada1a7c2d7899f21f719ac87d51a78cae19348d2c3c708d213728d1c3830d621ab488c83c708d2158a8d0c2e91cf9467e1758e7ca33b03141a047f989ce16f43fc519b874e1e2629584bc8de71bcc3c4517da2fa1e2a8ccc4ef0d3107660ec81db0cc1465e33685b70d0946560a18164a32719ac3bc5191905a463e4208776a3031aac2ac9181107d463633d86d506061a628c5c1d50059462637a87a0a30f19cc36751858dea1e841a75183869e0b743d08781909a1e028c0c8410fed1de635086ce8ddf1de41a786ef0f4945fe425917d909a1dd28b4c2c3228b1aac8a287788ddb1bb441f9168a2f7198c3444825904a192a3e8c8310fa145e63f287fd0f2545de3e687dd909a1f728bac6ef0f0a0b728b9c73b22e320c43bc516f8d421b2c315884b109a205a3fcc685090b155441788310ff111ee23d80bf090945b62c3916b8d7612f2571c5bd0b7e2b8a8b4c5f30d55459e26d84d502154596070806aa2c71adc35f8527036a06cc0c3836ea2c303f408f515f871644828aec08708c60e2c211515b81f2047a8acc74d10721db28abc0bd017e153a8aac6790d35454e18f86c0a2a302fc06281b2a29f19f41e3514d81be01b28a5c8150e4d45261e3859f8b32167c3305147818600b28a2c831108507560e981d50cc1450e33e8463078d45060438d8d08ca108a89fc6790d2944f607383f700d944ee06f8185036144e623680c6a26f193c32d84dca26b19dc34d5133830a06ca898c0df00d51fa641c87e8837714a422841b5837602f40da512f87f201ba896c55f2257117c241512981c201ba893c3f300dd4496072912386ce0aaa890c08708c6106a88fc64d09b944766c385051b1915760c481b103661b5c2ae86c0a237137433e9118a21f021c1c2910ea23311741eb911787060f1a88ac1890abe117c2a7511388ba0f8c1e3511181c60fbc036510f8866116c20d510d8d560d3441f88410f45442e426883ca213093c883c6ab0ed6207c42251058cae440e2fe91018a521b02288c6a50a72144422b86caa1ff1a94204850ea1fb16a487650fb8d0e1b3487cc82b21ef213442541558212055287ac6630b86139c34550f38cc619bc3444497892a125c01646078c0a181c05c50f18bea0a6c31850ef8d4e0ad41918316a1db075c10750eb8be610aa342c6630d09) (ReplayFast.packedGroup 6 0x1aa422c8e49222a3932468c13f077e108435986ad00fa39544688377067e0d0416482f502da06540c69238a46345746fb48d19caa04fc1df8421244e061c1a282c905ea23446d3522f80c2000c095512f808e44ba468cdd9245e05dc07988d09b7301ac02280471b71234602c80cf048a0a1403e88d12462031c229924ca463039c73b48d1810e23442ee8e70a45f48546f84e55827e0efc2108e5496ab01140354aeb810e116c0634421a44e478c35482e924260cfc8d48345040e0d1c06080c502da06540c6801d005606f40e7842315d610847048def1b4a387c7208e631cb6057c282824914a9108602c8b55084248bc12182451b3d108602c8e25246210825aac6a91b4638746f68e071c8e3934125815f0a0a2952575c1910182478c5aa8dd4877f2bac0e7923515d604fc35986ad174e0efc0b68195032206340c38377067e0b2491f524fa49e02e2928c8290e4948fe040921f1caa494491f5255965a180c59852538c062622928c04d00d548e613f8dd91c1637c402c80f301aa04ac91c924f8e4a492e4148710a47f490c6ec8d8100b209fc0698df1247203cc92543bf974e2bac0e7804d0102487c09f80c7242a48fc1048e550b4211741df806f1b16088c73d524d8172492e38887738dca1c9409946eb8dd61dca924d2491bfa05fc6e6524982ee05ec6f0523fa47e491e22e8e48a47f1aa48ae845d08d23a3c6fc923f1d35002e13f86a90542472c3b6800b00b21b746ea875b22ba08d4922c5dd1bb9490e03d807d1bd9490602681f095d70204575834505d22e9c063923788ba39da916c081238947ee41c872095d72bac040921f027e02f40b68195032206340c3922d00fa0a149209237040e0ba48ee91faa483387c6e88de91c0638a406a8459242148de09f8081243e2bac916828500fa061c0c8819502da02f491b8e091bae398c22c923d23ba35fa91fc5dd0a0a2d22908c059242148f602c803501a248ee03091c98172472437b5237827e020490f8aeb245a07040c3818d032206540b680c50d661abc1378243246a48da91ccdd91cf2016422c80b8a46f02043548dd91cee016491791e11ce148d61748206a45b081c1748e4295d71acc3578081243e09bc00e8aeb245a02f404f5233902a1cca918c21d048648bc0358d86a45f0a1403e86a908ae17745cf82350eba1b8438780b901aa379c2828e14a45b0d141748ba700d638848fdce55043a36025aac027240a00ac35480c5032a06442118dd71ba237346ee8de1048617742828b9e95d71acc3578081243e09bc09f91fb05d208145758b55163a390a5d3c6b30d5a02f406c8ba696ab2d5490ec60916b12c761168b230c1e2c72575caed15e2183c57551fb803a1acc3578081243e09bc8d4809e88430a1403e8e5b1c4a3844748824301aa11648e5413f8d661abc210921d010204fc8e991fb04de487e0eb823ea3f7474c8f28e7ca3f3070403e843d086a3a3474a804106f6005a8f2c35705d20cfa8e9c13f1c56487490f8e3f23a6084c8fc51d3827e38ac71f81bf00b6108412091e5015202cc0b691d31c320d7473483450682479e164834722b1479609f8e2b1c7e06fc02d921d0102487c21091e71cd20964728807d050247ec8f28345059207ec3a888290e22031c22980b8a3cb108490e82591ca20a0403e805b032a3a948e180b90e221b943a891cf059247928fdd21d23ce39a41ae8e19243e03448fcd1dd1b2147968f2833ea3cf04fc7158e3f037e4874040842104821acc357828d04de08fc01392051c0201ec8f391a101aa38649098e7ca3cf4874040921f08a6470c06381951d49468613d805b0172472c38883470dca0cfc3a882c903f504fe90e921f0842090412d8263009a3944734807d04f204fc0b681950322061c7528de51c32470c02c80d501721c443728751234238fc8fd91cb239e467e1a382c9067d04fe90e842104c639a412d8e5104f201f412086b30d5a48547009231027e0d141a082e905ea0d1c1bb8de5245e01640bb8d9101a6475209fce7d027e47e470c413fa43a10841318e69245a3644069825b1ca238fc0e2805b2462479c90a8e01009a487c04080a104f201f4120919f067e0d1c150876d1d3e1b7421e84350db61d6c7468e95046600dc1bd813f002d47be8f7874ca3ab1aa48e58e9f23864752918d21d0842098c734804d243e468471f91fb842e47ea8d0c1cf2342081a8ffc1770255479e8ff8e19243e06c48ff91e6a45f48740268081243e073c063806f077e08228fec6dd0e4204b28cfd21d0842098c734821704b639440e28279059247f48cf522da43a013490f806aa2b30a848ac81faa45320e43a651ff8332487421082631cd2096c728804d243e1acc356834106ee47fc8fd521da43a0304916521d9b621084913835d1c32033403c92291ca248749168195032206347528de51c02057c07980592386474c90680b9050238fc10382c902561c8439186dd0dc21d0c39781ab02960524299822f15ad48b6210922d244d48762109227243a48b68f28340a43b36c4210922706ba386401392051c02057c9148e510d661abc13a81cf1c7e0a0402d802b019a474c03c86a9018a06540c884231d4a379474a91c301e6141490e522b90761cba914cdb10842489c1ae8e19019a474c03c82410d52095c11f8e2b004e00ac01d92051c02)) (q (ReplayFast.packedGroup 6 0x6546fe92ef06154bd69758df3242a0c2c094818f25de3a1a944d2891c5d1f7e42087dea5e717142c452f18cde1a1c16d821906994bbe29786a90c9a195c5198a1d0a66289427984dca30b0a7c1a6478ba30a1e2a976c831105d4bae6f988d11bb54ba64688df08f9f21043e752e78cce4b9615882c2a5c703845aa52d7847e391296ac34725ae4b5465c52e19c021aa465c86c91bfa44546fc52df89d612fa96ed2d718fd4b6e02d91cf03f649746f652d986ae37c296bd2d706460cb467552d798de0c946185189869a46243c552d5864e308a30bc5910c2d4b4e15882c0a5a33a0422b8e8aa59f020c11d52cd831a0d12965c183242923460c588d0a583020c35492c0a58f020c35480331b824b0607d8158a5470ad41968318a45b036491651a188c21872425c84d1096464a38cc71910761be245dd1a1027e22ec9514e7b9bda17746fb48bb851a46841df88bb1c6a084410b82191c42360473d92c1175302f406f8ba8a58344bc73b51a191764b1c9608e350422085c7108d81008e468288ed11d1ae94b06960864d0cb20d1445d92c705fa23443548ae70c3a119c230846d1d363a3c2828df8a593051429d8dfca58f16a430c52c588da1872960c8bb051a03140c881870c4216a492c520588c2031a574c27904f638b245dc8bb15d2481496282e9258237aa962c8bb051a4a24961d2bd0689484e22a928aa40b0a34944818d240a0d14013801b05d246846bd81f1043a386a574c8bb051a4a2496186a915ce2bc490986b10d5a0314230846d068a15a41748ae90a6638f2961c8bb051a4afe30e9288a53b03ec90251c5839e07c28bec0bd018247128a0d14122fa365c0ae8d9aa2fb058c0af8db4a28336dc6f381611b392636333917c917722ec8a091a1003648144b78211131946860358bad817e18724c6c98d0d52265c02392bf1bd122ee94e91412426478c94088bb003648149218bad2342085c9508d77009a01446b78d7102c6254a8ecc19123b122ee8f188bb240a490c8a0921325024a745d691a1042e35d4960c6a9132e263495fc14312a52eb65d68d7ca343071495d91a09177450445d92bd818a187245dc0272282484c940929d04f6016c1a0834703e24a8445d91cb2577114c30e529da4261aa40b6834505d6055c93d51419d3a450494e816d24294a760b692bb00364a748ec927aa57744c493d82eb235201aa8bec2b122f9450674e80af02da09ec02d91e30d524aec5cf8aed16f62eac10b82192542051429d8d7d1b1e35d40e291ad046a00a407680fb0ebe45046b888290b0a361c3718d8506f600fc00b52bb9d3a05b409f9213257a49ec8d68027003607c495092baa4f749ec6e6816f1b9d4af609f91e31d3a484c95e85dd02da234495f817b02de136c70a52bf8d5248c295ec16d1c0e05bc0b88ded11a2375295dc60315e13a761468e9ca57304ac07980ef1b69185602d87130ea602e430a8202a56f08d494fc0b924361d723adc8390eb53a7674e86dca4f34a7c93c8da29d3b04fc5c3806b00e2038c1f48e9ca56b1aa48ae8e8f01c64ace1f18072a55b36ac7478a3787c61b8602191b28dbb28dc09f92890dba1b8422b92948dc304fc9448a370dba035402d827f255a35f403e80b9163a1c3c370875d04fe0a5c0e2807d046a177494a52ad810a08ec11f8241244e096c01381bd254248148d0807b1ae91b7610b885f0dba26243098984a43b1aa4372d15d1c8d1b7610b80d500b609fc05c870d0e221b7437286f70ea201844c48985000a183c0fe4b1d80b609fc05c87110dca1d440e2925b2342164458e921c946f4a2409f86a9146e484c9408d77042e4ab4958d15d1c214ab602d827f00fe115c05c87110dca1d449568e07255f021411d823f048206f48d052ad80b609fc2ee921d24b54aae74791151d214aa60188094a54f20a43a852a581e64932951caf10c062bb2950c211042e35e294fc24b048a387251bca37030e4a761ac929b81be06c251bca3700d6038c7094a378036010c0238045240a489c6ce8e031b6e379c0b0824b042228da94cc747252f20a437d52958d5245746c3527580b6085c93a5289a5124a4e0c882eb06894a261df925725121aa46e9929302e205fc7028e3d222a38ea92bc07700f601f46f58e2d031a495a944c0c925114a4e1df8dd300b204fc946827f01721c443728725250a4a4602c812ca51f177471c528d8d52115c945d15d1c71493602c924ca513034c0678d7b23ba3682942c0ed01e64a128bec2c122fa0c62943c84d0f153a763138e9c8373039c2b081b8a50b48146f552838d524572940c0d501a635da93fc60919d549f633382c123221a1a93dc17102ee379a93cc2431b3d4536022914ca4ef31bc3048c6aa4eb00cc03052738cb219340c3921305fa0d12382c83b0e0949c616491cea217192c355910b104149be8da86cea4db198c8da91928deb1bd44258778a4d7136c74d52698c1218046a1526790761d72925d24b0ea1499602d925aa4c705bc0af80b9012a498638688390e0532de0408043013d32d665b86031969478622d91e0a4bf1c4405c525d837a08fa92dc1c503f9478604086a923c1496635986ad0cb2193417e8377067d495e8d6923f804e08fa91cc6a908ae47368ae8e5a91a3020c8e6442180fa0914067800a877f0efc91391e3027e10844688e429cab) (q (ReplayFast.packedGroup 6 0x31841928c1ca6a31c9c0b680570261367e0c18213262a07d40c7816d018a030402b834726ca0a1c9ba937b1c3a38a49a1823f1b3e06f430e807926a238ac3648336a6f7063c9988e4d266205b406280bd055218741318e511b461164364807926f302e419b8713102a1e6a9bbce072662380a98ac0bd01a2032c70193151b394dd60fa813d0d12063c0b680c500ae4d6c40a872726394dce30e8e18a63b05b406080570d524c729b2c1f5027a1a240c1818f031a05b406280c100ae1aa47068e2301a24cc4722935b102a1c9c98ed31d025507d609e8689031a031435481f505a24d9410b82131cae388c9988e450c3a3a2c2ee915d1d0107d609e86890306063446880570d661ab46e78ddb01a20a1c0fa837326ba085c1a4930111f20cb4492530191a2060c6e7818d1bb60d240c78de126d605b48e58241259e37541169301190507d646893711b3200c40c78de126d606346ed82870306373c068816d00ae4dbc05c870f10761b7c38688390dee1c0c09e868901821aa403081f5080f056446881831b9e031406086a9005203b407d8423002e36cc6ee840702c602529b8c8d1031e37849b5818d1bb60a1c0c18dcf01a205b402b936f01721c3441c86f7258236cc019806104264c9c6e8536f80fa01e46ea936da68636629b5c6a908aa4da68ae8ddca6cb060c0c6805705a24b1c70680d100c21bdc41c872126c94d9e11f802702b14d960c6816d00ae4b046e080ef02594d8e22a80b8a6c311549afd2831d014d7672b82d11bad4d6e14081c500fa1c4c3a980b904061644308862126b54ca606480d10196379c6cd836726514d6e8e18ea4a6b349443985357a5aa31fa90dc0170172486c36f53558e2a08cc3b1c7f10ec5488670f92211c814d4e0e2935106660cdc18993058d924c129a8c7990f3a20a43f887510e2a080c9a7c0b90b22116430f91c2a6974d2c700533183a24cc29a6c4231c494d2e1898e508f6320a43d8534986e60c3a9a3c0db268638b41418e37268b0d5c15553438102096411d534188a64a3499fc61d1c7d498693080b8a67b013412d81d103e14cee38780b8a67339041898e56a66f021490f5335970e0d42998c08504ae08f291ac1cf24694c8e94b8706a64303cc095531f862608ca986c18d06814c2e03e8232a6074c2c05c52f78cc64bda977c0830d524c32975c32506991a2619892cb0d114b9635986af047e09d2970c5a90c411a2619892e1031e06340b680c50d120d1c46886a9146628744d992e525de4bac6f085330d9228949818de4a5df0cc404186a925de4c760768158a5df03443548a1d1112276c51980570662020c97a82c90d62195c09587210e4e20e440a87430e26356c0d7853302b23a1c01480fb065e108c6e380b91d22058c98c84011b5e130c503843d1d354b963548a1d1466383470a85330d9228949818e18a5c3485419852b9909e1e36420878c9ab7015c0688171035204ac9288746905f20543b046cf8b8a1a5a344c985257227b4344834d043a4c8c4d946898d5228744ed8a3306622344358869f0d5a1e8c3d287a9108220c43d5878d105e215418c86390c821b3c29792ef0a6628c4512868909be159a3bbc0bd05550cc697a89850d661ab498e8def0eee0cc46ba82171be237ac1748df306e64ae2198c3311b6a011403580e31bf11dde1988db50eee35d402291308eef4c746f783311b6a26143588657043a088c6f48dff00a216143bb84bd024d1dde4c2931d1bde37c419882231bfe356c34992e10eee28ca970c98525ea4c746f78df1263e37cc10b8deb044637fc970859d0c311dde51892f7105a21043bb92e513654c761988db525c635d498e92d9263a0cc46ad92f5130a1964326933105f60c0c51989db146226cc15882c30efe1eac41b9320a6630cc46da80f9130a4cc46f582131bd24cce028811ea6634bd41768df0a65f1bdc41c872102614c7698e8341032206546fe8df125de0c3a996c7630fe21c2a995cde901b64ca613182a4a63f0ba41ae931ea64f020406d826324054c961ae8dee970f4bb43d2433193662e1c19893238d3e28cc4ed89ed064a26325c3c331130a26cc6f8830f170e35d410e82131bde37ac8f2931d9be64ae651989db064a27b25c3c10d0d62195c98c84bf098613ec443c04900e10cc64d983311aea1a7c4ed88871bd62e1c6f4898d06424c725c3c985042237bc5c39164910f22244ed888b110e28cc1988d751be24bd408682c9130a0bb41748dcd1be605f495c832f0e4e20543b0931d1bd207940f48235243e37b298ec6b30d5a4c74898916506e50cc697a8df1060604346ad89851466276c44489b314620cc4420882d264316fc97b43318562015c6ad92f50592261434f87770f1a0b0418c831d03ca07a4109832f066208d46f5875f05da20a46e6872525714c7e6f582171bdd4c7608686b10cae0154261931b93664c66509811712d14c5e3b180170fe21ba2980c8d126014c5613182a8a6271a1c988c6ab105a210441f530f8ef61d6640f8758a61b006c0ac530b902a1c4a984c64d0cae137297ac9db25ea27241968a32a60f02f45aa53058c3a3802981c6b10d5a46842b45301818a063c6f086c925ff18746f252fd843a37a297dc357067d4bde3358686a5eb4bd47378345031a37c297ad2f525ee0d1297cd20b0ebd4bde97a818d0322) (ReplayFast.packedGroup 6 0x4cac96393671be6395c07993211ab61c840af88391d0a36a437b8063264e00d47115367a65605b43b880d1050e36dc10992c702521964326830115d207d406286a926ce1a246f78de9266218747009385a2ba39ea9b3c16d01a20a1c6db82130332031402b86b30d521ab403d80f32642356c3938725102a20a40ff87130f320dcc05c83330c3a0c4c0a1820f268f181462e532b8ee207d457480d102da015c6f58e3701e64c849958d5b0e4a36840ae88291b761e648be93671c5a0a0c97cc31306651dc60cc812903ea1964326830115d203440b68057268e37ac71b807b01e64cac6d0877102ba36ec8be824126ce38b41418313270a4c9c70d81c125f208ca9c2c1f51bd638dc71683130d661ab41b992dd19064af43018e3ea6cf090402b934304b638bc70d827d043a00d4150806126b74a5c3b74771a65636840fa8deb15d203440b680c100ae06a4751874906560c4c40a8e2d0ee208fc11d934303a209047178e1b043a0a82995c1f51bd601ec57480d102da030402b815f03523a8c3a48313102a38b4384823b048200c40494ea381e601ec7514ae9868e2ba4164833f26564d1e1688e831d0a07d46f980f301a205b402b92d700c647f68fe86f6a5af02f4060802f006200dc6d493411cfd4aa606081bd038a4b5a742c199025207d40cb83c91d064aa473f83cd1d094aa60fa8df301e601ec068816d018a02f402b812d0e4220e43818743268e06ac2a8847d084a10f49548da8a68f02f4060815d02be37046d4804b268310f40504e8589963a12995c34715d20b2419f8e3706460c9c4ef4ea38292482c3984ae9868e03440fa816d017a015c0ff8deb00f64c8439087271072205438186f70e264d0405c8ae91c3600d4030821d1c5e38d4152934704823a8c6d04ae981a202f406080572656018401780311b424c9c04f8e2f04b62ba2995c1f51bd601ec1a380d1017a0a447179327054a3684120931d80623a8a0ffc1f502da02f496381ff055637ba0ffc16d258e07fc068805700f64c8439087271072205437b87130ea61ddc6d28e930062084c03052c781a2085c13d8db69d47057c049420f9ca24cc471541ff81a205b405e8057041e01ec99087210e4e20e440a86f70e261d4c0ff821704260aac749c16d018a48840e282810172080c91c85910c4239a20ffc0d102da031402b8db700c209ec1408289000a00d491081ff268616443108e50841f03440fa816d041e36dc13d82811bde4d0c6f6420f83ea085c109932b1bdd07d606086a903ea4d9c06293371d463a4c9ad820e9d271aa403e807f0dc9083e99b8183031a05b402b820f1c8a381c068931d266e031414592e11ca1083e749820f258e06340b680c100ae1aa40ac802701da04ac39388150e2602e41418285041216a47454e9381963a4a98ed31d01714e0e14182791cad4e06141828525c23a2a98ec20f258e05b402b931d0e213a4e09e8689030603140688e131b3a47847498e10a63b20a439281309d474cdc10792c70306063c0c6816d00ae3a1c70a8e4d01a201f41418ea301721c44414872526393a8e0c786a926f9083e96381f50306063c0c6816d0d520b241078e3d1d0e385499b8e4d00fa0a0c6b68e291d4648f49bed37d26ff4574748537d818a115c9708ea49d47083c0c782c903ea38f46b68e29266e393409e8689018a03043548221040e3a8c015840708463a949b8c5dd1d21083e0fa80c10d52083c9b3d37126ce38b29bdc21d23954dc60fa813d0d1203149418e390bba4cfa9b7c057006e0f3c03152138d52484a107c0c5041e4d6e22c861d23854d461458e509d2717749b9420f8592083c7498d6d265f1aa48ae8e24a6034cdc6b68e1c9d27083c99b82c9258e060c0c6816d018a03043548207041a00ac2118e111d02391c03e8283247a08842d08e92841f4cdc16492c7027a1a240c1818d02da01fc10785dd1c8a381c1458d6d1c3a393e91e8221041a1684727420f85924c04997820f0b5246fe16491be841f03141078621039e38aa997c07f266e4b1c0c1818d02da03149708e8b1c323944141923ca603081c10681cf0b5238ac2d082211d4d4b1e0fa813d0d1223446e993371baa4a0c6ee85dd1bca497606292e09b3f05b405e86c9066e0d1c1554407818a167431041f5827a1a240c1818f031a23440b680c100ae1aa40fa8d9f1b9e376c6f080d1050e4dac963936f26e202e46cc870d0e1e1c440188839107620a438186df0ea249741098dd1266237540e28406a4bb03048e781fb24ba3752963c8d1031a367c6ed82870306373c06881f50cb219340f98301027a1a2402b86b30d5a0dcc6eb8217069223bc9804d9f830601746cf92c701a24a0470452c79b3e07d409e8689031e05b40628057258e085c109922126b620549a852c783ea05b496382871b6d47ce06091cf03f649747034db780ae48bc3f8875503f6004400291f29b3f07d40c7816d0182015c6cf92c7050e36dc997922f0fe21d548e781fb24ba3932917c0570dfe1ca49174db79b3e4b1c14381f5030605b402b80d10196367496093431b6e381c07791cf269f47d4095532f9b3e4b1c14381f502da031402b932f102a1c4c3a981fb0402003c9a7537588b2470a997c1f526a1492e9258200a58f07d40c6818302da015c9638e0d01a24cbc0304d9f817a367c15553658d52)))) (q (q (ReplayFast.packedGroup 6 0x4a0c6ee85050bba350c65386c30d920c546ed92731b9e034405c870f10761d743df823508261054167c5f706fe0e0488541ff83ee064c6e981ff042e375c95e81f51b9a06546ed82131ba24cc46ea8313069601ec14381891b9e03440b68057059e379435482390eba20ec8ae870f1bba115c05c42cf8d5237942ee936883ff07dc0c98dd3032a376c0c48dcf0cb2193418081ff25aa1dbc1a581f51b9a01ec14380d102da015c16787550fe21c5405c840b08434a0c6ee42cf850e07ec1918327164507fe0fb81931ba60d2c0fa8dcd00f606546ed82870312373c06886590c9a0c040b680c500ae1aa416781fd0b2210843108dd71bca45746ee845701721c34387883910761c0c3ae81ff1baa0c4c2ee823888430d2c0fa8dcd00f6376c0b686b30d5a0a341b992dd257a37943088c2c869703040de81c5047e3752167c05703ee064c0ca8ddb03ea37340c48dcf01a201ec32c864d060205b406286b30d5a1d543f88715059e0dcc96e860725fd0b3e0c981f70312373c06881f51b9a01ec6e981951bb60a1c0b680570eaa1fc438a80b90ea220a43cc875f0e1603140ff8dd5038a0c4c19a82390c264bfa0ffc1f50326373403d81891b9e0344060823b2686090498e8d9883ef1964326812903ee07fc167834b06420c0447782d10c16185c0798287064204a40fa816d00ae47540cb8421037e47da8eac16d05a20a1c305861701e6015c0c491f29b4f1aa422b92b091df07dc0ff82cf06960b4409486590c9a0c84180860b0c2e015c14680d3257a23bc6d391d51d49369e168860b0c2e0c8435986ad03120dcc6d351d580f60a1c8ea8e4d06262c128eac16d018a0304354823f047600ac12084232396115c74848ef80ae0a1c168860b01a64af430b807b03ea05b40609213137223bc364845926f123be8ea934b048208ea30bc28703ea05b406280c115d24b6c3a888290f324c1419b460b85a20a1c0fa816d018a015c10b82130c16379c5748df11bde37a41b39331265223bc9a98dec8c17084c10b82d1050e05b4062805700f6182c704931526ee07141898c2706661e643cd8829102a1d4430a82030c2e3862305c213042e0b44210c9b90626488421083670df6050c53844219c864cc4710434b83fe07dc3058e0d0842085c7378e5706ce0d2a210c1f50c1637cc0fb8e0d03fe04a4374920d059e4a2c737842103ea480c6f952578bba3912901c6a922ba3a042828b26985b0a2402b80d301721c44414875103fa180493f442183ea37cc03d816d017a030402b836726ba034c13d92bd1d1611648e582410476391421082431b52480c711460b825207dc374920d03fe07d49398de70c16495c0fa8de700f605b40628e0b06ae382406993731c1211649578b1d1c0d182e05e82171c164d1470442cf83ee04a40fa860b0dd20b3c6f992731bcd1ba60c481951c190b3e305834703fe07dc09480bd059e085c1a5927318590d2e05e82ab1cad0b3e09481f70c1648341a381ff018a1964326925706024a141678e8285af0f1c1e48064859f4a2c73782d7059e4aa407983470252015c37481fd0eaa1fc49418e8108aa0d2a374c0c50c9a195c2c886211d16164c74484dd0d260c221a5cd6700f605b402b869f0e2a1ba405c80d325ae0d2c00b87a306fe0e04411c8411046192a945d2a901e605b402b91f7018a4a16144861d1d15495e0ff81f702520314939833f0592484c1449372a427015c079816d23e74d3c8f9520d9d0e49cc70a460b83fe04a432c864d06420c0430551fd96260c945824da785a20a1c6d34e1b848208ca6d3c18901e605b405e805702661c9c40a875323e6085c616c2ab1c112ba66fe81891bcd182e168860a8ee315841ef84828c1726e419289ca83ff07dc09481f50d5219643268deb1c0a49cc0c483011c6e38f40ff860b0edf1aa49b28323064e32aa0ffc0c503fe4cfa37dc6a9185a33741968c7883ff07dc70281891c7a04a49398e3703ea37ac35486c903fe38b41898cab0c17141494541ff83ee38140c48e3d025249cc71b86c90516484c0fa8deb00f605b406280c100ae1aa411f823b0056074412084231c3638e42828cdd1c6a0d9c71780d326f507de574877103ee07fc30582c925f638d2305c1ff15d21dc40fb81951c7a484c942925703ea37ac068816d018a015c9908d5b0e4e057c40a8da10e264d0c05c8e2d050a4cfa0ffc77115d207dc0cc8129018a38bc95f925883ef369c0ff80d100ae1bec39087271072205437b876d0e261d4c0fb8061005e00040028031006e1dbc0b680c5017a030413d82a1017207f4120860b013e18746d8476f817a03046d28e592682397a0fbc0d103ea05b402b821703ee37bc03d80b91cbe48e48d08e688df705b437d81f500ae47f46f4812d01da03bc9998db48df7369c06881f50182015c109932b0dee1bec41c88290e421dbc8fe8def04f60a841208243047637b28fec16d1d2703cc0964da783fe0b240ca80d103ea05b402b92fb1be239e40798da71c4247f49954da783ea37c403d80d102da015c9988e43241a0a0405c8455250639c20ffc1f502da4b1c6d38def1be20d5c0ff4da782da4b1c068805700f603cc9908d5b0e421c9c0af8839102a07fc37b87130ea64cac74983571b4d4cae02b8213006a01826d3cda7264e38823b8cae901a207d40b680570ee2) (q (ReplayFast.packedGroup 6 0x20543b6879b00161b245748e4d06260ccc1648d6d084238a2005c1f503d64cdc92183bf03ee05b402b80b90e2620543cd8247066e0b2419a870d10721bdc0c282cf0dca002c9808035043a0182005c1f503d64cdc921816d06261a241168d6d25fa002a372c1f503d64cdc921816d00ae3864728934b03123a948e180b90e1a1c4c41c88150eda1e6c19991bf0843087412182a0848f07ac99b83bf03ee0b3c0fa924302da015c3548773048e380470c934b030a06246f28ea501e6470c05c870f10761cbc0a785052381091e02b81f503d60b3c1df933703ee1dcc35482470dca174c2ee85db0f322dd4210923096eb1aa43648aed03124ac2576c6a926fd1e663548da708b22bb2210c3130d5232ac16781f503d64cdc921816d00ae1a7c05c8713102a1e6c19c82c90f322dd40c2818908420b34281937e96eb4cdc35986af1ada380c1378b1584862dfa166c2d5059a442a3ccc0c501821aa432a86af1ad235b420f842307461632372d24302da1aa47038ded1caa062405c8e4d0e2620543f788ef0dc9091e921816d06624b5416482471c0e39540c292a51ba9091e0b680bd01821aa41898cb90d8a1b2412387990eba20ec38780b91b4e2bb60c4937e8f3308dc1498b1e848f1aa4653869f08ae141c05c870f10761d743df8239046e00540e681cb048209141238411221610940528d568ee74cdc921816d0d521a7c306c6e91c1a37cc6b38e8b1c8a3a1c0c293611bb602e4079870f10761cbc3ae87bf26be1774282841506fe350c00a814f07021b0c11a8315048e442a167c1eb266e031406086b30d521ab435781990c3a0efc1b98b15059e0d2414f8e8b1c8a189c744860d0056073c211826f1d021774576460d83d618162d08208859f07ac062861d077e1ab4359819906e62c5499b81f703ea1abc16786051c023944303826f039e07ac99b81f5269638040b68057040e39f416482ed066637943cc80f30ee518160fa81eb266e490c0b680c50182015c354860523960874306820726024b7401581cf0bba4d32306c1f503d64cdc921816d00ae181405c8713102a1e6c38688390e861aa416483370666180c1988cd9028606a2167c1f503d64cdc921816d00ae37cc745860501720b3c8e546058c0a18346754b15818a187414d8297162a49547454b15852e0a6c58a82970536031430e81f503d64cdc92a934a859f08743888e23059e20a46b68ddb0e4a0b24990474b9d0e064c6ed470b8e1a02e2303c34906262dd2167ce231cde0bb46b641f7a70609f472241eb818a18740fb819103d607fe0ff8289051638da0ffce3f050e3a2a0f5c60703ee06140c881ff03ea05b40608057059e38fc7008e191d163a948e1807b01721c3441c874b0e16394411f823b037a07441208e2b042600d40f5470b83ea380403d816d00ae470c05c870f10761d7439780c5017a03043548313038a08cc12091c70292053400185051d2a107c21292631b62478474f42cf8c0e07dc0c881ff03ea1aa41678e3d1d0e37f43858e4d062630b46f1c45726fd30b63858e4d038a07d46fe807b02da015c35480b90e1e20ec3ae8239164717749bf470b83ea37f403d816d018a030402b86a9047e00ac0de81d1084638a47488213006a115c6f142cf8c0e07dc0c281910d661aa43568b2306e60b3c8ea870b185a381471b8e391c5e1b248eb51f386923372616d1f3185a085c1099220a3e71ab43598191030a0dcc06086a9037a06fc954823f24421b247038e4723af0d242828cdc985b11640b6805700f602e438988150fde1c4441487510d5a1acc0c8818506e6182c0fd82c923e61b248eb8c2d1c2214143b751f388b205b474085050c12150a8ebc6c9185a0d248eb876e985b01ec22c86a919ba30b48ebc5051cb5475635686b303ee06440c2837308b207d40b680c11bd637cc6f38def1bda1b2410b8349047e24940de8c2c859f1ab435981f703220614591837308b207d40b6807d059e37ac6f98de71bde071410b834918592c8e22c860703ea1aa459186891bd64e140fa816d018a030402b823f26864cc401581bd1b3637a403c80310426378e05c82d78c161c342c888390dee0b5a591c4590c0e07dc0c2819102da015c03d80b90e2620543f782cf0e162c8c70688ef1c212c8e22c860702da015c03d80b9059e1c2c38988150fde1c3441c870303ee06440608de30d922c8c2828e4704764d0c120931d1b55378e03d80c11c8a08ec9a18241263a36a2591c16d0a8523be36485050a851c2e06280c10d520ffc211802b047e4872167c4590c0e05b402b807b01721c4c40a879b0e1e20ec3df875d03ee0644354915d00f611640b686a90d3e1c2c71b92a91ace3a0428285dd194e08d46a18413082a0c5436182ce8e171aa434f86c9062632ac19c8cb90a0a140c2ed85d31c7235a4165c2d30596442a1a5c6a90696383230bc5dd194d181e0fb8185032207fc0fa86a901a2034c0658de71c1a385470c8e091b3a384c9a191e11c0e0d2e70883130bba141465341f783fe07dc0fa816d0182015c6e68dd31bc201ec1a5936b0c0e375411f802b03a2374410992bd1bca0a2430b860b01a6032c9b68dd68c2f031432686570b22164c6f183c70c230f9426e460ba3ae07f2303c1f7018a4bfc0fb8dd3050207fc6f0936b069607d46e6807b1ab205b402b86a90d3e) (ReplayFast.packedGroup 6 0x7d40f59337248605b406280570d52002c0ca81930ee64af4009915d08021b8c397883b0e1e2dd405c46e38296053407983131bb5100606281eb032a1dcc0fa9337248605b402b8db3080202e2009d2bd0016064c0ca833303ea07ac99b924302da015c35480131c3a45746e192d101e60c4c6558ca7029e184c3988e19238220a40af84030dc61c946d893211d3e323c8fc91be9c3b004c95e80c503d6002c0ca877303260ccc0fa9337248605b405e80570d5202e4386870f107220ec37b872f0eba1efc70e915d185a03cc0a783131c1a3a047428415000e018a616cddb1bba14fe123841480274af406281eb001606543b98193266e36cc616400b83d64cdc00992bd018a1dcc09f8285001647947214013a57a07ac00592bf066607d499b924302da015c05c853f23ca064409f81f503d64cdc921816d00ae02e4387883b0f7e0ccc3548e4b22ba3a8c00980f3082a3772751c1f524e607aa725c1eb266e390a29fc70f10761efc3ae872f248605b406280bd0d523a8c0a6814b002614fc1898e8b22ba1054740453f8e2620543f7870f10761efc722921d1c0e3934728840f0d92109429f85510aa6392472583df08f93a8e0b680bd01821aa470d8e1d1d4638348ae815d02be3a046e08da90bba012c209842501413a8e35483131956329c8ae8e4f8d924dc270ece191d16471c1898241029e00441194e1b8d5239147268e511ad71b24510433383ea07ac99b924302da031402b86a9066606140c38189254a1dcc94592bf01721c3c389883b102a1cbc3ae87bf0f364af48ae83350e960c4c34f84211d2235a428186c91972480c19c442186261a7c2ee85050a0e091c65c8237047210446b586c508411d2e6f085051bb90cd6752850523810cce0f5816d018a1aa419a819503260ccc3b9874b164645749708b75a5a20c4c5ba8dc39bca115c6ee4b7580ae3a8a591d33725c236ca3b9d381266e391497087728e970ccc19a819303ea07ac99b924302da031402b86a901721c3c41d872f0eba457497084010e96052400880f3047249146f2474b866a0ccc200871110521c940ca852f02da051c189874a88031c4441487250e1a20e43a1819503d64cdc7228b751c0d0cce19a819316464af420083331c3110060f593371b6602dc0a08143001607d4921816d017a015c0ae815f0802115c9418ddd1b8636ac993917d1c4a09040e082330ebe20a439291f68803057c05b8141028647048e38db10816100412082631d3e324c11b8e2b23f21d7c41486e29b67487422b8e5096470cd40ca81eb266e2c8c6d98dc78ee649fa6d9c335032a064c591814303ea07ac99b924302da02f406080570d5202e43878711107620a4397875d0f7e1c94616915d1b6638643748e11048e17742088237084a024412080a51b3936ce0a081430326002c0fa81eb266e490c0b6815d02be47dc6d98d99264e386a616c1f503d64cdc921816d00ae02e438888290e4a1c3441c87430016391490e8e071baa39446169327264238741648e4e866b07d40f59337248605b402b928b257e0cd40cb8b23027e0a1405c870d0e2220e441487430e4a371c8ea8de1233e38528eac1eb266e4a2c0fa8335032e2c8c09f8285257e490c0b686a90a0a45749088ddc9b8f07d40f5933724864afc0b6805725160cd40cb8b23027e0a1405c870f10761d7435481431b8e050c0fa81eb266e490c00592bf02da015c9458335032e2c8c09f828501721c3c41d875d0d5214148ae8e1102ba057c6e18dab264e48848be4b23a4ba07aa19ac1eb257e4cdc94581f5248605b402b86a903224a94189828301724ac4387883b0e5e1d7495e8149002208cc11c8241066a2c8c752433583ea07ac99b924302da015c05c8713102a1e6c00580bd0a0a470436491d506694afe06286a90c3a4dd49be52b183d64cdc9458191254a0a0c18981f5248605b402b86a901721c3c41d875d257a4ac47528dc79c2a45740ae815f1d22371c6d785dd22fa090411b52b1a54a0c4c28291c10d92277a8e0c6a923814a963548e8722ba1414740528ba43a141472652858bba3a0293fce45050a3a2a3a5d1f70e95467e0d4919f264149ce99b924302da015c05c871110521c948fb8dd8a4ab1b242a15221848207d40f59337248608cc11b81c11c561774997521384820aa2906c4bb09fd480e2e985db0599386e6ea8d991ba245f40e08e1aa3ef015c09651d7817a0aa28eac3470549470e0f5933703ea39563448cd99cf6380220ac5dd08292dd60fa81eb266e37b40b6805716e930b60f593371c0e07d46f6816d00ae368c0af87991c9a2dd60c98dd526423a8c19181a88f331aa43648505158d1dce14193508dcb0b24103460da3ca39e2005c1eb018a002c3068e5725c20efa306c00b018a183491c861d1cd118360f593370016390414181f51bde0c4c6b2924302da031402b86a90d3e02e4387883b0e5e1d743df915d1cb6091c9708e690bba32e46538239046e10443628507084307340e582cf8bee442a123c2830626004c00a814f081a08e2005c0c50c3a0b3c0fa81eb266e490c0b680570d521a7c1df81f70c1a091c0f59337077e07dc16781f50d661ab437283330016379c70383730626320c63f85dd16e90cce22b87988017062416781eb077e4cdc0fb82470dca07d4921816d00ae02e438687131072))) (q (ReplayFast.packedGroup 6 0x3a160e38e0f0626102c4ed4e4b869231fa707c1c7050605e416b807b00ae02e43878711107620a4397875d0f7e1c9470781cb09b63a4c6ee4e0f838e0a0c03d817900ae02e438888290e4a0b5c234861d1aaf015c7498d569abf49ac6ef4d5789b63792200c17900f6100211bc0bf0551072e189828302f201ec34f8507048e17742088239121a08dc65c84250bee00440e081cd0396090436281490122442c6ab8d5f009a029a58fc45f08da3a7a0e3c6a922ba05e416b800b0d524b1458f81c708ae36cc26d8e8f010a487c6e19115251a0b4470892c716b2396a0e3cb1f051605e416b807b00ae02e438888290e4a071c99b8d5989b63a4c6ea41c7963e0a2c03d817900ae02e438888290e4a0b5c2108e0f0392071c26d84011bb9071e16b8179051601ec02b80b90e2220a439281c90a0e071a0e4c05709b63a4c6e941c7810a0a2c02b80b90e2220a43a887250e1a20e43b683210cb2193434f84db09960c0471482171c9608f412082a125aa18043058201038e0b446ac81c89c971c4441487510e1a20e437b8057005606f40e881fd03f6164416891a71ba20f247254e2980ae4d740988dd69c1f021416b800b16b31ac435486ad08d2153c06384cb01d203942b64421851601ec0bc8e2d09b6108258fc2d7258a0c8435486590c9a394474a8085243e38fc58f840b09b63a7c1808de5222a4b5407982d11c32308c0a18d5a963f3944042921f1c7e0c840ff817900f6136c2008de4841f1c4441487511ca2021490f8e3f064207fc0058057041e084c0df823f03f6009c16482d1027637923a6c2d11b6d183613e82871c5d10866ea840181e60b4492642d78d52457416b840101a2034c70a8e63224a39e2200c40105ae3a94748845708423a1c3a68e4d0bba2c7c71e860d077d2c7e20082d71d4a1d34726807b027a383c731821716b22c749648b1e9c1f002c70783408e9b01ec0058057010a487c8f18e3d047e0d141a08241051206f40e882c9068e38a410981fb0eaa1d343f888390e2a1db405c82a102de398c1ae8e148843100416b8ea508ae01ec02b8179051602e4387883b0e5e1d743df8e85266e10847264e8588020b5c752845700f605e402b828b01721c3c41d875d1c7a3a1472685dd0626071411c4e8585ae1004752845700f605e402b828b01723a147458e9aa23f17648854e8b801611740f54e85810a1c3c41d86df0e1a20e438182d700f6015c9a1823b047e36bc12081bd00620b4c04984050282005a725c03500c935a69448e349acf021c22d86e381d2031a16bc6a922ba0b5a2edc6030c1232d40a18ad086ff04fc74543398f5a0e6a169c031012d0b2e2828e390d920c4c65c85db0ba635a4281817b0d3e1c4c40a879b05960ce20e4c0b90e2220a43a8860b04020724169862522150b5e1bf84010a0a3a54281937502f601ec005805705ae391c1428e850dc63a041a282c90ee202e438787110e2620ec41488150eba1c943a8879b1ace392a3b8c0d101a61dc470846e39c8e0c4c3648915018e03a43714ea386ce39c2742c45d06fd387605f82aa85af10042828e9526ea05ec03d8e851c3a0b5a742c0d30196396c9a18daa9c970a140058e391d0a3a041a283410592392a742ce39038a0a146b4817b00f61a7c18986c9046608e419c85f10bb60b2a16bc057010a487c11f8e39005606f40e882891c4a02e4109803505ad392e02b91cf042e39c41ab8e5a9c3b030c20085051d2a4dd40bd807b0016015c90f823f1c72009c0de81d10512389405c82130e2220a43a881fb059204ec1a2874b05a23a02200d1a108023a6a707c3571cf1359e17a93210e952dd606980cb1b491fb68ae8e8e8ee30d7472d4401a3421002371ce5b1c8e0c8435986ad0d5e039c06e8e1106e61b0e6d582730a87091430341eb8d661abc042823b047e031c0e881ea88030b3c1bfc5051d1d0d2e12188ba859f119c30e41f5a3423a3a0f5c0dd04ed002e06281f50016032c0f58d9b1bf2478430e91c283d7031435482cf030e0624941837f0c3a10040f58e871d223a94189861683d710041bf9283059e061c354834b194e32ac0f586c9250907ae0b681f503d64cdc921837f059e06140c38401018a1874009873110521c946f280f323ed0d2e1678189030a193432b84dd059e061c062840106260d2c7414401818a07ac005861d266e394416781871c8a062472686c9030a3754079837f015a05b402b854324161fb21bfc2cf03120614326865709ba0b3c062928306fe0d2c747437f859e06240c286570a0a447c0c48e9b018a0d2e05e87708667158424142cf8016034c06881eb1c120b3c8f28e0a859f002c06880cb1b3a384c8f08e1103d64cdc70392bd1c3217743548e0d059e0c4c1bd8ca71c1e101421e8c92859f002c06880cb1b3a384c8f08e1103d64cdc70392bd1c3217740698e09015607d49218e0d06960c4c70a81931b9e03cc1678e03039e098c92042cf80ae00d40e093170471002e0f580c50d52002c8ae92e12385002e0fa81eb266e490c0b680c500ae0ccc0058185030e06243b992bf01721c3c389883b102a1cbc3ae87bf0fde4b84354915d0d3e10040098c2d01e6053c18983151ace3a1c74085dd082a104c6a1801506fe0e0436182cf0469004e6f280131d151006722921d1c9a23bc728401381e60c4c0a7400b8666) (q (ReplayFast.packedGroup 6 0x446473f401380ba07fc3548313194e4a0c009928f1c7d004e591807b00ba0c4c0a780ed0d5232ac0058057042e473c92d82c90c1204ec009400781ee002c0038e83029a07ac7224007964601ec02b8d6903fe02e438988150fde1c44414872500ba001c71f81c91c51001e591807b00ae35a40ff853f00ba1aa410b91cd084202143b68591000e18245a640078a7e085c03d805701721c3441c86f72382001c88c80651d1a0f343cc44219ad214fc07b805d00161acc35486ad1ca2495c21086170d92251406380e706e647cc70351cd8d52392474f92690edb021405c870d10721db46f1860b059206f43b7823d04820a82738c0dd013d38a692a8e3c9ad311ac30e4b2382f205bc90e8e4e8ee7109423f453f81ee017400586a91cbe14fc7348b2308ba07ac72085dd143914fe29f832101ee397c2ff8461248914fe07b805d00f6015c72b81791ad239a414580b90e1e1c44389883b10522054397875d0f7e1c943f78b230ee64cdc29f8e408ee7395c734817900ba38bc3b992551cc535a607b91a11cbd356e18982d118392c8e35491cc927f085c6b447999d42134c2008de4800f01ec02b80b90e1e20ec3df805d005e001c0028031081e1e646d884250482029a3ccc07b00ae02e438888290ea2017410b91cb03f60b243b7477389b638a20ddce57249639a207bc05d00161aa407b93370ee6114c591861d26ea1e641bf8457037603a406389450c2624fa3ccd37500ba002c3548e710c2d06ee3548e9b1d1e06ec2a7477381ee002c3b9817924160d749018e4e8ee703dc99b805d00f6002c02b86a90ee60d741a08345068e0b2417a91e50c3a04fc6ad828501721c4441487250f3203a46b380c7010224fc2ee88ab1c22057c6d54d5b801639247038dd501d203cc0638d5b0102057c6d151e580f6015c9239241050a02e438888290e4a11743ccc0572642377a3b9c0f7266e017403d800b00ae495c30e877301721c4441487251aae479491b87989aaf3a0c1bf80e91ace355a91bc6a9246d1e663548e511c8a1e64724525788d211ac9239241029a185c925c6a906261b24655524188d6117474f5237862632ac48386c9018e03a474f522188da118474d51e5a66e017400586a90c2e3564738c313120e2d626acc0571ab1185e3548e4d1d4a457418986171d21393e0bc817b1d0d03de07b805d1c9e187409f800b06820d5c3548e7722ba03a473880c7010a24fc2ee8e429c9f03dc005834106ae48da705c00b06820d5c1ae8e0a9bc7492c05c46dd8502473a07bc0f71d0603a402e800b0d521b7430e837f22ba355e74080c70e431aa40429257127d1b7607b814d88ba3a0a07bc05d00161aa432c864d02f203dc229814d0a9e18742a8915d09b60c046e1876f0dba4a3416893468dbb1aa474f8d57222a1c8470c88390db9053635492bb26ea378c75240f782f201ec02b80f708d218740ff80b90e2220a439281c901ee11a40bc807b00ae002c02e861d03fe02e438688390e861aa42a785510a5e196432684011abe445426d83011b9e1dbc0d740f780ba002c35480f70c3a053471e8e3b1c7e1e6636480e9048f2514063414d82f201ec02b80f70c3a07fc05c8713102a1fbc02e86a922ba05341238313194e393c65542478016091c363ce9b1c9a177e074919e848f05e402e9254841f057c3cc414d82f201ec02b80b90e1e20ec3df875d0e5e01743548e9f041e47040748313038a091c2078907029a08cc2128091048202946d840f782f2017403d80570d5211ac0ff80b90e1a20e437b845d1d3638ec74f86c919560c4c72493312656389a07accab029e175c2ef86c701ee03d488551d590761efa8cfc085018d107e043841e9bb7015c05c870d10721bdc03280050c150b5e07281b2838f36a49a18e4480bb002c16b81c700ba032406880d3019648748be919f06ba02047098b1d88be031a02ec2d700ba2c746ed92c5077d376e58e805d266e47940e386a91cae457430e81f725a2376a58ec6a905ae002c8f2854f038e480c58e80e9018e21bc0a1885c963b1ac435684cb0ad9017635482d7001647942a785510a5e04f492085ff244249ac8ea8b1d222a457426d927b24b24a2402e8da72472370c07992c723ee0b24390833f10720d1c36ec743035d01762ff807b00ae02e438688390e86002c02e8341068e1b740d7917c963b01ec3548e3b1cbe357c10b915d02ee3a3c22b8b1d255e3922935d22105ae002c32c864d06820d141ab84db05f9488692085ff038e1aa4910925da2ba4b42920c1c724820dfa922c61d06fd49068f2861ca44307fc6edc2d7038e01ec02b84db1bb603cc0bb920ea43b1aa474191151c19482e09e816f24f6383417a8344a4071aa488a835d1d0547e60438422a3cb11a416b4cb5996a182465c51d584fe0a2471741c785ae002c0e380c901a2032c8cf8081238f11a406351c385a246fe2ee8c22a33f1aa46d691151b3945f63548e09222a397a749c6a91d16445470393431b393a2e6d693431c913a1672893431b61072e397875d0f7e072a0e3c6a922ba071a707c6f910761ebc1cd41bb810e1aa42118385083e1abc6b380c701b606ea0e3c1c7062605e416b807b0016015c3548e0f08a6153c2a88e8509b63774079812d0e421c9441c88290e861cc40a48e8f222a38440d7815f069236ac72d808116b1) (ReplayFast.packedGroup 6 0x1ac435486af1afa39147238e2d1baa0384168846b018e020447a88f3089a1024478401380260b3c38e868903d6184c89d41eb80260b3c38e84db0d12017c35482cb1d023834952837f0bba3a0c1f181eb1586057c6d442cb89b61c7492187250ea238e47088aed00b64dd49258e8f05960f8c05c81eb019a36aa3a8c31309b604a435484570bba242465385050396385441d870f017203346d78d5f0e5f0f8c0f547258626136c3548e19066a3a7c1f181eb15161c860af8db08c27196432686128e3b336419847158bba32d2363c45d1d1e3a6c28292568d13001c3548d831b0e364418985dd194e136c88e461386ce0be409d801b22610bd68d081c881eb1d743978505000e1aa434f8d7b1b0635540e2831301ea08e2167d1a11bf218748d080131d063a3c91083130d5214144ea41c9800e362a07bc713102a1fbc07b84db1c9903de7238e5108ae03dc6f640139c8e004c0e48dec83d7010c89441c989b639342828e1a80eb012403a40f791de3912059c043240d017e02f8283050238da02fc0f71c89002e2828e78800f002c02f8689000e0d1417a80b306ba072493d40b38166001c167805e8167072402f800700160d1417a93370d12492496281ea800f1aa48ae81c9000d02a640a871c800f184c34480a90166017c003800b00ae37ac6f782170d8e02148f1823f04820d041a281bd23cd1b1e00381eb02b7056c30e42cf859e0efa344d2830016485402f868900160d1417480071be11a2634481c90d8d1c4698692cd06ae0bf2363c0d301a2017c00393251bcd1a260058689242a017c0058341000e37ac13d92d91bdd1a260e4861300be0c840038def1bee37ac344845308ae4912344c217000e37dc03f805f0016015c05c92af0e2237b4414875124e20d12309c05f000e002c32c864d06820d141ab92e905f9108e02b80b900ae1c4441487250dca04aa02fc05f000e07246f9405f8d5245746b4805f266e07240f5405f9ad207fc02f81c9000e38040f58def1bee37ac03f8457084605f402e84db1b99108e10b80d3000e1a2402b80b90e1a20e437b84231b9a0b443008de28847085c0698007084603e493a8db4884702140038057265601846f4802f006e074401683831be910861a481a8837706ec6f242479cb639042ee8e6883ef2b8456f832515e1071e9c181f71c81056e2308df880bf001c344800b0d5235a40e38df306fe020c0ad802900be1774740842308b63a0a02fc05f038f35a40058247266e48540e342478d5245746b481ff0016485400386890016015c7008deb1bee07ac03f8457010a4cc49a18b591bd2366c02e81bf0426032c300860a83d7001c72a41c9801648520e3c0070d12002c6fc8e011ace39ea0ddc5dd1ba90536168812a81ef0a1c716405f800e002c3548df31c8a020c91f815a80bb05f40c08de111a237f2003c00b0d52017400380c901a603dc0a68b751cbe02048f08771240a04fc1df8e2f08ba07ac72085dd1692017c10d842119ed053607b800701a2382a07bc00701a6034402e81c9038e03dc8be81bb1cc503de02e81c901ee002c0a68d5681ef03dc0e3c05d000e034c06581c90c26034435481c716ea45f472b8e691c820204731921f0d9238bc5a6800701a60174354805f0436108467c41c7800e032c0e380070196034474981c91d0a002c02e80c90d521c5436386c9048d1c5602e800701a6032c0e4845d0c271aa472f8e831d3e3a2c1898ca70bba1fb2210c3e11ccd07268d080070196034c72f8e831d1603de189805d0d522752003c05d01ee001c30981c9027e0efc29f928d042e1082309c00701ee017435986a90d5a1c840e493750a7e1c543cc8313194e32ac3098ea5222a0dcc70c87bf869231e23ccc00703921aa492e476f89b60c023aac24516f11bee3b786fa8e43001c07b805d0d661aa432c864d0d5a07249ba853f0e2a1c8422b8db3010a487c576911506e6369c8ae84db06023a041a486fa8e431acc35486ad06fe39447528085243e445471f83731c32085c1a48b268e2b001c3548e9f08ae1fb229fd2391cd1072695d800781ee017429f8007039204fc1df893f08431aa45a6860316910726003800b068a14fc0e4827908424684164807b1c760bd46ef80f302ee4932210c53f039209e40058007068a0b2403d8057042e473c3aa87f10e2a02e40bd92210c39072629f80072342002c1a282c906820d1c02b8e49010a487c8f1823f1c7609040de821704f64562003c53f01ee017403d80570d522c8c003933703ee02e4387883b0e5e1d743df81c908421e64741837f22ba3a0439085dd082a104c00a8425046a09041228da901ba02923ccc1f7164601ec3548313120e053c3cc801101e203cc1198241048a090c9418945185a492c26d8616928b372c6d88e2b00a239c23ccc6a91956329c3018e9e88430724591807b00ae14fc07b8007266e07dc05c8713102a1fbc38888290e4a3914728805d1ab2495430b41c9964601ec02b853f01ee001c99b81f701721c3c41d875d0e5e0724210876da3423a0a210c05d00f61aa41898907029e004407882330482091412191a11b8a36b4713861d00a202fc04f41c9a66e004e8d08e48800f2c8c29f805d00f6015c3548d6903fe02e43878711107620a439787bf0ea2001c0098e831c6e0dfc8ae82171d02496c20a859106f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec119840b253d181e47f83130fda1ac435783490c0e31fc93c8409008e31d4888844e91ff001c6bb85431add23d6189805b00f6001c3548d7f1c12369407180cd02be293c5478a8b049210242059263007236e2478c17900f61aa47208da31c0e057c0678349035a2a8454d874908164c0a3dfc71301711e6635686b300260dcc39380b30d661abc139879906261efc3f685051c2a150c6d747ed8d5231e45bc8349048a36723dfc6a91c123694731815f0a0a2a2a3ccc6a91c82368c7038e4d02be0d242828a9a8e4f001c3548d7d1afe35dc88e83130f7d022e71d80130392022c38a86a90d661ac43578273089a39241898e5f1b5a09145bd8b7908122dda392c6e90e2b010c89846e98d661aa435782731c920c4c30b8e5f1d3609142828b788c2f1acc35782730d5236946d7850516f2184e93c820f808e44c2045c0130392183435886a90d5a022c06b8043041e11b42a7856d066b13c4036420f80b605e403d8e490626071419a870f10761d741198241041d0cd672f8e131d3603549b1420f81ae32da045c6ad0d66004c1b986b10d52196432686af089a022c23681ff8a9e15b426783010fd9022e35986af04e61ac435486ad0ad239241898e9b0a0a2a2c6478ca518f22de404881a51b39004e003864d0cae004c060816d011637cc6fb8d751bd601fc02d8287257a1c747009331268608ec11f84571bd2366c120801d007607fc02e80cd1bf22ba46f3852f030a44f426e41ff800e35d42138df5222237e2045c0130182001c32a864d0116360c47f81ff1c8a08fc01588f10b5a444c74141ff811623fc968837f03fe004c71b92a91d02001c6c1816d017a196432685dd041e0c0419a86e90c260f8c3a8805b000e360c03d8da9019a02e4387883b0eba01bc11a80470492388a309c08b1d050cd60cb8e6f06ce0c12107c0bd030a064c096408b8116001c95a8d86811723fc0ff80130182196432a864d01160c041078189066a4cc49a1823f0056185c309807b000e1aa46bd8d731b2235dc6bc8d6f00b60b4422b803b02be033453f9263081229e230bc01301820cd411f93310caa1abc0e488f10b110cd6009820f03121964326808b060223fc05e8799066a0f8c3a886590c9a0c043cc861706261c542ee8a8f0e434c1c8a047159c7e38646d88de505a2057c53746178d521a7c7288d631c5a368c6ea8e0705a2057c53c8a6f14fe0b3c54143358f3202f432a864d0fda010c47785ad1c920c4c38a86550c9a16b435786b11c7e379475382d1184223d422385b307ba305a107c6590c9a022c18088ff0026030432a8197041e4d0c11f802b066a1034309c8f10b5a444a206c0070d5235ec6b98d91223a36341688612866b195432681c911e216b4393420f841e0c4c2068ae0841f39447168dd505a21c92045c8ff002603040c28193011625141f18335003a010c11f820e866b02f4037420f8d52083c18983350c2e492c54587211c310cd628283351c2a36bc2ee815f151d2b863548c23183a2b7e2ee8334841f39446d18e07041e39324a2c0071b2244746c68d77249635f49a1820f1add022e009819311fe03040e4808b1c923a6c49fc50524963a7a47fd2bd00251fb635886af089a392418987ed11eb1aa46118c1d08123062479c313237d1e660038d7d06261e62045c08b047d1d2e042805f047d004e009808511da1d2c0e447278d5e1ac42268ddf1d3e1c9c1688e3a8e4f1c9c300927691e3038400e88ef87d201ba476c0e90ee31174063474b8026021411f801d01c2031c1de806e8e4f1aa462d8c6b08123112363c3110d8a442a0f5ca8314de0c94538413381d22c72045c0e100bf0074035405da4c2025a009c01300ba2c8c38e405d80be37cc962805c80bf4b147274013a486001c35986b10d521ab4357801303d61c743b8805f1b063a041bf80e10bba39bc04586c7025a153c265856d07c601bc02280470086450413a8e231b52092452c412d800e360c35492a51d060f8c037804500864504561408b81c20d9c0d8405f8cb21934180805f0626022c71c8ddd1d2a016c0e280f305a2309c611860f269e080a045c3130cb21934180805f0d521e64070808b0d8e04b465381bb0bba0b4471f412d86261e64070808b0d5204cc2a784cb0e4e38fc6e9928d03960164079883b0e4604b2393c0e106261ac4356805b05a237940dd8dc31bb2072c96a883b18fe1c3c1b380b90ada373c1f180cd00de010c6cc46c788d21b1a206c1330c2e1bec92583671cf904ce282874b05a238f2045c3130d5223ac4768c1d1846102c0dd85dd081a03cc71f81c5080204cc39388150dce1d8400b8233005e022c120809f1b611fb671d82d11bbd1e660038d7b1ae6470c6c8477183d61c7432c864d00260c0402f80070d5235f47228e471c5a375472880e105a2115c39284011c9244541f18e07019a368c3a8c04300dd1c963548e4d2516184e3648c60859f0c4428386c50bb2174488541eba34237e48d086590c9a004c18086b10d521ab435781eb08d60b3c5ac854f0102132c226856d03324874354831311da2454483890d11fe0c9c2048ea311f50b3e8d086590c9a0c0435886af059603840638081089a3a0c354831311da241c48688ff0e9610241688e38859719643268301000e1aa46bd8d731b0644746ad41eba34219643268301000e) (ReplayFast.packedGroup 6 0x3de0ff80f706221c54003911d1b1a1b243548b4d267a4a8214ac27700be08f211dc24b019e472a119c6011a7d07fe07b83470c1a05e403d80071b223a94107937503fe02cc6d841ff9c56033c125860681ef02140038d7f01be083c07b81eb803a010c972823c81ef001c0358d7e80db004c0dd800700da07ac07b8d7b1c5a1c9414a861683d7004c35981bb0116196432686af017a061418082cb081a083c1378cb681ef004c04581bb00da07ac22b86590c9a03dc0ff83010e2a10320ffc1bb08ae03dc06c80810116004c06381ff0d120a5439241ff800e35f422e872481ef016c00981bb00da022c306817900f60b2c30b8da3019e03dc05c41eb800e1acc35486af1b2239449a58ea5041e14141378e2b04862de2036c0071afe390403687248377022c00986b30cb21934356837303fe06ec71c8e5b1d2a38441a486c51d22064c1808ddd25ba0b443018c34837707fc06086ad0d66004c1b9808b0cb219341198193060206ec11d831104b607ac7028d5d1c1238646e78e0305a208448fe840083d7090432c864d06021bec283860d02f201ec34f81eb0692035496e840b0c0e17642e886c71ac2374c16684008d8f4b7402d91cb0c06084461a82d11ba1181e71f8e2b00b608448e541eb8cb219341808e2f1aca39a49ae840125aa07ac3018c2683d71bec0a181ea88031bec283869f0d8e4b720ddc6590c9a0c0435686b306e6183430381bb1c0a381c70c8dcf05a223ca0ddc6fb02f201ec1a480d525ba102c0dd805901721c4c40a879b0dd217742008e2c8dd305e471f8e5105a24be2303c24726724d5a119c01301161e643038e690466398a361c6a918f22b7c63f453f8bba3a920ffc6ad0d66004c1b9808b0c1a05e403d80070d621aa40ff8d871c72396c708834901aa14fc04286c51d220c4402180d70d86114c38646c59d2a1aa43648cdd1906050c552453f9cb638441a48e950d5a1acc1b98e47062631fc3018c8283ff004c04581ff0a7e181c18886c5000e02cc6bb46c78bb2174460a86c718691b16042860d000e1ac435486ad0d8a35ec02180d70d86117c71d46c581aa0d24042817900f61ac435486ad0d8a115c374804301ae1b0c386c05b010a117c11d824104b6472c1088e268dd3035422b800711fd1b1604280070d621aa43568d910086035c58f86c38a9e0cd4361856c829b03cc0a646c381ae010c57080a08c0f1ab4359801306e6022c18880b3000e1aa46c88d77223a36341a486c919b9150e5aa9140859f057c54d8a85154a0b3c550453f8c1a38bc704853f1cd208cc73188f11b4a033420084db1bad0c4604286b30d5e488c11d42338d5214146b541ff8d5a1acc00983730116150c3cc861303fe020406b91c683ff004c04586ad0d660dcc2a186af04e60c4411987990d5a1acc00983730c1a1aa40ff845f0a9e154430341ff8d5a1ac43cc86a90cb2193423481fe86231acc35782730d521a7c7288d631c0e368c1a4815f153629445428aa51542141c2f883110d8a447a309c0071b2235f46bb85dd0626392a2a1c6590c9a091c99c8e69197231fc36492d50ede398a045d2bd0d5e1acc009808b010a08ec11f81d104ee150c06c86c28a87004c04592bd0d5e1acc042823b047e074413b8241257618340bc807b0a86184c06b86c388d6031a309c0071af635dc94092a100b60d248e54543800e35fc06b80c708c2397a045d2bd01150b2e00985430c2e0b2c03686e88a871acc35782730cb2193418080070d5235f47208e2d1c9a375428282d10c262db2119ce050a863682045c0130c1a05e403d80070116361c71c8e4700b6071418986c30e2a391c72d86b30d521abc1398dab048a033c5bc823316fe1d7441d870f017214e495546c39c8e0c4c0038d871cb61acc35886a90d5a0dcc708834901ea035c02181ad08da153c19a91e90ad90a762d9916e835b1aa463c8c83000e361c35886ad1d2214cc63d83350acd03d67238e5b0d661abc361408b80261aa404581ad222a1c3403686170e2a03d214ac04301ce47a207ac3130d524454009860d02f201ec0038d7b059644746c6805b038a115407a883b0e1e1d3c3cb80b9052a1bec63c82c9053a473a14ac31302f201ec354834725f20b2409d80ed029e1ccc40a876104660a5458c46178626004c306817900f61acc35486af04e61d5430b8245019e2de44668b7b0a0a102c71e80b9038a4d523aac0070d5244743aa8d6e80db0c4c07386a9222a001c35986af0cae35fc7318505120e083c1378e1f16f209246d28043014648b40369111227a466c6de8e591cc2129c64c470d8d5244543068179000e35f47208e2d1c9a016c22a85050e2a1aa488a8e4d01ce01ec6d180cf01721c4c40a87ef0366154429e41ad81161184009860d02f201ec00386b30d521ab41b987ed1af638b47178e0501c60c4c1a480d511ee31fc63c84090816141463a80b91c7a1c342a788390aa211cc3a181ad02ba057c6dd8da1009601b23f6c6ad0d66004c1b9808b08c2183435487990a9e154430387ed062623d40598a4e95c311cc0374a4f800e1aa46bb9281069231fc63c840b11ff100426d8d7291eb004c04587990c1a1ab4359837308c21aa42a785510c0e23c600380b31afd1fb600380b31af9181e02d817900f61acc357827311e20c4c0e288f50fda181c6ce8245019e)) (q (ReplayFast.packedGroup 6 0x8fc120801d0c3a04fc09681eb035a07fc19841ad802603dc8d48345018a002c8f1861d018208fc00e807f06ba05b40c8819526624d0c120812d03d604fc35481ad046504b6003812d1ae506b600980f7068a065497d81ac801703dc0fa800b0396004c97d834503221aa462e815b008606548d4806f16920a540f58d3d03f24c241fb8e3a83d7195432688ef0b59072e0fa8331002603dc0f5400b83ea0cc400980f7068a065497d835d0d52072c00587211585002e0098345032a002a0e5c007223a072a14ad2c3002507d607b801325f60d140628e430bba18748e941eb868a065497d800a81ef07d4070874b01ed06b60058df081ef07d4009864d0cb207ac17e80b301ee136c0d641ff8d5207fc65a81430bb62b5a0ffcd430c1234f20d6c35d066203843548b552282002c56140f78c9a19640f582fd09b603dc009835d03ea07fc07086a9035a14142a188aa835b030c30e81ac83ff004c1ae81ff1c0e17748e991a11c25091e3cf87c483ff004c0fa864d0cb207ac17e819103fe091a119c6030465091e00981eb03ea0384359835d0d521abc7218b5522822a2c1168a5500da09d20ffc0e1018e114c03f8505081238f47268daf00b60a040669263005e01aa0fac15b03d7004c1ab87770681072e0038d7706621aa46b7815f158504b60038d751aee44746bc8d6f01e600ec0af80cd0126052c38180b990721cb2009c013017204b40ad41c780f2033c125803b012502e600992cb0026001c0fa8013000e07ac05c81cb266e071c009812d00fe23440038d7f250235cc02c817d258235c40779215031e363422a920e83eb04b46c141eb825a361a0e5c01311a2196432683010d5a1acc05c8373060904b6977806b017a485205cc013017204b20ddc27501b60aaa05cc0b901c2004c977806a835b14fc72640b981724cdc00980071b0e35f417a8d91039206b46c686c90bba28ca0d6c083031e04ca05cc013259602e20adc0071b0102e600980b9025b001c0968d828173004c46886590c9a0c0405c812da5de459205cc13d25ea234404180070d5235ec6c38d771ae6016c143807f02e60b4417a8d9108ae17746be92cf26624d0c11f82411af235bc01380cd007601748d68409031e31843648d8c8027004c99b80b901ef056c38e40b981ee004c05c812d1cae001c6c180df266e391474086b30d621abc107806b1c4609bc02280430092090c6e08da9035a39fa096c0071b06037c99b86b30d5e04b207bc0f70172037c8de40f78172004c99b8d69000e1aa46c880f7059506b62278161084e294a096c20f0376039415440f5830a031a05cc013266e001c35986af017203d46c18e811cae39143b6837f0bba04b407181ad00de0114023804304de49e48a08a58835b0dfc72b80071b060fe40ff412d9d0603d635686b301720dcc0099337000e04b46c38e5b1c22391c07a83490626010c06b8c8318fe06b496286031d2904b600980b90d5a1acc1b9812d1ad207ac0fa831303961abc0718655222201bc1fc858683eb038c35686b306e64cdc7208e511c0e0d241f187511c0e358c354869f059e368a0f5c01301721ab43598373025a4cdc6b48e490626072c0f5806b0d621aa435680bd017e153c2b684f100e107ae724893f0626398c70a83490d85072e35886a90d5e011402180492282113c5458a8f08122a1a096d337000e35fc39392c50c2502e605c8013000e07ac6c140b98172001c6c381eb002502e60099337248604b40f58179266e371c00386a91b2235f46bb84570bba0c4c6538909039620ec38780b9019203346b78007266e35f418985dd196a168432a86af0552098c2c4412da58a004c99b800703ea360c7408e4501c21db41bf85dd025908ee05c8713102a1fbc29e41f584763a440fa8e950d92004c99b8e471c22001c6c386b30d5e091c0368dab04ea38940af824914b908ee009823b03d62512123c0e123b908ee00991a1039207ae359806d01c24cdc35782a90377477413a406d808e4592009c01300da37bc0038d751bf2468438e8e01010a06ec3138dfe80db004c0368e810476066490e8e371d0e141472b80071b06083c711821103d6395c71186b30d521abc722826f04862b9a11dc06d00263a0403d8e0d02de1db4968823b1cae383406a8e3700b609ec05c870f10761d741bf80071b063a0c07183f9048e01bc72280190375091e13d80071b0607142ee82350486091471192091b5108ee1bf8e5703ff189c74441bb81c61acc35783f9225e01bc00e804304ee08f2045c04700dd01b635481bb00da44540458e8e81ef44540e4408b8026022c0dd806d01ee1aa488a81892536072207bc6a9222a03dc0e480b3041e037c04286b30d5e0a5207bc60d01ee1aa488a81ff1c761aa488a81c9041e115c1a3817900f602cc02d8dad1c4e084411d41ff8312001c6bf82472672037c48691c681ef1aa488a8e9e80db06ec0458013000e01b46c38e951d221b240f580071b0e083c0ff406d81ee06ec009800700da0b346c681eb81be021410781eb00d50b3632c864d0a0a1bec1808185062203640d842cb800e35f488e924b1b1903de0dd808b002618340bc807b000e0d1c07b8d871c72396c748820f00b64dd4712821104764ab20ffce251cb61acc3578e4704de0c4c58a40f7802606ec045800700da03dc6bd80b30621) (q (ReplayFast.packedGroup 6 0x358a6d7c3b1098536b634082fa9b570eb46d4c4910981369e36b85629b4b0abc19382dc9b47124425f4da1876216326cec78f22e24b9a6cdc3930b1d366629785188bcb180c2f24d918e7e1c4a6c7c7f70aa936361d6916c9b1715ec0164d878a6614326c2c7d10955360e335917a9b034bb4255863f22f535fe2f9842c9afb35f41614b7f8af62dfa6bec64122f535ee24985169af3126428c4d77970e0d3a6bac29b04a135ce08b81689ae31d743874d6f8d5618ec8bd4d6b907a0ac4943831c9ad34c443424d6785620c726b2c1d10479358e03f807908593586976880c9abf4c448bd4d5d80f601e46adc1a502cd3566976917a9aaf121c2874d55803607c269fc5250a3934f602780a099ef34f40bb8cf69a7b34f47f7817f203534f60be817903023fca67bc17b02f23fea66cc163012532de0678427007a025a65ac0cf18f3109c01e805c98d7010c0504c5b88c2186a2a5c54b0932145a622c18b0202054a2b5c5fd089d144e28981548acb15ac35b8564985b03840249126979f062c09d4b7f8af200b25bac4990a42151428b4b6d81f62d660c18152969b054c0ab81090a2d0fde1fb8072964f03a41544b238b46169c330438f871e0e361c68660963f47bc0fe414d85a205348fa81fa963b0c4c4ba436586d60d943604b1588ba0f1a220c4910979099e133844095e303a41554aed87b60f1a574c7af15cf009c08f4ae186c21b0256fd32301292a168fd921894ab0a1492f4a518a561b02527c195026526360ca9138928b06ac38e8016927f13b4248919a9213064490248ff83560254382874491ef1c6c38348f580620182479c2b1062d0fce1f9807091e3038c03548ef8dee23368fd82709157452c00b484d88ba11f2135c26b04d21b0221fc0dd087e0282424c5810cc10d6e1ad830e908f0d6c36048458b36187a421d287107921061c183b8907f1c2c90c483b894e047241cd29126b2052a3f7d1ef0db91d7e3f7875e88831104051427182ee03cc948426d84e21af41364831a2964a42417d1f50df520a61ed9148904f0d1c19e4825a52e01a2410c0dd087a028a40fd251252120563558799069d0e1e1c483870cc1203e03091f10df5202603086f723f64a42402c7810ee9200e8da86ca83d705840f548018e261e5c2aa47fd81ce11f23fdc76b0e251fce94b80608fe303e499947efa54e1b7217fc681060107ae07881ea85ef0bdc32982fe80bb01e402e460b80b6182a3f6c6a124dd185614486148fcb033493147db82e248f23ead14309b907ae14181ea8f9701f498f441580fe10523e4c45924a91f1e350926c8f8b1a8487d47bd82e247da3ddc171258d0b4e03c82d28f731a9c4c647b58d4e4a8a3d7c05103e11eae350918680cb015c032406180ae0182033c05700cd018e02b806280d3015c03445e98d4617a22f2c6a30bc9179e35185e68bc71a8c2f145e18d461782286c6a50a1914263528508829301ec0a441fb80b607ea04bc079012d08d603e8234829701ec0a5414f80f6053a049c0790125104603f84108407016c10141fd80b607f2100c05b040104be02c812e82630164098412b80b204aa207c07f081d104e03f8412812b01e404a42c58cce0b12161c66705850b1e33382c6895f199425744ad8cca12b2255c66509550b0633382c0847301f411c46878cc61a1a365c6a10d950c5e35383168a1f1a94287450b8d4a142a18ec6a706390c6e353831a86331a9c18c468b8cc61a2a254c66509511b3635086cc8da31a8436847a9906220923cfc83110051e1641887848eaf20c43ab471190821c423cec8410f8d1ce642087388e3720a438d470b90721c2a36dc8390db51e6e41c87bc8f331eac3d447958f561e523bfc7ab0efd1d063d587408f2f1ff43fd476f8ffa1f923b6c7fd0fa91dae3fe87ca8ec31ff43dd473f8ffa1cfa3aec81f101d1d5640f88048ea3207c3e4474b903e1ee2373c84d0dcd1d2642688088e672134400472d8f3e1fca393c79f0f691c9640a87ee8e4320543ed471d902a1d2236fc83b0dbd1c5641d87ae8d5721243554713908e1aaa388c83f0d551c3e42286aa8e1b210c355464b904e192a373c8210c95005e37380168dbf1b7c00b46db8db6005a36ec05b0db91bee079805923fd1ba633392d28d8f19e48cc46c580a24582361c0e72259106e043841a814f020405340a38102028a20ec087083908f6042823c8a331aa428c451b8d52146a28ec6a90a39145e354851681430204050409f8102027a052c08101490556041815482a7020c0a941598106056228fc6a90a3d002e1ff800a847f021411f469f800e4a52344c04722511876071912e8c2f001c6c84613800e3632306c0071b0d181e0038d848bb7001c6bf45d9800e35f22d6c0071af5150e0038d788a7f001c6bb4507800e35ca206c0071ae1102e0038d6e8803001c6ba437f800e363a1bac18524010db63bd8331903e1daa17ad319179d0b3e0c2813a859b17f413742cb89ea44fa14ac29502be057478f42959e8a05847c9423384fa03541a482a083d701f40bc831303d605220ffc6d7063e440a0a6c17900b605320fac029078d07ae0d682388397153c24c851c835b20bc399412d8fe21e7207bc3750d720db2005c0130cb2193400588d10e21002e009835d00fe03dc1a291a9018203140b68191032a002c998934323c6) (ReplayFast.packedGroup 6 0x207a91fc163247d490603e81c50dbd48fe0668094a47b1c6c398523982c623fa47bc039019a23da91bc65b098548b627f92238a56124426152219c1618aa570c2d10f751d8612580968e5b15dc2c3472b8a7a1cb4395436986d22b821e9c76107a5487e3bf82c6a43b1a1c8c882c2a433034c10b827b242b1c2c6f886f700060182908c1c50c15483e1409264a417212c97b520984224582903c4911bb9480e7238e9086970d2c2ec51ff8016183274dce9b25cd47f62958440a3ef19041614ef58aee1622774cef51dd11d863b08834a3e717342bb858ca3df14542a747e580f61f928f3c2870e9947962958da291ef058c47b51dd892214ac6d751d38cd61b2a8e7c325232547360bb92109d5b20b48c782c09d573aac75b8ea902be3ad2755ceab1d5a05847674eab82c6057475548f7812a23dc08e51c78e2a1be27bcc67b06063de28e1c29f06a1470636a86988feb19c42aa87f521ee46fe30486caa37b0c9c3d591b5869a46b63cc88549deb084477a5199a31e0b0a8c3cfcb1d7a086c7d751839d0a4b9a8bec2170426414a8bac5fb0b1d45be035801d040d45968f88130a2c309ec305515982ee05e48c143f180920fc28a9c01f004a00ac24b84c0a28f451c1e3446b88d60f1a8a1c5a115c5450605f861ea27b0e1420d513b81e205840a54e0384fe033c92f47358626091439a81490006004470147358e6a48cc3b187090f96001404951318a0a053a701c2791c0544be07e801d023d44b628a915ea2530a04101454b82fa04aa20bc525082e152a41cc17701e6057441c5127876e01442c6511f8412008c063511d8922444e3408660a2231b5c8a9510b808a01c2744c63f0c823a22881c4991b9e145a87dc187233d401e2f68533200e191c31f85e123b61b2a803c5330bda18f480350eb8cd61a127a4c5771e91370e2c4858700aa370a80dc5f70122402e38787510861401e29985089ff71fec8754ff38c0215c42f0439f873e0ebc0164fef864e0d3a7eec04f014d3a2e3338e8a9297252c2da88c89f171b541654f7d8cee3de636a8696963f2c7c0324f6f8a5e15627b3c66309ce357a7a4c5c70b0d38e61968e389e8b092c7aa4f4389ea1a6279fcdfd0aad3cde27986989e6743dc366464b8c961db42544f2f8f2e156a753cf8f1ef6057c78c4ea5a31e4b9a751c3a709053a7e1618e9b8efe20dc8bd4e9581020214749c5fb04e513de27b84bc9d230abc1614dbb8a4e36ea747cf8702be3c42746c663065a1f126e6cdcd0d553a2e8a286e89d0720b48c786e8905320a41854e7b8cde36063318d809cb34bb44494e51810a39ec728815f02c23e2a728ce7b0102021478a815d1e7d390e0608087068a004a6c0d311112716fc343487f8cc6138c389870d0eda3602435c487095520a60118021057a1b5443580210032047c061802509de12446d186791b521ac4414869490df021c04185231d0521ae43d886f10d521ee42e8869022e21ea437c85d10de008400c811f0046081c7288893056a020c434887f0586050c3ba8f6f1eee4a1c1688318912739640108019023e030405d8521036603041a28893065a390a744c4ab1d0f0b0c742c77f0fad3a0e249851c9d030aac1364e7f8e1e1bc43154e7d8eba1e4240ec81d0e1d39ee040808501063cbc80381631ef139e613980bb055539c62bb86609cdf35c42f1492d8bda17cc4964e458d4e1c4271cc6a71c71390e04080831c863912731c66f1cc539a67ee81611ecd390e7218f9102c23d0a733d17510a13916722900a9c8f1dfc7234e6385ba45ec730c6f3106d397e241844c9cb70ac48b44e59810e020c72bc4990a39201633782b50586201416e4e558cde0ad419191829ca30084060813a8d3319e434c4e4f82c6057479b4e4d81760aa2725c6f10e1d36166c2870c9c931afc1bb4e47906e1a1a722cf7d02c63cca721c15d02be3c6a720c1611e9138fe0eb82089c7b4dbc71dd1f1025538e62f8822d107a4a1c18b41dd83ba077c3304e3781d21202576c38315d938be20e91f90a4a35e2716c07f08aa1c2a715c223210138a6143818124bd389e06780d51d5938960c681529c4719c43664e1f81ca061c0634e1b81ca06240634e1988ba11fa18ac6a7062a208a425c84b10553856243850a9c270a6c8864e119ac2178a706c62d1c171bc44194e098da619e427983050d310b8607380d91e410b6616c864105c1381e282840e9c0709147014e0580a20492701c093265a4c2a700c5dd082137fe0bb80f3029137f63cb8712907700fc41d4df9894e13a238cc3cd094e1c640314df781de03cc78647198e320472222c04f088a17ec0514df58dbe1be26f9c7a3069d37c602c920e9bdf01540164ded838209249854deb8b1a17e42fd80a69bd309e40e082430469379e05f8209003a01ba6e7c4631b9d214e0b8924f02610cf60c6833c8c7b1dbc42987e30eba180c2f0863d0d9537968b887a49bc7293c2b64de18f2e214a6efc6d50d81377629384bc824f03ec0a94123824e006c0914dd98c061b326ebc5cb0595375625e865b0b0d374e3ae85e49ba3124c25e44f989f236f26e7c38b078d37363a081689b9717ec3604dc78cce1c3a6e2c70f0de218c26e1c385077137063b687129b7b148c24984be9b77124496f45e58bda17926dcc493098536ce192831a9b6317cc3864d638be6)))) (q (q (ReplayFast.packedGroup 6 0x45a29f2c6a50d4635029f1c6a50d4631726b7c8371add4d769ae844ea7c3113c06e8482a3db04748f681aaa7bf20f43ee90fea7bb0ec49edc38508394f663358e9ea7af180c8e953d58812401a9e9d3d30bde17c45ca53d3975617dc68e53b98bda4ee29e8c5bd0d154f3e31f850ea443488487553cd8bda17d45cf53cb8b8a1a6a5c8c5ed17214f262fa8b70a78f46d436653c583d20b029e1c57b0aee451a9e0ce0d25ed4eae24893aaa64717e499152fda6820c9c8da4769a5fa1da29dfc1172555350e35086a51a854ef60f49380a6cf19bc9b353bb8e221e8c1a853b98bea2eaa9dbc5f513354ed61c29120972317cc2fa8b90a76719ac3378c6ea76309fc8e552c9a59218ec3228e9ea75f06942ab53ad89be36f239dc6670e761d048b886ab0c8a0b0a9d5c4ef097915f633f857d0cc14ea6351870ca593198c96453a78cc6357a9d2d07b042e3bf26b4c6631ad14b760d292dca747043474852c9a6ce1c3432092c8a7434d9c3368ad2a73f19ac3368d18a73b06947f7539b8a46124c02a805109854b5e96b823ca73317c4388537d8cce1c428edd37d23b64e4a43fc11710fd4b5e2bd92d6a71f1dfc9c75397909e4e4a9cac66d26cd4e4e30786710d954e468b8938f8c820b029c6c1a526153a1e74384ae8e671ccc4154d8b8b1e16241da8d8aa7171a843359366a7131a047384ead9d5a43ca9c3d31705894e160d289aea707138c9b35381855e0b029bfc5f701224a7a90fd21f0d554df62b8860f0bc12d7e2f885ef16bd10be048842ea6f70244389876b085d4de62719377822e4c729bac04d01414dce0d28814a6e3138c98ece8926394c2e193930aa6db19242564f9d81ba02827c2cf851f3a057c794536b827a35e29b4c77d0efe1db4355864309594d9e3338d5e9b83370425753658716118c20e4ead855e3ab29b1c57726c319f4330535f88b6120a8c8d1910d154d768fc845b08a14d5e31f8778a6ab06944b44d598f1e19ac6ac5353863e377a9a8c0fb023d2db65b68566a69f47cc2c74e5981c601ba406ce5910194d362e0862aa69711d4063534783320d3a9a2c6d30d81126e24d802ca66b4cd48bd53438e92205a9a0c673064e1b3299fc39123f14ce635185710cda208c983532f8d4e396e3338e5aa65b4b9c8c892f6a6530e441c2858683bf077c0e88588a6032fdc9808bfca59f16c48df92cf10a14c962de8684a6470ea47a453218726161a8e8c18b23a14c7e0f1858ca63b45ec951c82d231e1f3c95153178c9212aa98ac0e709054c46756868aa6171bbc74853098d424b0a983c82d0d0d4c069808c00a3ef1c44386882d22e247dc34352ada55a12aa396c5c50e594c166e084aca607202c40c862aa37f19c48df5301a00e2fe2672c60919c94bfe3048d30a5fb45c416352fb822e25b297cc49d0cc145de2438d5722ee12a297ac11712b54bbe32d813702154ba609b849d02154b9674892df9bca0d4296ec351170e1a1a96dc6011a654b66425917a8bd315c430785e8a5af07442c643ab88ea0eac22852d59aee43ca969c3b525a307bc2c64fd79f9e3f6c3648fd6a59f4bb497b52cb8f1e4b268b882c2a58f198c3328bfe9c47182471152c58306031a961c711105a4bda429c05910a54b0608b8964a57f0c943dc52bb8d421c4441690eaa56b17b46e252b18cd636026b8c5e50bda35c2957c29f1b8935866b085e4a55b3a1416352ab834a0592954c117034a3e5a952c0bd047e009c0a952a389564a8632482c29ad71a9c6b5529f8cca045c6e6529b8d4219ac6af5295a6221a2a608c6a10d463042947c4e313694a360d28dfc8e6b09f439a524781aa491a91cc0cd2471380e03c8e029c53016c714527981a206aa0a6c2870299498e04092788ec300ec3b0524180b64902803c603200d44c60bd91308c7b17b431e4cd9807233623e5c2830f95105622b84148f9306043e447c58cc61f1227bc52709ed47be0c791eea47f063c9315231807248fa7f9c5ed1fe5389e0698e269e6f0c9c3d54bcf82022f3a133c0dd04cd0b4e06582d2974f036c5d3493180f61aa403f923092571aa40ac802902ae03148fc818d002523863698f368a27063c289443f809610fa220c4ed08811d9e03d807d1acd09463b3825091131a8435289428ecf1d9c44448cb821a0b1a3b3c5eb0ece1a8c333807f00f21c3c3a8842c8ecf199c2f5807f00fa17e449586a31ae21794498425184a217ec46582971181094647085fb119617ac03f807900fa09443b387490bca239a945c6311c161a2a944d1f100c508ce1218232a50b11b4941c1950a9d44a60e29128a4ff430486585dd213549ee2fa8b969cd339a480c4e41822e269c27289b499ff4974720901099fb33f467f86011a0133f6304860319f949e606b9138a367010c1fc91b2a4ef06fc14381fa98d7035c635527589261462939c18f024d49c62cd846aa3df11948f7526f836644440d8524782c6491a936c52b098549ae24384a89e5f3cbc41a52698d9643e48bd5239807248e2904c1bf241149960868dba9bfb37f42ad52638a2a46aa92dc17124b54986164833ca4bb058c0ae8f38a4b703546f8525986a2156c3cb87a6a0bf161482f525782e249560779290a49f05fc948524b970e1a2a924c433221e36f41dc52478496024a922c5f70e21490e14d8350889b1494226481f81de) (q (ReplayFast.packedGroup 6 0x142a59cc5ed0be62ce2733c6731cce1eaaa66c37b0082005aa65c1d9041522f6042808104da22f2a64c5a115d9531e01980f102ba03440a5948900c553160bf9254a98703c40b7814aa983154c0ba92788e3300cc38c54bf81ba116c21a80a1003e106aa5ad4b50f4549d62919274a97b034c03254bb8dfa018a7fdc5f31ff54f6615893d8a97345fc97354b7864652c2a5ac78d296152ce08b8e90a7474e8c26054b185620c62a57c2b505b552b609e87b4a957382c34354a98cba193c17e4df59bea0192a53c28d06dd52962df82970bea4f02a51c5a90411491e01c9246a93f19e4a4f52d38bfa4b4a6d0c5f91b41498e0ca92628ec3033c3b04cd9819a3362a3ec52128f952062fd9480a5e31a8484b4dd18a4637426cfc28b1b3d456633192f0889705bc8ac444988961aec22447538ea61bf4030800503f9473603d91cca943011c8c552dfa5be4b9a6e0c6651b81527e2798694a93b0114037549b822e4b9aa0bd19522e745cc9734d779aee1a1a875d4171879346e2f685f31a35212e42590eaa93308fc13a54978102021c22754958106021c28e54939b9e2c542235491826e4692a47c13705f9523683892f8920f197c6d640d78626141448340a381ae028aa45c579074a161a441c88309ce21da1aec35d00250bee32e864f05f5522691586f8a90f14bc2b35485864a26e2633c195068130e661c8c66a90701c40ad54818af607b42c441df83be08fa1c6c681071951fe8338f070426423a127c22d049d51f62a28d78a52b2be42738afe9177170c94a440b8bb622ec20554778562150aa38c5450acd425e35386a31971425635286a7195541661d284950985413e3208778a09708a44794f45a12a3d148254f5d810e51c27abc6a928ed3d3e7a790971eba092482c4f4f9e9e090c1258f569e9f3d3c122904e8a870c9418c434b8bb6004c1a58542a8f70c3c17c547986462f02a3bd07122271264889451b8396146a7f9c0bd1fe551d619087c4a8e701542c348bba3c622ec12285d8a82319740e994109aab009c6aa5471870a00b2642cc851912139464d4c8589c6321295dc663257551be8908579070a16329f8c00d0e150d2e8f1834a98734fc42738c388ddf1bbc16045038f1a208c2818318a58f199c963546d88d20f1aa35c6731b4930f6192834e987703cc92d4c39987230ec2718c3ca8bb19fc8388660a8a35144a2e5469864a305a12ac5f704a9515607781711be145f6a2a8edb22fa410aa33c1e9044932162738c84a8cb07a43745463817a0d0297cc68125f1357e3318c6d1abd41c615c90709043013c4105459818a0f1a99cc66326715156a2c9454a0e30aec0164ef388be11f2773cef320e2088c7734ef38432086c77950f98cd643e2a30d0a321aa0c4c81152698cd649a290cc05b2431517e187815aa8bb32041968c32a8b308741088ee2a50b3c0485582172101340e1cf8cf38d02127415d86608a9f340ca2c8cf285ff4a142a7819305fd35ae3338d6a98cf319c62a545b89c6306a65eccbd1982334c2708ce0997b32f427284e3197d340e6818d3709c2352aa2cc4e509c633eaa27d341289e1b32a2bc32313bd5156836917d1ddd04960298124a8a731dc1968c2aa8a30c9ca27c3251849513666d853319c1512e07e80ff0cc15106a20906d04363bbaa24c2b1055e307aa23ce8325ed51161928e22a88717cc6e253f38d0e4bdc9f954418432088c771543f853e2072a1ec99509ca2642a1dca1309ca27eaa1cc603133d50de05e8342a86b14bc79b54338d421a8c69a5431864e0d32706c6031c1a43aaa17c3050d2d11de8d686cc88e311dc23880c6a72f1c449cb542d855e4d9ca15c4df284a12fa5c6c93f17194f7e35193de87430e8426154298c92142a96cc66b25b1509e2768da2a80b1f7470a4f33a80a1dd240bcf33102d50960869168a84713bc6d154218b920b2aa0fc63f0a154c5e38691690fa24c5a34dc4f50d35507638887a32485506e33387ed0c8245a25cfc6a50d462e7aa0cc34f282f379416154158ae219d4300934b83f21652237c46f26953d0e1828f42a8271374234854ea823161c02a81f0a1f345ec87c86cc9fe7031423e480d8cda20347f9540f818a120294dc66325353e2e2e58f8aa81b0a5c316540b872647caa04c6032781501e14d881ca80b1f742855403803a009c09254018d4a1a8c6855301873e161a14cc29b0c590a3e14c828f0f7d2ff6232841c97ef1a8c3884bf18c060a6c9e046db855e45a219cc6db06711f4e2bb858a885712a421587510fa52e2e351936696c72d8c2fb85ef172d2d8e68285f117152d7e5af8bf116c52fae5f58bf717fa102498053ff8c0618aa9fec01d00560ee2242c5330cd612148bd4d438d46350a6b7cd6f0efe0b0432286411abd4fee9fd85ef0be22e3a9fdcd110bee2e8a708ce110d0d4fe633986cc969f16fc2d88b4e99e734bc2738cf2a4f717b493d53f7852e093a633cc6709c230f29fac2af0cde0b6a1bac375223532f665e8ccca7e719b46074cbd89ce32f29f8cc4f09ca30ea9f7ca2713fa138450a53eda7da138c27389f4a7db27dc2728a0e9cbf020404380bb0186397a636c66b0cde19b463653eb8cc61c429f4c5710c02178a601c6a50d46300a910c60324414f9e2de85bf15f1434e331929497e317dc5f85037a1a6154c81b51698cce) (ReplayFast.packedGroup 6 0x3c829accd9d296137fe37d93591bfd47ce2e385fb23e54dfe1ed9270a6db4fb49f7536189ce283a798c96112ca138c4b54ea79e623a9a942c4d1099219828d7c4d509b207628c3ced728ae27c289fc98f13c626944ad937f13c93b5e76b89ca9ca3514489f83251ca20c9ca2d513fa8a6138c617832d18f543ae66a8ce309c633b2831c0d1035141062718bdd09c6045c54e500d99a62a8c08b8be0a0073b4c50b4fef82723f8e34084dc9f3326544a9811713153e4e7988f8e9f133f8c2138f209eff007c1e34ddb8512086c6ed4f7392e225f408b89509b5b0c3c6d64f3588b21f6a773c43526c93b8677090632102084c7804ee19dc2086c10a8eda9dc3410c1108ee29db351049424ed7a90a26ea769d2fb136d3b1e10a821b1dbd39461928327183d33fe4c08977034a254210cd18704323b1410b8fbc99ef041c0a942199ca2086475d46918d2233fc8208cf70d2233fc8208ed89d6b0c9ca344eb398ae328c1918cd49d5f19e4277869499ff1a4410f8221042a3b8267bc2191dad252e070807491c7045c9b6916891bf0c94a9148db834a4652464c49126c1225e1eb858690cb045c8b447358bf21cd214ac8df112e236c4718409052920a667f8f88852b021c0408083052a20a480681631e6920a6043808101060a547bf40d781ae16fc43047358a560ec4a4b41cb8cc64eea0dccfef1e6d035e06b888e82430eb422040d7804a008400c80230b5e06e48a384f505961adc06b8491235d035e06085af0032009401180210372451c06184f505961b54356851b11920d0405d81b7010e187c04186b703961a6c090887b1296035ca6d830510c20824769806b1ca23b9c76386c91d8106e633b88c9018216bc0dc886f09de124434a94130d6e54720dcc0190042048441480bb119219dc0408085004616bc43d894b03721a5c35a86b905563acc43241b9905202ec15581b881af021c0418f911f323dcc06b8f92837320a418288c900320084090887b12960f0405d806f081a03040db80810046020c2d7886503e23a5435c913f09a61324265938905c60b944308cf71ca23ad475b8ebd03723b0439a8ea89ca3086c1118fae90cb0204042826d10ca24a4757494b818202ec0db8e5110b920a62d78f7910523df2494c249048a3e8a464c5af293e252c1e089290b822322709c5f51c253e1e04884309eeb0ac48754e8f9d1e3dd279dcf3b200605847c350418436088c1109040a99f03041a04f3d8d4e06949dd4ef182c23cf2769c0bb0b5e0aac7bc894a9d6709cc0f84eaf8102021478a8f1104863c5a28dc0c30182021c0418679299e1a5435b851a9c4f057c0d5473582be1cd20dcc0c101023b4c7578e2703723aca769c0cf019a3bc40dc8ed29b1717e46c554a58c065292aa6c02b00520af2aa5c5f90b0d48de29583b1246e3682a72c6a30bde1c4269fc029093e34fca728516a5a317ec1db92d0aa9309d4aa3c0db014155162bd81ed1b41550e35185ed274d11de1928477187952d619294b5187955060368376aa7f2684a9ec9c1022e255aa9dc1871b5954e6077812eaa6f19bc7239380a9df53bc031553588b611faa99c705246154c621e8d3caa5f1c1404a552d82fa49526bbc66f1aed54ae2718a22aa5319fc1805527856208b418e51b78ce61a8419691b6a69719d49a54e118ae218042d88e10aa4b4c3ca3355238d4e44328c8c10d25ce137c8c85519a4e6145aa57c04b014d5236a8c8da2a0e71a9438650478bf61622774c52b076212f276ed48d00593986196866f0b723b7473092f69dbb07e4a5746918d223ba476e46918d22085c109905a8d23411c10e907285670acc161435b8d220d6a765c17702de3b2aa90c2790f7d4d6ea79821d26b5547e35485230d8147b6077817123d9028e02180a2aa3b12446d184bd00a6456aa8dcdbb0a4e13aca8cc0530979544e3378892aa13199433389aa9e63544ca848f30aa2f17e42c7551581f603fc28c551382c63cc2796c16302ba3cb2100c2870401383e01b837b084e383ca88c0cb00c9462687783232311507ea0f906321560844840541fa83e087c10a906ca83f414c10c90428d9714cc87b87dd283e1b2a8d6c52b09893fbe8d68feeaa1f158c0738566aa1b19943884f779eee3c4aa85c01f00dd3e267918f8302be3e5a7bbcf7702be3e22798cf4102ba3cc2a84c161201152aea558630aa0f17d46e254f3806a53caa82c22300d1540e2fd9110aa03085c3a954ff841a082417781d8a9fb00c404954fb83ba08f2a7cc501235553de029811ea6b74d6c15054f5a896047aa79c21d00c153c64958400a9df1bf439084e8a9db00c403153db88b64f6aa75c091133953a626f93a6a9cf0ad418c54e5831e054aa0dc6a128350fde07183f6a9c7011c0f894e18bf6161aa6fc6d30ad940de81b90d0a5e715dc97954dd83ae081a8f4c0e923d146d6711829f2369536e4f88a29034a25b2a6cce1d0c3d535e1c8851d0a32162c1c28bfca9ab11642aa42df80b2016c16f48ab85be535402c88aaa93f1b4ca4f469b8cf21a6a1c8c65b0a3214741c88bfca9ab0b6c16f817d2521106e232841aa9a7197c32984dca94f14f40a5922b0fd53a3630485b11d1937666ec8321294d0f4e1e98684a613198c98454758c0651d41b9828d27814c0e98185e0a9a301547ae54cf8da613f434a5179a2f2))) (q (ReplayFast.packedGroup 6 0x3c9c0068f1302da031405e828700ca3c2c0c58193030a3c347928f0f00f603440348f17025a04d43a180b6826b0034789805b02da38b43858f1f08b23ca41f08131871649c2096c34715e101a60328f0b030a3c3c06881931e4a0014793800d1e2605b406280bd042e0d2403480b7835e15442a9848307ea3c8a034c0651e16061478780d103163c3403d81931e4a0034789828700b605b43a180b70e1501960068f1305a205b4098800d1e260b44143816d018a1ca48a5812d23be019410982171e223c5c78c8b2715e2449412b83471e1e3c5419b80d100fa071489486150b22187c7944065801a3c4c168816d23ce49dc36e80d31e22017e78a8f1704ae2c9a002c00d1e26086c03280d11e1e06140c181871e163c3478d82d100be0534394914b000a477c37e81890b220802032c06900ca3c7c03f800d1e26086c1728f2503b605b409a936f2656018478e8f11000a44642c8860b22c20a04407413580fe0034789805b02da031405e86f70dfa4a5c8fd80b91c5a1c74714828104f63c6c0c38191031a04d47878f0b1e1a120c6fb85050aa2053c8c481ae80d3019478f807f001a3c4c10d82e51e4a076c1e480690dee4a5c8fd8e29032e3c6a032c00d1e26076c0b6806507920bcc79483c118b50bce10d8289163d01961c5800d1e26086c0628d971b9e453c2c882f31e3a00dc1e780650dee48a49078f1522ba12641c3c1dd047d0bce06280bd05dd076e0068f130436031405e80ad05ca3c9422a8f1f03b60f241e78f1d05df10cc23f41db815a076c37b806885cb0034789816d0326065478591e71e35076e8fd80ad001a3c4c0b681db1e3602dc792819323ce3c2a0edc187032206347878f0b1bee1ef205bc0ad016e0034789816d018a14bc22a8f1f07161d340c58e2e837b03540698f0f2aa63aa20cbc16d032206344298f0a8313019c1e78f2122323c7202fc1850306017a09ac191031a017e1728f0a801b003402f8ea928d20bba02fc135001a061478780d103163c340c88f1b00be02f403086f70dfe1d6c3758189040e53740de81cf1e2a3c4411987cb24263c5a0c4d469001904d600680c11b2e00d401b8f111e3a073c10482070cfe0bcc09a8386801b017c78581971e52101c754800d03b60622203c8091e4e065c79a8f2883af515c78d400d9e16017c0b68ea9031203440068f230262452c37e806900c20f4401a8f2722863c420cbd4a3017a007403581971e1600342038f2283133c3c0c38f1b03123c940c18f0d032e081ca5182c91e521bec22c828b0e52108c09680d30fb5065e78781871e36060c786805f03ae2c7478a400d9d52017c068800d1e52528c0e78f11006a018437b91fb0dca065c71e46e582da1b92429cdf72521003675480d100be05b442981db001a00040018035249a3c4413f8285101f3c5c9988f14801b017c0ed80d102da203c030800d1c75203e02b805f02da03440ed880f24763c34145818d1e353cd6959955485df02f48b7405f9e6a017c1774f35840e007405e82ef241201ba372d291031a37da02fc05f0dca202605e93ec8dcb081479392b31e2e087c788857729c646e4790405f817a017c10442ef9d521b94571820d1e220874a428f171e160bbc5788f208dcb202437242ef9d523c6410e8f1706ce0d5c1778f0e90133aa405e822104463c4478c8f171ada0bb41748f0b032e448c78744079d5205b40e78f11006a3cd42038f1b030e06440c68f0f1e1637dc0688808880f3aa40e78f3503ae3c542038f0f03062c74786440783ae3c541908ea9039e3cd4788803501a2018437e86ff0e3a1bac1198f17257a101c7928f270326065c78552bd82da154c0d785a9068e536279acf11044238f62038f269b3f149c261485388b2132c79247db9b3e3c5a0edc2c9017a081ca6e81cf1e2a3c4403e828503b63cd402f8ea883b70b24103820d03b6065c372c5a11e4d0bbe0cb8f2705de0b242d0820c85df065c7938ea901a23c6c6cb84071e520a2c2d082091c7e3c548d7807d1e4a116442942e58df63c320cbc197257a3ca20cbd5551d5203440cb8f0d031e3c9422c955d02da030402b8d970dca08847888f19039e35b457182c905de0b942d2866102120e1c78e936f1c7a4fc437b46e59e4a116437282c91ada3c443ed922fa9ba01f478a46e59e363c94068816d245e04b46cf4197833204a409e81971b2e46bc079955d1d52108c22b8f211e3e1b941c5816d01ae3aa46cb8d6d059238f478e805522323d7483885a525f1108e079807b02da108aaaecea901560a14145827f1e2a3c6c78b81d7032206347858f0d26621b96788803504421b94407555b81ae031a79ac187032a3c3c79a8f24aab3553c78b52b39e420384959555788ba3c82aaac6271e2d554e06f955180e648261f18f20905f01f40e2920922c23c4410b808b1d51080e4178202aa9f03a4790482784f2090c413935a9bcf0f240648f2101c60f8475495051e4d07f600881fc87d30fa42d08de7078d548e0b9827d0e15177e13d82811e2e177c78a548584263c641768f12870f0e1c6f741db839e525c00e806f07d2076ca42549781c63c82a42c3dd0b1551a61768f18a8b735b4788545785d23c62908c07d2421510619e8f0ca7b710cc9ed4ddb8a2a457258fc5931bb600040078b1e8e9b1d3478553ef843a3c429f6c07307f2) (q (ReplayFast.packedGroup 6 0x64e01281311e16053e0b8814e82fb02b478b81311e16108c90c8ea8815f04c478580250192108c754807b015e3c349308db6815b004400781311e16009406484231d52039478781711b6e3c641648357015a01eca2040ad82623c2c01280e51e1e05c406484231d52015c90a4011804a108c0c98ea8801f0094aac80ad08463aa4007821d042e075c78881cf1e25003e01280c908463aa402b81311e163c6c0be800f24be4a9c92881bd1e260b4411c80110a9506f605684231d5206f401a945a837b04c47858f1b02fa108c7548057004a0324007923a832f108c75480370379003e0568f1b02623c2c03e8001001e3c540cb8f1103a2075c0de86f7245208e46b68f1284730b440fd41d788463aa410b81d6837b0094064842300c23aa20cbc0ad02623c2c78d84231d5208740cb8f1305a223120cbd22f015b3c6c0cb807b1e1a02b40028152832f0b240988f0b02fa009406484231d52015c92f925102623c2c05680050df60d0a0c9c2172ab10626aa7802482630094aa784d31e463c5c0988f1304f6108c7548217004a03240c983d11e423c9c0c482f30e3a16443a9419388463aa478b81311e260cf43a38f210313136c79284d31e463c5c01280c901ce3c3c0ba8553035e3c641a383491e360baca1b4131815a0014a34813a804b3c84002845d05ca108c7548189004a3c4c10b81bd032e164488c8f1d006e04c43f987c082630cdc22e81970b220f1c1bc81311e3e3ca4002919f1e2a17740c98773082108060b88f0e832f04c478f8f2908ba001419b8197233e3c542ee80251e2607140c9818904f6108c7548217015a483c3a7926723aa08e423f8425082614040a28200832f11740c98189004a3c4c13d84231d52085c0de800507da48440cb43ed83120094789827b037a04c478f807f08463aa402b8193042e164488c8f1d006e48ea19bcf2908de0622098c45d0326108c7548189004a3c4c10b81bd000a467caad8f151e4e0f846e7859107da483c4178f1d245200dc37b8131079a3c8c26984cb1e1605fc79241939e4200140c98f2908ae166a0c9c5ab1e4a06240128f1304f606f42118ea9042e177c19b8f1b032626322d5c0050b55177e00284db1e4a16ae22a8f210b372bac78f446f8c4e0f8479340259e42001422e80c7004a035c79385a107c22c520c4cf211e2e0aac0c48f2708ba0f846cb82a904af11fc12b84830bfa44421f6c3ed05dd07660ec82088313035c0c4446b809201aa211d4972aa1101e13f925e80bf0fe402f43f380920fca1a1c1531e190cf610b81bd10490cde785817d0e990bce1e68f1d08ba2bb2172c193018d0a261c1937e84af11fc2948482840346ac78641db87c23c9c06b800511da555205bc1331e4a115478f8ea903b60f7c05b847b1e4e10cc78e83cf12f1076e7878f230aa626020a6c0e9240904ce0c98005026605320c9c0ad0046006401280d71e4e166c1f09146829b3c3c7548f17029a3c4c6cb85a9235e08220a6c0050f762b8416483451e3504d603e93371e290416083810902d902b60c982c9020a3c2c0a68f1305a23c6c78c80ad02e205dc7878f0d06b20cf2056c1051e16064c0a68f131e320b4478d82c9000a02b478b8357068502b60828f0b03b63aa40568591026a03b40de821710621d4a0a6c193059205320edc0ad0782006c03841d7840e3c4a0cbd19f1e2902b60828f0b01da00a4aab83c71e420f8c7548197016a02b494891f103ad065e7909557004200140cb86e31e2d065e0149557078e3c841f18ea907c23c9c0828f0b000a06f40cb81711e1e0b84aad41978052555c1e383c9020a3c2c09a80ed252237c48a580012975064eaab801b03b63c840c98e591d51064e0c98f170052076c24e83c7020a3c2c076819709963c940bf812b229606f42c881051e1604d46cb95011e2605b42d481071e523c3422c91cc832f064c78b81bd0052076c1e38591026a3c8c0cb914b0dfa540478985a11e4e0f44a8241db832e452c37e92091d52064c78b81bd1e42075e1f083d71e4e4dbc78e4197820a3c2c076812e832700840c4c00511da3c82082c005020a3c6c09b8344829f0b84787410582023c3407680270326053c919810508da119c7928f1f22620c4c0cb4105832604140818d971646187c0c9414f8052040c08281930dfa0404786817900f604d40c48f1300b6053c3df8021000a114c0638d971e4203a4591846b1bce3c5a0a7c021000a03240a780c68327008400281930192555c0634197847e3c520c9cf2902023c340bc81891e26016c03d8135032e064c3df872502023c340148021000a136c79287c90a0214147908f1f162a11bc8af41978cfa04140818d971ce1064e081810108b2459c7924189a8d205320b6c5a50b5619820a6c027040d04d609a8027040e04d40a68f290516075a0a7c4611e41053609a8027294504d67898f2105123ca400284610bbd04c610b94bc825b034403140699e4e01963138f2880bf038c03940059e42001475483e3000a3aa405e8072800b019478d8187032206347878f0b1bee0014006d14b0f7900160028f2700ca3c6c0ca8f2503223c2c0c68df7030e3c3c0688069016e3c3403d800d1e26016c0b686fd26563c4402f87be816f116422a8f2902623c7a02fc00d1e260a0413d805e80d30f241f68f1d006e4a249274065800a) (ReplayFast.packedGroup 6 0xec49b24f0b89321afc6e884c31e1e193c2668f0a9e1f1afc09086b90faa12642618f0f1e223c4e35992d129e93c462bb85cc9e1f064c35f86bd0b0e15dca3691029e1b35445124f0ba5a2545408f47f389321fcc6bc47d5824212649d594231d5e13bc1db83a505e6456c2e2946d0fa93b5ea5c91ce9d8f057461e4ea9864a4b62741c4dd07ca0f642c34e7d979a2f748e78c0c9ce3536c7c74e67834a3dd2267c4cf188a35e272cc6bf1c7b54546c84b6da8fa15145b64d99827a366271dd4e7062e09c48fa920e870f194c32c865f070d38be74f8bd28937126c28e4e2d820e05621e9c5bd07a5364e0b78d92853317d414c4d3f82de531a20cc4191a7d093e2f8824e9c57085c71547fb87be1fea230c0e908c138a607482a4874314ac1d0440ba44e102a713c6d5299d383606594ec9c0f00c4a884e0182ba530a6d5c4ed1b5535ee2918d7a9bef1244a8d4de781ba54c2281c6a70a05192e332864a9bc30c7ca4c42ff88da0bfa6b7c6671add373633293689b6f1aa4889457d8af24f0a1d5c2b90af9026604c83aa8ff711743fd472b8e5649526d2c0d91a79365e3318667180921361eb884c9b2b01448c54d93819a389a6c8c11f0246014c6e8435f848a53f2177c45b05dd0d561aa835f0d81354e29485f908e60ea42234d51a6aa27b23ffc1a524b11b9637287fe9a9b0a7c92c4d199bc24eba2bac52302410ce62ba83389a1f182473f4b5384122b8c2bd8588901318244044b238be618aa0f0c20503c12c7e2bb8da0963b19dc575c5c50d292b86312834c955b17d43864a4b86ea3772479c13d28f922ee5c38c3c90a717147bc48398bea4fda418c5ed1c1920be08b8164904f35140a18ad8904b180c3048d4c904735443008d52902f180c3048a2a88c31184241480f99aa045c5524809902e18aa3fec07d256d1fee2b087fc8fe731143ea43758ac60dd42b347dbaa9a0e3a3e5c5b528290b1615882c48f93076417e47c189de46323ddc6651b091d6e33787538cc64c4a3a7c6a7056a208a3a6c81b0f3e4d2a392c6670d421c443e3938b0f46154c1a7402591e6150c0128de88deb19ac15886e90bc61bbc3ba85530de91c6615886a10d7e50aa372c7991879182e733884f10aa463c3c687990c164b9a30ac673064e0abc33386a10e221aac3f691690f061e8c3ca85331b4a182e61e88390a85178e7418d828bbf139c6c143f587ea11ea2d5d2d31ead16762ce820c8b370ea4a8b454ba326213c29ec78d0fbe50a418c449b82a605640c785168007115c0014479811209147a2446f92ce10b650881171361108e228852523f21122209c22100ce471c1ce441188aa154c29e440781e21c621f6c55314310ece22a8e06836f02ec06081b6869308b405a434381fe126a19ec5e31cfa0c5a19bc5870af24d72179d5191cad0b966c8919485c3012c7ce42d181b2093602580a0847308e42778a34847328cc29582391416148c2048a20847308e412684ed13fd09362918d43049a17b425b84df0a56148c68786630d760b443898d690ede18fc2878143192d0b462d785b70b0e15dc68c424d8a46350c26f82d1049a2882168c5ef0a4e198c45d8b52849b148c6a184df0b7a17bc331824d085a0b4431f8d6885a317bc6fe815f27bd09362f786630ff508e62918d4315ae08e42768aac847313bc56c86630a562adc2f784df1176292a119d45118e10806023807083fb1a9c9d341db8be64c220ebc667221906f60de909320d2084c78441bd9d8e3bac1109048835b0ecc93641978cd628820c9c029003e047a0c4c3e50b42373a0bed52b142100160028f5f1ea2090c7ac414f9402280c2718a08826b03a4895413389223ba2098c117230612ba075c5f726f502de126836d058102d62f693e8815f18042d9862a815b17ec2c64069a2fe1eaa032d145277900960d6814a8023037404f400f81aa101a006ced7230e0c9c19689cc800b001484c824920b50016125824520a1000e1bd8e008003062478b800104fa3c6c13c8f1504fe3ca413d8f1328ae43f2000c02500060b84000400383123c5c2118ea9042e003c78940018002108c0c4802501d6003478f8f0f02623c2c75480051e26000c37b91fb2452004423c81db016e3ca2008cdcf0b2207f43de400d82623c2c211845708aa0042001cf0f000a3c4c0988f0b08463aa40c4802501d63c5c0648061032e000c78e91190b220034a80400580ca516c2118ea903123c5c032802501920014a7986ff0dd601a478a8233104e3c6a034c1891e2e019487690fd0b4201a2007c1891e2e108c754800f27dd019600082c900ca3c4c0988f0b004a108c7548f2105c203a478787bb1e2d019616480b502623c2c01280c908463aa40328f111e4203a478b916529e501968a18f27039e08240c48f170b520192008cf2902663c92007c4231d52062478b822322863c9a000c00f00023c4c0089457004a108c7548d6d1e220874aac401182623c2c008820105c20092008c0011e2604d40988f0b004a03242118ea900ae48ec0018035249a3c441648d6c8003004400781311e16009406484231d52015c6c98d95015a3c5c057834700021bdc37e86ff029e1c743758f0f054205c483185f50e1601ec6e640018022009406484231d5201840c9800102f9053e1ac8f18815f004400781311e160094057814f02f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c3e44105826206242a680690d020c7c35986b90b56311467b81531b6e0e3ca3681050b320bf434a830e8b571afc72b93650d7e395c0348499292a10642d585771b9d29965438a9714ca2adc55a82b117f9325635f86bd0dc2221c615c3f708a12ff63358ea91d3e323408b8a8697e72f1c7548bf4826306242a284cd026213fa425cccf0c1e33423d5cab50f1f341c5f981171929182e45d85ff9a2a2adc9bc8d08899f2f5c5e38bf517e60c94425449ba7121f22098c6bf0312151426685f309320c7c35e8131005600a400f85790832126c6e18f5d0d260fd42c6826112f6278c14f90a68263133409181890d7e133c26f80690d0217cc24c9495063e1acc35c86bd0bfe41c47ab8b7f27121f240858693027a145409881e304d6160c22785ed1366331c64992bf1a3904c635e858f072617b44d98969142604c44ed45ff8d7e133c0c480690d02126435986bd003607bc24d92f30bfe19743e48bfd0d260ed4a8b45ff863e06242a286bf09be01a42f98499292a16ac4bd8a0312be278c16ac29f0ffd062603484990d7e525435986bd1af2145c6228fe30716062427a91032712182c979418985aa126435f851700d235e46228fe3063e17fc0c4830f05ed17fe24c86bf0a2e0e2ca4a86b30d7a17fc9c48ef50c1707bc83845ff89321afc28b8d79188a118c1c58681063e1af41e38e83061e0bea2abcd5928ed05b6359816d06010b5635f8d79063e4c32034c06909be133418f82d50bfe1eac2ab8323064a2a0c7598117263a08cc2798123036a536c1828f8e8aaf0c7c2f984cd00d20b543d585ff067e1afc26784df0d72155c0cc860b0aa251f45ba854509e615a409e8309024652c47fb8fcf0f1e400c0b8923925da3d846c18c2b086a31224e2cd2f034a2afa305c557063e536c2ab87ab0bfe0c7c266806905aa126428086bf138a069465c94b1027a1464297860b12ad32e62ff895718571e343d1879510aa2b849a049c5856214044e2860b0a5e05d46bc813d296e1e3c3ca91710f0a2154161946b26821cae22c872a8aaf0c7c266806905aa1eac15885ff09be126428086bf069e1e8c3d3918f0f1a1e5c16194b1027a51f428c852f0aae30ac08b8acf0c1629ea615cd2f0c16313a3d5c7ab134122ee45d8d828f570c7c266806905aa137c61587ab136d30ae0348c2b09e626d2615c31f036a26bc4aa80690bfe069418f84cd05aa0c8c19f8305205917fe18f85ff13491eae339832d0d7e4b648bd852f105a35e43c694ac8bff0c7c266806905aa137c24c86bf0f560c7c2ff89ba94e31714a1745ff863e133403482d5185617fc2798ced28a229c22ffc6bf185635e409e84cd063e01a416a833f0bfe335455292fb29b6325e8b9882e8bff0c7c19686730f6a1e5442a86cd0bfe325a657c11713c9325e091830518663f5a615c4cd02460c7c03482d5067e15141828c2b065a3f3c619d2f513c930ae0da8cd525f639c2538c31f099a403461982b10d7e35e409e92cb29cd1eae3d58a7126ee30aa3d5c66f22f63a6c416882b101e1e3487b832d0f6a36643d542d58d7e133c16a89cc93731a4c7cd42d585aa26e44d14b139526328c9bc8cba9373277c20b89b913ae4e344ac42d5867e137c279830905aa2ebc60d8c250fe7105c98e42d59346048c15784171ee23f3c16a83271c5e32ea20bc959022e274a034c4cd0be60c7c35f86b9162601a420b87f3192e2f1c6468a87022e4e349858d9119211fce35c86bf0fe632bc17ac5ed05e932be3dc85ed197226cc9c68a8e8f7317b465744178bda31fa034cb13063e1afc26685f30d7a35346758417065a330c5eb8a970f72045c297806925cd105e589831f099a3534675832d0d7e0cfc35c8419082e1fcc78783c7063e0cfc78786190d72375c18390b90c06339278ac41708320f1a787c31f0d7219f49918aeb060e32f485b4ceb8bda33aa6a6c4cd0d7e2c4c60c85010d7a0c8c3dc852f0c1615142f68cb88c170c8c15a860b1e6d30c62f68ad68f7312646bc8517027a31143dc84dd226e078c1c58463229e30a62c683db0b112c4e5898c198bda26ca589c31f0be6133460c86b91626305460d8a6f034a4de46128dd7182e13846a68b0496270c7c2f984cd183230a462b8c351506045c0d292df053e2c4a614c31f185217b46184c29863e17cc2668c19064a0ac424c86bf1e1e3c540d28117296a0d3c09e87a30f4214643c690f70a5e314c61483169e2b17b453f4f0f864a0ac41618f750eea069487b928706320c5c09e85190a5e29fc614c5d30da1306635f86b91e1e312c6148c3f176a29d460c8c43022e15142b381991ee93c3e35f86b90fe617b463247f388322dd42a2856308e61fca65cc9b31a922b5c65c8c6f1a6a0abc0d2811706465062785cc4509b9325e6848ab717ea325c6258117055e0c8c1618775231e4a1c3d194b7069e04f40d2947d1a29399e297936a9b230664a384d1f82da0bf2689c31f061d10de251849923ca49b46dd84cf086e06d419f800d1f9e40b47fb8f6101de23da64acbf3156a32546648d131cce347a143c287050641aa266c6bf1e160ec41d28499099a36f46c882f317fa5452266c5f31e160ec435c86bf0faa0e9424c86b309be3c3c2a684cd1e2a198467b8bfd1cad3c5629783b10aee281c5058a09140a183c9344f11a54a09b2787cd7b1e16) (ReplayFast.packedGroup 6 0x14bc22886630d421c4442791d30cd636f49d38cbd09c60f0442544518d4231ec158886525364eb466641cba39e4ae4a3b413593be0544331810724e614bc012831f00d21a9c09a8ce30396137ca6d8f3e8397338c33187110fee36f48758554826b01a40a886630d4e1c443fb810724e614bc09a8c0d14da4ebc26f84e31b7a300209ac6a702a2198c083852f063e01a409a84df29b63cfc51441358d4e01a40a88e8b03c6198c41e9287027a52c41908d6b04520ac4083854d19ee49cc62284991b7a072c5678135157e138c0b693a08397198c389873f10ca27140b381cb01120a341364151820e49cc297813d004a0c7c034815115b2352c6098ced1976069433386a71e7e1c4c26f873f1b7a20bc69b4151820e49cc297813d004a0c7c034815082cb0c94350883d0fda4a1c320854282a31a842288dbd09be13340b2815117c105960b28c0b14d64ebc0d286e482cb0c94350866702c913366588c8115222f440d284ce88a31a8496387110e1a20f4389884f22e24a1c39f8451196232045488bd1277e3282228c26b064a413c2a1426ba01a4b9c5f04107988a04f4012831f00d2126426e810709da09ac0c4815103121a845e88a8717fd062656c8c13197634dc353818884d7126462284dd020e13b418f81b509be0094034929b29b60c3c09190031f1d054633386a1107a4a1c4f7947713b9041e35f8c452206054424c8025063e041c18782bc820f126435f851726ca0544359910307560e2ca4a8cf7020e41c41c380bd013a09ac24c86bf26be145a04bc0cd012d0f96535929b14d909ae18f86bf0d7a09aa15ec6b31a3d09ae22882ab29a209b20a8c4990d7e145c9b2831f067e126462284dd004a05441ef8309001a42d20a8c49904d6054435f8517188a0e2c23184dd004a1acc1f29149057a551427f43e58d7e440c24c826b02a2145c1c594950d7a0f92119c4cd184a08cca5844cd899a1ed4a5b8cec899b32ec640939d1521126e94d9367184d10de19194e687cb362c2bb948129a2161a135c4990d7e145c9b28499188a137421b83e504d510de18f80250612126435f8517084a049c62284dd086e13fa135c3df04d5059642194b0826b0c941918a82804b009433c849928fa15142798f0a804b1ae435f81350faa01a418f802502ca2f0c5308bd317922f34350950d034a1e8c1a8829f15e9059618f8069026a009435c86bf0faa256424d8ca30cce1ae435f87d500d21a843558741063e31dc64d81a5082e059409e93651cad126e35c86bf0faa00944ac86670c7231d46418c7b0d421aac38784cd0efe1bc463994210596126c2d7873b8c122c8a31cc6b90d7e00944ac8667093218e4389876d11c61cec64883971bae322239dc6670d561e640d291c312e918e608b873b0d42191465982c3034a4aac3be813d0f2e3dbc28c40258d721afc35e80248b5733141cb8cbe804b1f5401289550d4e205c2d586392a1a1e8c5328bf517d213346064a65a70a30f231cc6a718022fe419281a5187a20543d187a10c6618e43c690f70ef2399c2a145aba84229945fd8c010b562bf2532c6a70cca54343d1884f14ca3024a228c0c94cb069479e8c3d053e2c0a40bcbd717ba2f642668dd717a91336a8687f70cca0e5c2708dc10ab6058c80540258faa009220cca9509c22a72012c5010562199c353802510ca205a012c9610562199c3538e8b107a1aac8b48aaf21ee4a1c3cc811108de4bec338895b064a1fb436692eb187a05d43078024826b19e4034831f0d721af42668eaf0d2a527c26f92f1026a10645328a87155f3a2c0f192f2950f54343d18955135e26dc3d589a494cb26ac33388179cb61aac3cc89612006279450787ab834a30f220cc9d31346199420b9316826b1ae42668eaf00d204c433c86950d7e137ca4f91030a5e04d472b83ff0831133e3338f3e88334bc426787ab136e106450b47ab8f562844511950d1b1d1eae8df91db109e54345094135899a527c33c86bf0d721a5418f80690262440c297854d25e23abc24c86b3027a33dc3308c95026a022413287ab134a279494f895a8f571eac67f8975131252d44b847ab8c3206d409187ab089a536c14f88171f991eaea8492f1200611bc9cb931a889b3e6c75b82231f1904d628a86bf0d7a15ac2268583026a3c44895460b8cba1f22267c96712d2476c4b644cd8b8a1afc0988f14893731f4667949b153d106633381170e2645a43b68649056212ac64584e11965062608b8e5a829f19943338afc82631ae46eb410596562cc49c98b2c80d31ae40828dd70312151429784cd0be60c7c0988069029e1eac2d784cf0832126c6618c8d155e06943054419998a1064648449b8b5e133c9bc8a6480d304c408281890a8a14bc03484cd0be6126435f9495063e5204543849a97e717b4682478f8cba0aec980449b829e29943c7939f22f620d43cb849b13c52a1e35986bd1e924e2415d839e893710649d78c9088332fcc75485fe82631afc08281890a8a133435e8131075210642c683e1088e11448f7809d0cba1264a4a8b7f09b6048c08544198d7e01a420c8499292a07bc2c08f5682630c7c03481890a9a041499186bf09321acc35e8a870262395c219858709b61974340830f093504c63408130950f0414135c6bf0d661ae435e83a90b3609ac22845ab864a46d2098cc4519ee)) (q (ReplayFast.packedGroup 6 0x14bc13587a325d60a7c4a8426b92c2121c352878d0fbe1c4418b85090bae4c6a0a3c95b12d622ec75481358332521a034c551004a13cc27884eb00d204d413582b7063619ac8bd882d106e258c4b0895910b621644ae849b0f1a1f3c3cc814524d6046415883250bc622ec9758147072a041e06a810686372b141198abd028a2a4215bc6a114d6298433593a722f60c9441b90f90f321894975426b826a01a427984eb004a090413589ad134626d419281430a9614ec29c866b064a219c45d83e522f643e40d0882d0f1a150c18d82b7050a174c3fe426b84d608cc08b84170aae050c506426b84d628549ec89d284d74c7450f89dd10d60ac40a187cd250e150a09ac4eb09e604d44db8a17022e4c7451a41fd869e1e8c3d2918f25da35f209aca6d09e613ac0128135157d06262de90d2826b258c09a87f3152104d60a28135046505168c1886a826b4bec98e410786320c5c0a281c1128901a627584f3004a0c7c034895b09d62f8c083937719a9041e2798cec80d30c7c12089a513de256c35092c70cd6279c43889e5139a050c2438117095636143e687d721ee1f7494387410efe143c2858511296246546b982c50a760cbc214803b019a0172012c31f00d20094083947d0a8a06240c184df0d721afc09a89f10d424b1c3869171253609aa0c1c6bf0d661ae435e950f0ace060c9374189820e07f426f86b90d7e04d4a3e813d00d2062422883e52006155c20b4451831207f426f806908a1126e4b689550aae2562228d2c907cb4a6c4db4189804a1ae435f8107026a07f4278947d0a8a0c7c034849903120f943409103061e048c62282bd19ee063417b85a904663f5a1f2c123067e0c24a288fcf046728544b58117136907f635c86bf020e51f4622854516ea126435e84dd0ac644dc33e911b1b9e0f842c3413589d62db46dd4107863e009403484990d7e041c3348681067e04d411984510d42126c0fe84cf07ca1854a168a6e8c2b1c6494d43e58d42198c19f8f6707ca048475a44cf8cc64a6c27384cf07ca0c9c1928bae899f048453141fd88a20c7c0348025020e1a0409a82330cc619a40fe929b17862ec426f832d0fda36f42978e5883fb1a8424c86bf03fa50b460a449b88a20c7c0348025020e1a0409a82330cd2126c228831f00d200940838681046619f4319449b8d7e1a8424c81fd285a307a228c31f00d200940838681026a08cc3348451181a07f46594451820e1a0418f86bf093201a401281350466461c24d41fd8d4e0ac422881fc899b51e45e9449b8cc60cfc24d8a6d07ca2f8a24dc4cd1906126c61a44cd8cc60cfc1f28a931506126e353942c87cb4dcc1848e6c846708cc56c8d4b182633b465d8c71034a199c2674233944e5144350833f04660f944f786a126e618521f2ca6b26e62f82119c3091cd504d608386810cfa19a4012831f00d2133409a92c707ca08cc372863909351b96551861595221854540449b8d42126c2718d5e89371c9454c42338d421afc388883d0f464a1c24d86390fda14bc6bc813d046652c46af84e318ed18e635094511ca2357a24dc6a10e221e8c9b987ab28a2394424d43e58d424b1c31c83e526e65144728929a87cb29ac1f284e314cd18e65f0929b09c62f62266c31f00d2009408386690cfa1a0409a84cd181618ce6048bcd1d1a2eea266c1070d020c7c01280690cd219f409a86a128921334546886519351336083868128920c7c01280690cd219f409a86a1099a21945668ac914f6398452244cd820e1a0418f802500d219a433e81351a5a34a46278e61167d04d609a8c0d159e32cc69794490d4e219209ac189258e04d43538b1317a504d609a8aa517c621fc66a4135826a29b49c18abe826b06946af881509c63aca083c31f00d204d408384cc8bbf087c34344cd899a400c2ef44cd97a630043538a86820f04d435f8499020e14642978025063e01a4266863309be536c5148663212e3cfa319cdbd021a26dc2efd32f13bd133e3538323102913362978ad91a96304c6768cbb034a199c15886a71e7e114626f94251b7904d60838025063e01a409a845113de133424c89dd0e3226d2266c6a10d7e126428c852f004a0c7c03484cd064a133c31986670ef2302c68c8a6a899f1a8451387110fee4ebc4b544518d421afc24c8519004a0c7c03492c70e1a45c4228826b84d63202228c069004a14bc22886a112d64b1c0d2918088a34b1c350870d22e234b46058cb129362b320a8d17104d504d635086bf0932041c28c852f00d2198c0a887111b1e0c7c09a845102a2138c4f24451826a0c7c4e6806908a204346de84df2535114609a831f134a0ac4350806922d1054618f89e9026b04d435f8499020e1464297806913460c943e341358d7e126408385190a5e01a43e39309064a04d42df8b1a826b126435f81070a3201a429786630d421c4441687c70cd6177c9c18325026a04844e94135864a273a083c31f00d204f4083852f24e6054433181350d421c443fb884f08a20594267938b09be4c246de8c85078218e427185b1195918e62d88c9c899f39f453093af09be138c6de8bc888a301a40a88663063e04d435081070a5e49cc388884f099e114473e929b09be138c6de8bd8899f2a7494d84df09c636f454c4451826a054403486a10cd653a418f8069004a041c9398151026a) (q (ReplayFast.packedGroup 6 0x1dd43be92870e7e25b45108143232a52c40cc83210ada05b488c41db80d2137c35f86b304ba37dc6dd81db04cb008408f425d804a1ae435986bf063e01a426f825d0a5e050413289b7200625b451084cf142d099635c86b30d7e0c7c03484df04ba14bca4f814104ca041215ec5c5293d09962e2832504ca0adc4a889711306526c8bf91be856f0c9414f91b525d611bc4d882699d4a1e8a132ca11236a25f20a0c9df0282268a12ec38f0ac5076ea4f8681092237dc6dd92072a3a13740c983db0a8e41c48a441418cce0504a4f85af0d42276c0d0c6030bda39fa0a0c141122206842f6890c8343035c98489148307197497741419a2601a426f86bf0d7205042a481390ace534ca9d41418d021acc0a084911bee36ec0c9811f20e203e415e87c882831ae435f831f00d2137c1ca802502ae0414091895908a23dec0c18ebf1faa015c03d895908a2048c2af8f8f0342057c4e989dd13aa00042728141297e097413482651bce3f4c7e08fa51f8e3f441bd81c1008208746fa4183824600940ab84511ef6060c0ed80430002057c7c741db80d2137c35f86b911e215b20c1c6bf0d661af406f926e820b1acc18f818303b60e2431986b90d7e009403484df056e36ec0868df7020a0b0c3ba877f250e20dc36486e50c722a8a372c2c30efe20dc3be873f0eea1f7497b8aa519ba46540a181990ace14bc285863f24391b2664192f7190118ce15682af05621b22082c38903b6060c18f86b30c66041415682af0d93447460a4105830636ec08681db020a0b0a31cccdb19da050ca58945119e6047a319c1831b7604340ed92e7020b1dd487b80d70b5e0e2435c86b30d7e0c7c03484df03060adc9038dbb1bee124435e8121290216241d2802d04c21b141008cf3061e23241ba820b0a5e3b6408243898aee060c03484df240e0e2435f831f004a36ec6fb86330c9e12440908b7f01f24692319c0830186035c45088fb1232249c48f89230c42050c307857f204d150e2f6916883b70c7c35986bf00d2137c0c182b717c22f8c0ed85bd02422f520edc1db02662f5a15bd2071b7637dc2488679056e527a1c7c679293e1444a6983e1071e171458a45118ace06141ca4183863e279403484df0a861afc35c85670ac6009418f86b30d7a279c0918183072a06140c394d3226e2734319854b0a22050c7208dad06123dea319c679293e23841c783e1162a1684a9483048c2b050c2d4c117192d1666a4093008a970f8444b4543804a0c7c29789e713ca256c4e684870286142c3f0917129362692288caa309ca2a52267c143090e3ccc973449b8286121c8bc94e6880b050c2a543e5822e328218dcbaf14de045c60d42b397a62a4c08b8ca283fb2f04541811718ad06c666e8be319aa203c0a24147819623d2034c551004a090403481fd0d42051c6fb8dbb240e047c08680ed01f203ec0d88dfb1fe2016480f831b221e46e46f3849b0a5e40747688f39202201fc06880310f7a05c439192510e0a1d1c04b81af0852059435589a313aa1dfc20282b30dbd06c60a38dbb1bee047c07e80f900d2009435f86b30d720f9424d81b1099e13c62cc88c8899f158c2a38aed240d06c618f8241004a01a40a38dbb07ca1ae435f81fd1bee047c07c849b0ac6151c2a48341004206c406f8e1b240e133c86c81332279133e0648bad099e434413e90ae899f3ff478290e302ee115c03d805724be49447fe90d1215e438437d8223064e472a24dd11506350f966dd8df7023e481c35f86b30d72159c2b684d9223215dca25432f941a045c4d64147865e152418f8341004a0cbc2a481570a8e048c0fe814700d20c7c35f86b30d721af41f2856d24de03647348fe508a20c9465789a488a3105c4d143e5804a055c09191151052020406e80c6865f048c0fe814700d2009418f86bf0d72060c2b18567072a03140c28187065e01ec1f28ff91cd201640798271297e09741348de72296433c84f9065219a0704a6643e5863e01a40fe81830d721afc2b18567072a03140c28187004a051c19794d302460034164868106024b841f290e71fce05847b494bf04ba436c85085dd26350f9601286c91fd640040b080ef2a723db439194bf04ba48ac86f90a5062644c2197d4d320424064364800d204a1a04970830083fb051c0348025063e1afc35986b9136e07f40c18567072a06140c394d3226e28844ef81432032461c88e826b142d07f64db814700d2009435f86b9048215240ab81fd0ada277c158832f1442050c1f292070246400c7c143e59a86443c8dc8de7203a3b4492e88291e72014c08f80ed01f23fc43de87230e0a0b4c2149168865f277c03481fd004a15240ab81472022050c51041fd804a26dc0a38069063e1acc35c89df0a920d042af81570a8e27c40fe812320063f920fec199092237746fb8dbb023e04348ad80fd07ca40640a181fd1a8a19e4a4f832f0cc10f966dd810d092237741588323282e3184340830129923abc6a281971d3d051e0a38954856f547415b4395aa1e06c42b3414780d2009418f86bf0d661ae40a3432f8b322bb218dc49122363772135ced30289051e4b1895912da256c0a38679293e09aca8e84912756508c6fb82b789ba064c1ed811f08d203f48a4426ba93e0c94158866712c205141358199187a1e8487b85c51c46259a135c3250ace) (ReplayFast.packedGroup 6 0x4d635f831f0cc6137c6d18135105a544c59241358e2217b46684105a8a614cc20240cf8cde45ec416878d0592033c00694e6819f050c4f34069953236bc54b405d856a19bc120832300ba43cc96a8e63105a20ac92b878d0f021c8c87782db24ce0a040e295430469017619182b50d4e19bc086866300761afc12084df1b4601748c7878d0e2243bca7380691aee0d3c72a87a50f4209c43c2872305b6499c14081c5046a175437384a5019e08549c089aa819f00945218143167901a6191805d0f1a539c341815d1e61017619182b50d4e19bc33187830f4620b48ac82db05ba0d3434385b10c52210c71d403b804a01a408285491a8600ec0678135021a36ec963814100ba061a0dcd1fb24ad017626f832306361afc35c871100ba06642b3852f071e46f202ec66f0646017423b4187821a36ec0a081871da62afa0c3cd43021a36ec963818706460ad412e81170f061e8c41691591689061e19184df0d7e1ae40c38a6d180e30040a1849b29ce14bc3c685670f464d1a0c3c66f0646137c2a8831b0f1a43bca73818714ce29a42438711062a17544d94187856a19bc225814302ba11dc0dc872b1ca905060868dbb046504d601d8105019e0c8c15a86b90d7e01a426f81410a9200940e5813505861dd48c790f70f024a1c3d190ef29ce1d9c41386731eea513c79b946b25d611641428c3a826b304c6028a6b02861ed43c987950e7e21540c381351e6d072e01d8105019e009435c86bf00d2137c6a185490d7a198c08382e50566072c0fe819903b6395429781290ac644dc2a541fd8cde0c8c15a84df0ace14bc8e7885110aa4bb43c2879922b216c40fe431b8d7e1ae43d1884f069e04d48e741cb864629b4603814329ce1e543c686ab0f46072a172c66f064635dc3438199105a20ac2b3878d21ee14bca7391cf14da050c60342b3820a00ec067810727cd07f615a884f10a21e343c282db1c760b72083c66f06460ad440282c3243a1dd43bf918f0f024a1c41b87a327ea45642d88e3a819f00ec35c86bf00d2137c0a08549020a033c159866f020e07f45e982af243a04842de8c8a83fb36ec248920706ea14bc19391932416213c8c785bd02423a445e24107820a00ec35c86bf00d2137c2a4831f0282033c15980250d7a4b1c0fe8123020d0ace65d8bd126163a440cc87750ace43dca1a41fd8cde350c19384cd1d6632ac15784871d2248743ba877d0b5e1b9c3b6856f264212b2083c549019e0c7c0a0833f060e3f3a067c10500d2152401d80251a8604346dd82b3258e0c9c3398107019e1b343e2884f10aa1c443cc86292861033e19380cf0a5e46f4313920a819f137c35f86b90ace033c0cc8814820f2f441f28a90819f137c35f86b90ace066402ec6231aed00ee2a48141020a01a4012831f020e00ec0868dbb063500ee0828141063e00940348549020e2ebc61286b90d7e137c613866b0cce350c35e83810ace06640fe803b0712205431186cc807700940a0831f00d204142a48107183a1ae435f84df184e1af46a18baf184a0e04172853b0a72159c0cc856300760d443d187a5231e4bb416392f703c616bc2c78ef5223100ee5d78c250cce309c6a1803b106e1aac31492f68077309c5d78c2514de350c3a0877f02d60b1c01d882d25ee087c582403b91d600ec1948241019e01745d786670dd90b960fe91d30ace066417287a3105a0d4431392f685cb199c8c787df0e220b0c32482e4870304140a0831f004a01a42a48107175e309460e86bf184e350c35e852f03fa474c267882d231e4a841c044cf984e19ac4498b04870314bc5d786670fbe1c44172c5090ba2308a0fec84f10a2463c3e792ed05860b1c97b864903c616bc2c78ef50726308425685b71836048460b41cb8c520d32083cd4303fa0c94172852f0396041c76b8a8118be050c2679476820f0c940e58551021a36ec08341cb9772297c2028bbe820f041c08b855f18aa05740e5410785624b1c1928a79113622645408a770cd6473c24381110232213c42888550f52463c3c687df0f320b042848c3d25d60e0408342e5864a1ae435f84df1a86159c0cc82e5021a36ec96389a10abe2a041c4866b08ee188c40a455f822e31340a194b485cb0c947ba8bb914be2efc0a191950cc619ac39b82e521ee4a1c3668db30ba626ca0fecc6115062f040fe814305624b9c3ba9287001a0c620fec10d1b7607f212ec2b5231e1e3416194e7021a050c6dd825c8a93050418f8e088a8f17b4a8644cf8f261e543b7885526ae142a1cac29f25d50e3e314920a87130d3c5c392f684bb349c08b8c0683b70c947ba834f0f461e8439c90f72326061e602919514d50596314921c82830504082806909be009418f86bf0d72076c0b2825d2006061c297896d1442285c26789b684bb009403481050282076c0b2825d04660e242978325232621543cc92eb241618a43e3438980d2137c18f86bf0d72061a12ec141020a0c7c012806903b6137c35f86b904ba14bc0c3c567072a04e40c394d31b5909761928389064a4b9c3ba918f21ee1e8c36892eb0c4a506a0b2c68109be12446fb8dbb021a047c07c84dd0a5e09741c786671dae287c2a3896b028605922a3c5f3026628221c7c325071326d44aa8405135909766fb8dbb023e0aec07c89b70d02137c9038dbb021a124435f86b925ce)))) (q (q (ReplayFast.packedGroup 6 0x414006811525ce1dd4943803b28ee069c0b28ace834f0414006811525ce1dd494382b1086e00ec0128cf51276065c62c921d033e2d3a0b2c105001a04549738775250e0ac4a3b877d0e7e1f74353803b0d7e45a40b4808919f604840b284291aae34ba0b2c105001a04549738775250e0ac4a3b87dd0076009435f81210bfe1afc35e83a9066e15ac2d783ff279e487208ac165020a00ec08a8025194a1a9400686bf024232242de87b902db198c8fb4165820a00ec08a8025194a1a94546800d0d7a326c98e8c8502ca171c6568b1b0cda1ee46c041658f72198c38691710fa20b1c47181e31b3504560128105001a04540d3816d09c6326454486a5034a072c60d866f055e4b940b291688397069c08a800d020a05b42718a89039632743368b170b720a7c96e41cb822a0034082803b034e05b42718903033e32120b6d31d151206940b641a7822a0414006831f26e231da0c6c38328d9045618f81151399060e2bb8f12822b2564082800d034a04540b6c16d06a24cd43d18641233105b69648629034a3cbc34541158d7e139c09089ce820b255401d8025063e00344d189ad135e26940a192ab0e7e1e9c3d589b6819f18a43ff405d82b20424014816c801b00340678025020a01741978a68820b033c00689aa80bb00ec06789af00ba1a0c18f928f134a04544db400d8d661afc18f802500761a0c086800d00ba033c082416d8d0238b40ab91d1018a06340b683c6820b06d4a138491098641648ee83b7020a0a540c14105836a509c5dd8bb90612297c5d881a5028640248198ff302ad033e006810d004a0c7c35f86b3019e041424884c3024241641db88751376060e2489071223a4e245bf818328b2055a09ac31d034e04d42864105863e033c08289e4834f175c66841358a663352082c31f004a033c08b8a9b090e00ec820805d05621a9c35e810503c604d42d7868b105a1f3c9358393015a15dc5509339153d04d62c78ef50b120e4c54f856f0cda192a082c31f019e045c01d904100ba178c55240cf826a045c01d86bf021a033ca13805d001a198c0d38e45105a04140ed8c4e820b1af4067805d0d4e009435f810d284e069c74581e3036204d43318e45105a045c79e81050286348433685df1679069e09a811700761afc08680cf284e017400681a703c61ba43bf918f106e1e8c0e581db0f56400a0edc03b12662cfc0cf8d29039b19b42dc86868397045c6278b0b038706948e141a78d7a033c0d381b18b8e3bd20d3c135022e043406786bf284e069c2f68b410b7234c20d3c6bf284e00ec2f68b410bda069c3d292ed0d0e19b469841a7a38617b40d28d2a833f171c0cf4187a0c242a4108907c826b043401d86bf026a137c6d18187159e138c55f4187821a1afc26f8da300ba0094192818709c61bd452181a70a662ae20d3c325239e482c42a8799043e4baa0c3c66b00ba0c9401d80cf056200343318a7b115e29140c392f70b5e16e40cf8ac8830f1a9c416882b0f1a1c4487b83170d9a174c565413580ba0ac43538663007600941208135030e22b456783250cd622ec7548d8321f214e42f1855702de20b441b878d0e22140c3cc83170386173c975827901aa1ff20c3c0250076017409a80cf001a045445c8a83030e1a2c8bd85af0cda2b4c0cfc6b30d7a52047a485771a05061e02e8025007604d408a88350f2e156c01d831f29b504d615888a711522b04563832511763aa46c185370aae067c0d3882d106e03c40a5878d0f3248cc18b952125d504562998ea8821f170c52241058d4e3cf474586ab1ad60a340f18741045209b40448d5a819f0434341803b0d7e033c26f8da326d9033e087810500ba0ac4353800d021a009435f86b312c6255c4ae80cf12c20454237857712a243d42e1882d26221f3c0f1926b072602b208ac4870b6e4ce44b440cf90ba1244261905923ba0edc4af90712712259c0678968821f0434006805d0d4e041408b8025021e069418f803b036a1a0c33186bf0d66045409a8577061e40d427f849120b223249688e2d20123e4c0a1808128ba270a09ac10d085a47745028dfd0bde28aa08acf2f232d043e35f86b310ee27d44de905923ba124426189f3076e41c49c489f9019e27ea082c05d0076009450c89650286155c51440698bda434a02ec0250d7e017408680691b4613b40878491020a130a087c6a513a904164e785bd21a617cc1d889d080d300940348bcb0d4a298401d8bcd00ba0c7c4e6866305ea4a32034c05d004a01a408b8a8b0d4a28f42df90d30bda2a3a067c5ef272901a618f89cd00ba2a2401d8c9b034a2c5c2df924b2385017608686bf09be368c01d805d082e2f2202ec4e3151a045c5e6400d80ba256435f831f00ba2734164810d007611444eb8da3034a137c00692d480bb19bc331803b004a0c7c35382b500ba01a4820810507924e9c8bd95430be620b441587cf0f02033c16f810f022e04545ed88d917ae121c93593230e9e0df419c8bde820b0c7c01d805d00d2410401282b50cde198c8bd9543105a20ac41a878d0f9e1e043cb82df019e043c08b811517ba2f6c46c8bd50286121c93587f929ce0c743a7837d0a6214d42ad832b039a068c90d40cf863e2a82034c03b004a0c7c02e86a70cde043435f8135274e17cc0828491019e01a2082c2c9199a332c54c81050361) (q (ReplayFast.packedGroup 6 0xc5e18b8e8e86370c6c0b0815f1f290c6e000815d1e8d0c6604192c4862f3cec0b1815d1e550c5604880008613090c7a542f5877217e477a41a7834e0802172c52709890b7624b84c285ab0e3476e42c5894e00fc1ce42b78d521984250849f0059069e0d38ae307ba073c2d294e285672bbc14d8b2e84db148436984990cf2151428884dc84d73814092858c84c3110c69e425d8cda384211ac1c5050208d2113ce01291201820fececb1d9e05c476441db8cce045c90f41cd8b961a6a0e5c4670839069e1f485a1005608220b2c0852271055e05e80c5090505468268f4d048a415a0a2d46d226d04d624c84dc826324a400040cfa1c6189c857406180660344030409781d2120a02ec825104500ee9878226804b3ba432d8da0801b003402e896b0076003402e8a27001a01744ee805d001a009450f8157028a050c0d2800d019e01760a2815700ba00ec18f86bf0d7204d404b813102a205944e986b9063e00ec02e8157028a1afc09a8097026205440b281a5028652d450b4165834a185408b81a5036a048c7c78117034a25d44ec8dd7139e13842dd89b9255105460a286b90d7e017409a895112b20adc4b64131804a258c35c86bf00ba04d40128a0d012e0514012803b00ba055c18f8117034a1ae435f8135036a048c7c7813102a213847cb86931f36286c2dd897e82a3045c0d28c871eea33e204bc025007601740a281570482286435c86bf026a275c4b28a0f0286121c08b86152936066c3ba877d0fba4a1c39f876d1aae142ca3b8d73095a1154213803d012e15043f48702828b055c02e800d0076009418f86bf0d721af40a28c7b19ae2a746708143026a33346eb949b022e121c3ba877d0fba1cfc3b68d571ae612b41ff80890726113c2d54145828a009418f89e6828b1afc18f800d00ba05140a88cd319ce1a940ab8667024233042d981651cfe180467441658bda33a20a8c6b90d7e0c7c02e8145026a27920a2c03b063e055c35c814502a227340b28dd7083105960a186152936154ca02877482a3128c006803b004a0c7c6408aa30286059470a81510fc1051618f8157139a4bd40a241839d0a21aa0abc31f134a017401d815712a904d609a8eae82af055c4b84181934e26bc27089aa82af0a7c0ab4135a8464eac09a819307b651b20abc9a3135e26c40d283510f4243dca2289b6826b19e424884ef034d043e0ac815700525162083c4ef02650176006803b004a01740878c0b180a041c2998c12820f003402e810f17a2041c0128c0502860c7c5f0803b1816069409a853d1be504d65e88be1064a304a087c03b001a009402e8107063e1af40878c8119b6050c09a900d19a6059470a87e122e21f44162886b03c606c465e4165a89a33b209ac31f001a01740878c81020e009466d81430076338433e8ced026a17cc664818323b904d618f8c810d4e199c6b58713107a1dbc3658d870bba33a2087c107004a003402e8a1f13ba050c01d8a27034a033ea5a8a3480bb19f435c8165030204d4083810f063e1afc35986b900ba033c086811728462792067c14513ca21d4a1193ab1d5e13c40c9805301fa44bc016405d821e041c0c0813500760c7c02e92e702861dd43be92870e7e51dca6d919480bb041c09a803b0d7e043408b9423141e1afc0869423026a041c08b810f0302050c33386a50d72508401d8025063e0694067811500ba27020c0c135020e043c01d831f0d7e1ae40c089cd0396043408b942313a5072e4eb86670d4a06942e28eaf024606d47cd80cf819e4a320d3d51d09b9067e13f94d52395060633e86b902c904d618f89a5007626bc08386b9026a19f40b2c4df15d504d616a897080bb01740da901120121a4c809411586461e2c21b410f804a0c7c4f3831f00761ae40128107036a508435e8a1912fe06942e292f31d5e09840918201065e1132083c02512c600ec4b286b9001a041c0879421116a067a087c00d12d61af44aa810f12c219f435f81832845043e08a810f0fee1f3c93583930e59043e087811589c22572087c5550a6609ac5494107801a25ac35c831f0cfa29c2082c66f243900360838105022a0ac4353800d0076009497387750fba4a1c087813502ca4cb490e863f032e050c8b48d670a1e175c6a441658b7a041a09ad2e70efe20dc09a410f820a003408a810700760594087932d159d0596082800d022a4b9c3bf8837020e04d627393d0820f041408a800d004a1afc0b28135020e0604090895c83034b9c8c787a30efa1cfc3d588db19f21afc0904107820a003408a813525ce1df439f8165004a041c46d8180820f00340828165026a4dc408a810725ce1dfc41b88a5155229dc0cf8abb039a290a0c0d37125ce463c3d18ab90f56349a09ac025063e05940828115001a1afc09a812113c104d69b892e70eea4a1c3ee82b10d4e45a46658a99028604d20b2c105022a0ac4006803b004a0c7c35f824102ca32fc66b8a9d123604840a18ccd090e069c61792e70c2a1dd43be87dd250e1cfc3b68d570a160c640b484ad08aa060419580cd18f1069e18f803b022a2474082800d033e337c33682b1063e48742dc8b2882cb00ec0828115001a0094973877f106e05940d3814319ea24ec0838c59033e34e40e68b46834f0414006811525ce1dfc41b803b155622bc0838a7b033e2b240e68a4482cb) (ReplayFast.packedGroup 6 0x29ac5b94a6d8cc61d6c3878b7114fe1d4453544cd899a4f5a535c4ad07263e1a534cbef09ce2f92533d4010e212996331871125761a8c68e49078be617d44838b8294c312a45b192bb14c106ee71f81ba94c708fc4774a6199aa43c45cd48bd8afe22f45bf47398e7227fa528c98512de260c1a489748d931b242728b6294971b5c29e4a458bda4f22521cfb31d82084c7d34a3d8bea17cc5bb4a178bda4eda4e2c0bd281d0ace4e282b28d7f1afc86948bd8182021405d80c3223e01ac45e4a05810a22f215bcb7f056d22f606b808111791afe21b817c87e30fc435f49f3810a020405d8e80917b001434888bc8d7f1afc35e80b3185519463288af104e52756059806d04e5274e50f8409141127460aa91d109b9272e5248b3b01222bba4e2c29f13891bb686986ed0ea51e1630084090f09271614b8b80937704348ee4115834a045242dc85b100a257a108d08f20ce51fc10892e3216126e62fa85f315c925762fa940692b317b44a2c6010f15249e0d3892700dd24ee05d806e85c30b44170856c868700b41a180f909b9111e1fe83bd090100469ae804b0022027c22380bf267d24ce1418281210924a60988fa0924f518c17c4923886e4c24517491fa57635a448ec66d145d1bb6336866f0dd9246e869891989ce28a2483c4e7171d240e518860314692026404896a91f74d7c22748f591ea180c97f48f5a5b634d2401c6a1100523c62fa8b9a91df55241374809944e06944f7453d8d5214f237ac6a10de9194e33888088c23194c32f861091d7135c17e48e3846e025a452c8a509b9236e4df81f91409225e44b908a91a305bc0b8840111a2141a45dccfd117318640de487fa1ba21fc85142558122095245ac32d12d90c5e18b8eaa915f07e44b348ad9f123f82453ceb904223aea452c0c52401228625e86bb0b19226e4c384e713011c0e22e8482862f0c5c10987029133149c88848979dca0f34843487f8bba43a243bc157068921d622e8096819f033c8704871845a1e2a433c5c51ef921768a893148e9b1d34591455f96fe157a399c7330d0d212e33589b6908f17cc6234843a8ee3b1c97348398ade4c7a075c39301d520be61b84e7188520a652c8117172d209e0428825810239e2411c58d0cb6130240bc3970859203ea198752900b17cc591855b0aaa18c4a6a827f02ea485a16ed237076255140f782dc8ff3021404082748fef1b84771460f8ae2183c9a547f38bda4faa3f6c6830b991f863708c2d04ed1f7e35193988fab17b43a947cd8f9a27243e685d50cde27b4343882b106e43dc3cc8a33268250c431293088f9b17543e685ed2612272a3e8d30918ad1f362ea87c78d4617b43ad47bd9356138c4d747b98cc61ed62f68bf68f5715dc46440698d4601a23d4c6a30eb51e9e3008b228f4b4e144aa45418aee150231fc66729c909b6279826c86bf032c1af425d8bda0972191c5cb064512562bc863e874312541d047a18cce39123c5c6a31cdd104e02b923a806b00d420947858bda4c0a3c1c17b294d02be2f680ae88f30a3423c441182ea10423bcc0d52a45146e354851a81a7034c9ad474f80fe5332353c6a71d1514e64f284e513c10bce00f809d00a64d72093c2f3083a031409385388e73139450b472ba5e2434a392c6031032213c6ec862c8e33083caa047138b7e25c2381cf771e5a3bc480246f58d4650cc2718d488ddb318c2718c508dcf1a843518c6e8ac7158c13746e5822e3a1a368c2af10c91b36185820102b51b2e06c82728d931b245c185ef17091b262f885f719dd1a6e2fe8a508ca303749ba454d8922148c28b851d0a62153467b464b8246000231fc3a32a9518e606d824c8c6717cc5f94623893a16aa288c3a50a2117fe9b28b748bc717b42f98d168bbf1a843518d4e8bab16fc2ef85d48acf0dc46f185668bbf0f042de89788b7300ac2dc45d78b16163c32d916a8b3317ec2cc45d58b62260a16ac58305a916e6014801f237617ec2dc45d386a6211a288c577076e14422e8c5ab023d173e20580128b6f110427685230b6e13722e1cf990be24c6a2dcc0d70b5e0e7c5bf85868b6f0654a0945ab8d0252422d2c967034a288a2b1d37504e5157e838911c8aaf1a0424885348a8719742a145498402221c2c74543a82216222a0c579028914f629086c08a77241c0ec4539a4ea1194179c4930a460bca29bc49109da130229ac6610d6212fa298c6a909261982205d1ff0815144624b945c8a17003413a450989ca269a281c6e91bca4baa27fc62924b113ee14694aa89e3180c59144cf8c52188c97e44cd8a5e1282256c4eb240d128629384911b7613ac525449f9ec642fc21390ba853308b430080b526860a620ddc1bb04dd126e157854288cf119c4ae447781b60292233c117134d11462fe9352889b0cc441c444b89c6434a21bc66d0ea510b635186a11a0110661db91270985105e2bf8660880b0b4408f812301fe466a1f4d3250b7a382c59143e59f5e3af41098fa287b719bca55439d8a4636e21c7c50102950e3630089b2820b0abc082438191de38321bec52702410dd625d8124869f149c2b1434d8bda180431543398cda19bc5874337856a0ac45dd432b9cba3712161cdcd0586191432493048653172c1d684fb0d2a1ad435b8dd48647193c32884fb1b190c76a2584b51b29073e2bd81cf0b11))) (q (ReplayFast.packedGroup 6 0x17b4423419d833a061c2ea82df1776304422542df822e4de40b686a318c906760c387cd0baa1a0c53f8a7514f628ec2f684e30d160fa4945882d10660c7c2fd828d0f3a1bc40ce834d036229f20c3c0910baa198c337868725da061c31994330e19061e2ea866f0d0e20b48c7832b29660b7c19585d50cde1a1c416918f29664bb433181872752291a0c3c32b0baa19bc343882d231e52cc3e681870dae4bb41578663278a0ce452c831f0bf614f48398ac2867317543d441878baa19bc04881870c66203a0c3c5d50cde1a1c416918f065652cc0c382df8bda17cc5594187865617543378687105a463ca5988330de21d54157818714822acc9e287cb14a62ac42fd81b1154e4d343018ab6830f0cac2ea866f0d0e20b48c794b3055e20ac3c082df106a1e5c41986f125da1f341a3866327522b2c4588186865726cc2f685d50cde30443a941a3987e17cc3e8418789c62012048c091075a0fec2ea818709be37440d1832b015a15bc4e189c7137e1e144e4432b830e175404883ad03460fec26f8dd127c62e4421b89c6834719bc0d18091075a061c26f8dd10baa1a1c416918f06720cac3378687105a463c9de8b91173e1d4a19cc66f075a137c6e885d51366300c3ea41a3830e137c04883ad07f6175419c8687105a20cc37883db08ee463c1d685d503460cae056865b2745061e04883ad07f61754341832b0bf602b42c7865b0caa193ca658419030e0a3434588330de215542f686308aab281c27dc5f30c6101a603489b2883302441d683fb0baa1a2c41688330de20f6c20c8477961218fc58844198baa02441d683fb0d1620cc37883db14da2e2c4c243db95f626cc3d38b008657175404883ad07d219bc342882d03462e441fd868315262a5c20c83db065510666e88b9f21a50cae185820d0656507a1fdc5c70fa50fa65c886630d1620b41f483fb152e2dc431f8b6a87f72d6c3ef89b287d32b743ef8b1087b70a34337868510661bc45c88630830f0cac185818686570fec185917c8347463c3378b910cc62a1c7488753021a1a943518a8c833f038413b41139b4a0b444114091822602442fd84190f9a1754195819f105e0c7c34186630be60f6c273842d03450f6e2f9930918d1068e3878dc50ea20f6a0cfc32b09be067c20c81a314de17543378687105a463c3318e91021a36f4533432b812217ec3e6831f0d064d3c1db88ef29ba0e4c20c847b0226175434588330e960cac1f48c3709f617b462343e98656175434588330e9602442fd87cd063e1a0c9a783b711de53741c9841908f6067c089847707d213ee1ea928b043a085c822447788ee17b467744778baa1a2c416918f270220cc3a586830bf64d3c1c9847b07aa001c10e821320f6422c54d906e86571754345882d0f3a02442fd87cd063e0cac08943e9885a4d9a0cfc1130f9a024418f8419033e2ed45dd8bb321ea139c416879d0bf61754195c6830be60f6c945419f8832044c3e68091063e17543378687105a1e741958a690bf6175434185f3033d0f6e146819c865702442fd8683269e0e4c33781a307a62f920d1c0910cde044c3e685f30d0617ec2ea8687105a1e7418f819f89f6067613b826f01121b84a6e843128161a42089c091033e0cac12084190f9a0d1c2ea83db09ce1a2c0898833106a2c244628a3b11861bc43cb85f30ab615545918631033a068c22c93b087b710b459985f31511044e2ea866f0d0e20cc3788113051a2ce431841138baa19bc34388350f2e20cc378882d231e067c20c847b01220cac2fd87cd063e09dc04486e116720f6c52088c70c6218ac748811326ce156c06a94d504fe36240ce841287b717543378687105a1e748c792ed0cc63a4431f9073021a2a341c98430865710642ea8b0d166e19bc343882d0c7e2d420cfc419012209043e683470baa4a5457f88bf11822be451c8af315f61a2c33788350f2e156c0ce81a30d1620d43cb85f32516067c1f4409188322a54195828d0baa198c04884e7085a0f6ca218c3687b7139c21689070eb5024620c847b11362a541958477051a17541ed8a9116de310c53d81e901223d32548c4df0cde1a1c416918f277a4fec54f43db95220f6c5dd4a958baa10645c8847b15322a5254dc4b706d10cae44d84190baa2a6c5c8832b152a2a7454fca9f09ce10b43ad8b68953f2dbc33792030eb604343528dbd17392a7620c847b052e07a482b4a9588f63a64869432b88f617543318a9506560a5c5ae84e716c12a6e20c847b0baa2e4454cc4df0d06434c1858e74952f07a46b74a958baa2a4e5af8a70952317cc5f74a8d873a2d22544d0d30eb62c342738b069137175420c889a950f3044544489b93721a0c1858a87113610b43ad8b06950f26e45434a8995b6491457d4a8788f639d48694a83823e36ea266c5fb04ed106629381210832137c341830b0a4e1f3436b84cd063e372c32b815b110e12f2266c4190f9a1b5c26f85d5099a29ae0938dbc899b2e446a18a6b09992a0698489888833149c09085270f9a29dc18f85fb1132292ca3786570caa004c20c80ad235201c44778d3d0c1a5374005827694ef2e442ea872a94e3304486941278326049a537c5ed0be633bc2738d1094db17b42f98a06899b29b433187110eb6213c2668c4a94db1d6c6234a6b9a8629b4331875b0e1e39fc3a886031506) (q (ReplayFast.packedGroup 6 0x158a2b3c6a90a4a11422adc1b50ab6159a29ec6810a7916de331868b105a463c3e7871116c62d7c2e193868b670aec97445ab89d612b48d1834e8b4313ac09940a5814a267218ac5b30e75029650481230466029418a896a869b1a1441986f1069915d62fa8e4b28190a76304829c8ad316cc29c45678c32199447a8e168ab7199433387a517b10ed6332866717d50e8e1d183b520e10dbe16b836e8aab23ec23d453b8cf614ec17b4131800204c41258fbe8a7b0aeca4743a183260e821bbc6b50d7a0dda29cc6a11a1d14c6042808104e50d161a283708a23193436044b38ec608d21d3c3a7096514263ad8c5689670c7c36b910509ed07860f0949888ef14048af444b8d421c32202c50913550eae014862286470c8c194435d8d5245741ae801308d24a0c35686b1032a132c2b686b318ce0d5c2b380d70cb2136c326834505fa00648f4837f07c223842d085cc865712442db424d8be62002025c04b0809067615c878e806b0f3c01a41878a4638f46de416da9fe0c02056c4e5034502467228bc680eb4bc4388404f8d06024403a81dd02da013c2bb92d1015a0e942fd89f320e206c482387ab001a1f84a2f404f83ba15dc0b680ad0bf606c400693fd2932013c420416d83ba061c19580750baa02440ee8187172229dc26f819d1a860a9c248853d110636ec086930902da23a20cec6a910de124c6e883ab0a21061e0ee83c100ea17545c8824d17220674345882d10661f3c378818714c110ae2f98b94883304dc3e443db8046451a17cc66b0ea50936a1d85390e722fc4a1e41e18096298a0eec3db049a077404885d50cc6078417c8dab0aea04346a1816d0e2220b49f942f989be1754441842b0d62148c1a78d431b520434984891b08310786048868103ba12441ed824d09be01d434185d50bc619b4343882b21ee29bc1d688a10cba15ec104830f03c20be2126c3db00ea17540ee824d0d061b64345882d14ca1a2c41986f10bd62e442f1800d2a3e112c1a68d1c889717b468884851a1509361ed80750baa1a2c41a87970be6112ca6d824d123d112e350891e87b70774293812107b6077220cc16d17d10f6e2258090849b1a8c2ad8d4883c30c840f041dd8baa29b40ee86bf0c76191435189b3263248720eec5ff1a861d4c335866d15a6303c1ed8d32833b434c31d8685105a35a453288172865044e32d86550c1501d6089828d00ea06741d6841909be17540ee85fb015a0a8c32d857b098209346f041dd9722077440c86308227067403a83ad07f61754089882d086f1a1c97b891c883301d40ce85d5075a1a2c416811314ee077e2fd80ad054615ec6f0824d1b55044e03a819d075a07742fd831f022609ba0eed2f10cc60d520cec075078207740ce86f50baa077a0cec1dd068e17543458833106a1bc43cb872b0c6630640ce93772582216442d43e98c122b5a1aacb910e2107862f185ed0be6388c68e41dd80ea0df40ee83c100e907762ea81dd0bf60c7c5258d4303bf29b449141dda5e22e442ea83e9086e28ba089c0ad0af608fa03ac11303ba0a8c34185fb269e34f418f809100ea0d54089828d0baa50ec39c85ed28110776089835509be024434181dd03be220c8f18a6b03c10d3e24883a50b5607f20f0c6810922475c11b9413026e0d3c2bb81e1078622841db802c869f17341e383a50bad07f61db83a50abd077e0ee81130a4e1b5c1aa84df1c9a2c9c11b834f1c3615b2089c1df06aa137c048868308ee17ec18f826f04ee106477a808518d6044c2bb867f23e64b441d28d3d20e202fc9528531083e07f223bc1df06aa137c048868308ee220c24884b30a7b15dc2aa88a08967124421585cd0d76175c2c4948b076e16ac45e44778122077c6dd8df7095a112c08f80210aa9077e0ee85fb063e09dc1aa85d50d064db4a1d87390dae17b4a3a8da5269d07761aa86c90baa4c2439c40758bf64d3c151807504ea07742e681de833b18cc0ce8c1886ab11dc04885690aee29dc15180ad1a7a01d429e81dd8bf60c7c13a80850aee02b433f92d1074a41c46f093370a6251bc8ff81dd09660d5229eca770bf60c7c2b48577015a11dc1518d3d0a7a09d2135d44b04d515a623b868314ee17ec18f82a3269e173469e81df04e9155644383b7074a19fc2bb90710a624ed41a5851123c6078223bc09108ee15dc53b85fb063e09bc13b80ad1d2a31ac69e804f1b4a02fc29e83a527ba41c495281fd975a232400385db00262e9c94981fd1d3914f69fe823e824f049c1ce44c78ad2131c2b641e185720782243c3c3005911de3418a77083317ec18f841904dd10ae2488da3291a10aa225cdbb1bee1244275842b8326174220cc5cd290208fa1aac35506d20be21f4d2f7261220b45b18b5f147a26e48c7949b28ca254a19cc5ed0be6324a195c3ad07f5068e08b819d9d124a8c34241878c86434a048c0910baa061c0ce81a30dce0b7c3e685d506720f6c5798bb5136617541ed832b16b652945e0432b863e17ec5258bb9090e1024195880d17790cae2fd8577036202b41958bb287b7045c0b643398dce0b7c2ea866314fe297c53a8a3b06722934386875303d24e4219cc7cd063e17ec5258a79090e102419c880d14f90ce62fd8577036202b4539832b87261394215419d830e0b7c04885d50d06067462986a30dda434c1e08c3885bf) (ReplayFast.packedGroup 6 0x54c483d441ba3723b8a209d06b06be41b21dfce0d01962b7a1d9c4db20fd0bd677180671c1a3b6477093271ea500f6091907b05ea11ec1d983bf20f20f2483b837b0946110421f8f53007a109c1cc87270e023834205c3e31dc50efe17a80c908b612021d9c2f50192213217ac0c905ea117475191fc85eb03241ef87028497048c08f80ff0979071e275812283370324039415f89b63fd2064c0c920f5051e0b18a8524ad037644390768193032484180e920da038c77180dd1ea6057c0a38e2b017e21120afc0c92106038c77180e7205603747a980e920da02fc05d8e3503360f240e5907d02be3ec40e39077079e211484041c7897644641c1828900a6169c2d182f50992071a0e5c3cd07a241dc14490808337066c064908301c603a41c5824b0716032484184750395066e0718ee301ba3d4c074907903360f841eb8ed91c1e41da0cdd0790df21c14064908301c63b8c06e8f5301d241b44bc8e2b0512066c83b424ba4e23b644bc415f8df21c140b1924719b20d7c1df90428193057c83e80c90477132c83f419b852e32da064c0e920da09fc0718ee300ae03747a9803100f2039c81580c908b205d499d870b0e0a1d0c209819b1f62058c66c82930351066e073902b02ea03747a9807901c63b8c22c80c901d241b413f815f20fa08ec83b8057076602ec71a805109a63fd426484d124b60754076802d071641e465a82412375057e11d907701d241b413f80e31dc6015c06e8f53006201e4073902b01920f3409686f702be41fc22c81750e15057e06480e901c603747a980e7205608ec83b8ee300620f34096819b0df21c14836824b202a057c1af8093077f41ac1208d6484971bdc074906d04fe038c771805701ba3d4c03c80e72056032412587790e1641d40b88ff502023892150c51523a1092e05e80bb08ae41e4896851508e2455a0e3d44b1b29066e37f86eb0df21c1494b906d04fe3b8c02b917d2086491c3b081c704963ec4213815f054241e480a819b01f6380c91f845920fd0ece03c8ee3006245f4209423b81d241b413f80e31dc603747a9803100f2039c81580c9017e02ec71a83d70706453c11d84cb09a6132483f8ff508b205d4209925b22fa03b40ea8dee84770f5c05f8383229e03a4836827f01c63b8c06e8f53006201e4073902b1c6a08ec26d8ff50766115c83c8433221e151423d43b382e20e0c06480bb0826496c8be80ed09b237ba11dc0e31dc6039c815907d01d241b413f805701ba3d4c03c80c9017a41fc2a9845902ea20fc11d815f0a02274480a4207839e081a1d4ca0f034a258215bc5d72902172c9fe428f83da07bc15b425d88ce27d204dc5fb0a92520402d8ef52a2e1b2c04d846f26361a8c00686c10412110c13a82290c3218c42f680b5037a1d740a7870e84b706f4a6c869081371b2c09190470ade545c2fd8ef50a92520402d809b063e1b04104844304ea08a412e814f130a494c12d425d917617047d68ec504263ef204dc5fb00b6125477a9517078e003470e809a84b717b43c541c98ae2256209fc23308de097498d409b8d82110c13b405b8caa17ec02d90470b0e0ea404d843d0dc2072204dc6b30136252c188827281370ecc009840b246a056a02dc6b10d52016c09f858504b6026a09fc05b266e1acc32c86550c9a195c2fd828f07521f8409f827723fe0ece21981c8827f10f40e4405b8caa4b4c35985fb00b609d46f582cd087a30b40e4405b8d621aa42c2805b013745742b5405b8b0a1aa42128241264e016c04d91e10c3a4454009860729e21764306861323420efc1bd83b3027e16b43e185dd0965026e04d865525a6106a02dc65525a6026c120805b083510a6468853e883701ac0e4405ba64e478430e801329e217642ed853f0c1a46840b780d50c2e0efc2ee845700b616b2161c66505850b7629582dc851f163435786608457145420d41e78e1210a422a807f019a33643df81a903ce08ac14791088217196c32e810a826304c44944847803a2b9a41ac07d14a920be5bf954a8f0714143c148238c6208cc80185c30baa4f0240bc6772795203e2fa940c901b1aac9c787528d9f19dc36748058b6a0a5c0fc952527790cf6196833c849f0a4c12748038b7e54da400c5d526110db62f685d52811093e0f4824f06da51923fec01912751f7e3cc877f0f2a210a3eac1ef03da00b2327c3050cf60c3a17dc6a1200636fa0b6c64f0cba05b417d47d38ce2200a3e8c0d926e9085610a89ca8f8b1ad497947a99efe01c23bbc6b90d6a0a9c3bb919f04e91e9e2e29046822b25fc4ba8115028625423d2c5d505f11e7614f85028c5717b4315478f8baa1a1a3c2c97d09c6260226cc4d909aa07523b1c297053e263a3adca29144646d44f4473b915e255a02fc07300be037ca6f472b8166067c03946ed8d6a1a3c2c746d98bf2440208ac97312ee25d44a8811513011b2e1d8951683bb48dc0ee46c9a2c61afe35b8e488d0b17543e24631a0061824237405b80b618c227bc5d7092e13da089c64f022519fe30c86168c67182c1cf4631838a0a043fe431b8636403c18d8e4f1f01188e2fd949886e317cc2b4436f86de0dc220cc65b0caa15e420c426384c64d7220cc68120e21064016460b841214f22f1c5fb03de0edc9a745d78bf615ec0f6858c892f196c96884968ba3064c8a945638d96))))) (q (q (q (ReplayFast.packedGroup 6 0x25483c803d1f62141469f841a812700240018175007a3ec42a9841b006604b494c9278801300f47d881631bce3d4a001c09520f200f47d8907f0476000c22b907b210600240498ee3006604b437b91fb09b60e02049d07f047641ec1f191b920ee136c021c03d1f6241f4253809520f23fd407786e101263d4a004d07d01920f240e58ee3237241dc1e590812a1649c2001d07b0012420c11d907d0006072c771907f012a41e40f38f5309b6046a001c0092106000c83a8173047641f483f809520f201fc01e8fb101920334771803301a204b402186f90dfa09f414387050e3a41b40b280a9031e3d4c80a825920f60574203882120ed03360049083000641d411d907d20fe025483c803d1f62032406680d501ba0a1c0b2818f202a03c40ae907b237241dc1bd883b058a1c9c38f40d5a0fe01640af40cd819a035483d8f530e5e41b206ed07f0012420c236800320ea05cc11d907d012a41e403f803d1f62032499d870b0e0a1d0c0548f53010203740ae9015031e031a06ec173012a41e403f870b0e86497c3d8883f024a1544836907b08c20fbc0a39076815305cc01e8fb102c641ec66c81250352090483683471c510026001907502e6025483c807f007a3ec4145800920ee02a47a98039019a41ec06e841b0087015c02140dd807a3ec40548f53019a000c83a828b02e641fc04a907900fe0374771805724be207c0af40dd8792002406e40a9801210fc83b4043a39204b2004c00320ea0a2c0b9823b20fa025483c807f007a3ec425380371dc6010c02c80091fea024c7a981e70152109463540a9812a41e41bd803d1f6200fc1cc87ad0f661e6c054840f023a14040ae814ba3a24052049c42711ed010e04a907900fe08ec83e800320ea05cc14580371dc600f47d8804303ce3d4c06684272a664cea021c09520f201fc11d907d000641d40b9828b006e3b8c1c98093019a035483d8f5320da010c8d9826707c61a242c74147812a41e41bd803d058a3ec2049c09520f201fc0b9828b006e3b8c1bd803d1f62129c01f925f0f620e64212842718d63d4a01bc057079a03448e48036800708ec83e907f012a41e401e8fb10192065483d845f233e41ac0499077007e129c1bd80031dc6015c1e680d1006e1bdc37c92970f361c541cc84271ea602044c69083106a10540b781710a0240548e88ff4800700f47d8823b20fa024c83b84a720fe025483c80c90006420c931898d1ea6020c21388f701e24052001c03d1f62024c83b803f20fe0654064907b08be467c8358199012a41e41428003149e020c04090151d4e3d4c42b84270fc9000e04a907920d6177483b80c920da051c1fc861d208637a43b282470ee6000a0a3d06d0c4e4202049d07b083641fc0ca80c920f6117c8cf906b047641f404a907900fe00f47d880d10126072c84184db050a51547fa409381a200f47d8803320fe0654064907b08be467c835812d0df21c146f38f5302c6024c1af8241164e41b204ac14b047602548158175038e3d4c01e8fb120f6116c066814b01920f7c26980ff1fea1c8c0a387050aa20ecc23e41e787921b8204ac14b019202547a9907b08b610d42b08480812b052c04a83f720f5025601e8fb1019202540b0901508c60c6204acee3019641ec01e8fb1077241dc01f814b0ff6132c212907f082602520e3cee720f5052e83d814b1dce3d4a0a5d07d007a3ec401c814b205603340b183bf20f641fc0e390150a2a443c83b84a705423fd48f6855123dd071e0a5902b007a3ec40b1907b20fa03c40b783850e3620ec0e390770e8a443c915838e82970ffc0cd822b20fe3b8c83e814b1bb640520a5c38b019600f47d88161080e052c0f39076833741ec1f1819a877f0ffc115803d1f6200e483e80c9019a05d40b1855311fe41ec21283e32a6908ae77180cb20f241ec83e8ee30192116c1158481007a3ec40198425086a10cc7a99077079a018c1df86f702c247ec80a94c5188a3fd2177c4a713e908ae77180c904560f5c177422b8aa241f401e8fb1006641dc1e684a729dd052e043803d1f6200e470683bf084a457c115850102964052209c70724a203fe01e8fb109a603fa1dcd3db20f5079e1e480c905de41ea0bdc03d1f6203240bf92550e460c6438292312055052e01e8fb102c203c437b86f901721c140a5803d1f620584064817b02f241fc83a846521f6387c209411b9fea005e0b8803d1f6203bc02c8163019a00e403f80c91c6238cc92b81470e4649448a585510e0a47ac3a39231023a046c2128427094641dc02483ef07723bcc1bc907f03ce005a1c0d2571fe9071e01e8fb102ba03c483e81c710763b8c1c09076876700f47d88425086a48c47a94385807a3ec4078816f0e62052c280915c87030e1402483ef2491071e83d81c729820eca0e3c16f007a3ec40788ff5038e3b8c068881f080e1cc483b814b0a02443a0e3c03d1fea3ec407891b920ee20ec4668716824b035421040ffa98a3fd2076c505227500f6076803d095a048a01bc037025903b607681c720f6049425a8ee907ae1174064847e81db03b421f8f5281db03e47fa80fb202a0e0c07683c907ba0e0477140ed81f23fd407d901502ee03fc07e80ed038e41f401e85511c6a4a44928914b0e8e1bf46c9902b229a3b8c70683d120f6420422e9148838f071c01e443f8192) (ReplayFast.packedGroup 6 0xd4c7498d54806b002418540178baa28b42da8986801313d416586b70cf2002400b81351af22f3c00482cb0d6e005c24c85170cf213d409a8d790316040428d83bb077a1ad48aa82e71b6e2dfc20e8099018d005e00482cb0d721ad433c86d509ea455400b8321006a1374a699137093a16242c38037075e0c148e28300806b00f426b82cb0d721ab435a86d50cf213d48aa82ed026e0b9c330857b006a021400c80bb104a01ac15281f1140900d62bd84f522aa005c16586b50782350c8ae83bb293e19e419486b70d5a1b545bf839f0dda078ca5087d51c0a01342ad82a7089e0d545c880490f4607dc01a8cff2485005e16586d509ea4554182803f05961b5400b84f50d6a0ef41e080090776527c33c832922aa1adc2ad81b50246010c89b82ed0eb640dc1f1911900921bb415382631c6d010e00483c109ea0b2c35a86d5293e152c81b875a807f0b2c36a801709ea1ad41e08009293e19e419491550d720cfc17582e90ab6048c26e9137093a161c01b83dd054e012201ec2cb0daa13d41829154806f209c2cc401785961b546a183c1293e19e419480370cf20ca40a7800909ea455416586d5067e0bac71384dd226e12742cc8016806f186467f81b5024640e43188f90806b28fc57b81db1649002600481e30782527c33c832905961b5401a8051008e07bc153855b142e4bc4386883d0eae1d2452887630092018c0f986a7044a16d44d8403589ea455433c82cb0daa1ad435686b90776135400480350d6e092c16586d509ea4554004803f0d6a19e435686b90776135401a85870cba13640f184db0a5e0f04a4f83290d6e00f4a099495051e042c09e91ef0ab600dc978844f0112015c0318061136226cc02189b680c7276c4ec89cd0b6a0a7c95a40618dd21a9c3be80610bda3c32030c7970e7e059c2ac896480af33fc4b8895112fa16a44ba4049843211bc98d9003008716d42f68538807f0b2c356800909b207c201ec0c1031e042c016403783e208fc4ea865107f900d61d785830cc250441828033904e41c2004c4d509b614bc1e083bd09ea455416586b90d6e1ad433c83290daa527c2c780091852166c1ee865d0066455c9418d3d0eee08241808691022900cea6b813d25e20c142ad803303762e4489f8355107a1e8c3a48a510ec60d44a6d8f0d0b4a180c3e94033a61a0c0200bc96f1c2625da004c57b1851000e001800920ee0f5c83d400980060f2401e8fb103363b8c019907b07c2002437c82f4801300f47d8800920fa129c0cd8ee3012a41e41bd800300660f2483d83e1210200d482180c90e2a0e64212842726ea3d4a004c00307be41ea001c19b1dc6000c81580c9001241dc00b83cd006e41f200bc0032056032400b8037a0f611741994017801241dc01e8fb120fa36a41774009a0f6032422e847f019200dc7a9845d012a41e400b82892106115c01e8fb1084a10e40048ff509b6135c83f8517090615440a580f102c21e0a004c0c9006e3d4c22e803f001241fa01fc19b1dc6032c01e8fb1006605fc0bd9255202a1c8c0b0952e802f066c77180032056025483c803d1f620324840907b08ba005c7fa80371ea600fc1e8907d09961fec83f842502fe03fc0bd8723202a48ac076403f807a3ec4077819b1dc6383437b91fb025e09c4a9682c9202a4b3483a4037887a386200bc45d2102035c001902b019203d2004c0030d8640aa001d07b006e0f7c01b800920ee000c04a9079007a3ec400b8f53084e104c9184017806e005c04a9079000611540ba807f09a603fc7fa914b00b21efc06887f6806f41f40049077012a41e401e8fb1000600fc80a805700fe11540ba8017006e3b8c02180b90091015e04a907900fe002483b800308aa05d400b8037081501260049077000641f401e8fb1094e154c02487d900ae0f242744057a0fa025483c8003001241dc22a837b019210443f591d5081e11743b94049812a41e400187e9082100fe078815d0a0a20ec91e8e00802f02ac00480171fea0124771803f09a63b8c83b8003007a3ec483e8553094e0f344fb82e513e900fe01e8fb1001241dc01f80030792018c37e872107be41f42a98df880930f8c00b8ff5007a3ec402480f1188a4052024c0171fea01248368689208602c4055800920ee000c0ba809520f200f47d880c900ae41ac1438285038241d4841874f1212118438e80830102154479681aa80af005c7fa804920da021402b9083051641d40c888ec80af025483c800308aa00f47d8814d08c2062c2a8901502ba1e0a024c0c904fa09e413f907520d6420c0428908802f025483c803d1f62495c0248ee3002e28dc7a94049a2961bf49288747015600f47d8800920ee00fc00181750192018c03083c908ba120c2a880cd035d00260018175007a3ec400480571fea495c928914b0e8e1bf402480ab03520d1c8dc8ee301520182024c00300ae3fd401e8fb101de01241e4809520f211540ba807f1be2496c068906d12963b8a02bd1b900ae40540418092817314048e840579dc6034401e8fb100ae002404a9079000611540ba807f0a0a089c700923301721efc3a181a9019b0d1c054c29115e241b2024c0a9202a020c0248093831603243b84049807a3ec47fa80491dc600cc068806303721bda024c09320fa0fac04a90790192012408d8f53087a0cd423d40a98006)) (q (ReplayFast.packedGroup 6 0x1b541db83a528ba0c1206ac10700bd034614f88de80bf034402f8405030226d406a80e080bf00244b8805f135217cc4db86a1256226d2068c05f1352037c4d385f32a1226dc06885691361034606e805f01be03444b89509136e1a8402185fb1366262c301857481c3038415e89b081c3017c4d485f32a1214e44db40df8012034206ec0d101ab03742e0897081a326d438989b7136a19ac02f89a90be61a846b4405f80be002406a405f81aa034426f9509136e0604294949f0da616bc2e289b112e2017c30480df0cfe1b6206fc9b70d4200342ba898a81bb269c004c5cb001103464db89b30bda0354a8486a112aa03444d7928d134a26dc30185ed0d42268c8db8e7f134216bc7bc40d1936e26cc30185f90d4214a4279949f0b5e171430c89711d4215d4068934481ab10944d589b70d4226d433580b9134e031c992882d0a8e26ca068c00d1315033e1918869020e527c4d485af0b8a17cc4d889a30ca60cb42d589a08193175460889a9135e17cc33180c91cfd03364d485f306fa269c4db85bd261103264d485f30192269c2de84e714e103261e0838d1361031e26f8133080902e64d480b9264626c433680c7069a26ca063d323136219b405c8687106e1e6426f893f0f7a14a423989b7259e14bc6d3856512e226940cc91c2817316f42d889a7264626c205ac117058502c618582e3269102ae4e98a308153014457440a3a8e6162204cc671278d02560618620812717dc386406b941253ac4b540678d0251ea002ce390c6a0012032c6650cce2eda031c2330c9501862f6922080bb07e400140579f563eec1098ec280ab133c1c4404d8cda1ccc2ca403d8baa00f2024c52926890116100872a80871cb49798055108100fe1ec872c807b1a1497b88370f322b8201ac66700c900c61498327278d00be1e690552232415a00bc5ed0bea2e8a00ac819101d00162f8822d056a0cf2000c017000a00041e482c90a7a056c0018035008600542dc8045007e00f47aa8eb10dba00c4914802d0dee00bc033403f802a005c00180090782175451685930002086c01f4045802e14f40028035002a16e43ea8d64807b005c00083c1002a17540048003145a164c01e803f9e060ef430f403d802a005c001800907821754516859305920f2401e8619213900c634081d300610056021801700060b2400083c91e0200fc00a8f65007a426a021c00102b6005c00280350a7a1a040268b7f0b3246ec0f89071006323ac0ea4015807e000478080170782001401a800305920f240e8933d0c663d9485e80311c0e4cc470786f70df242ac86092290e2a09ec0fd8015073610949b2403f807e00040ad8681000a010c26b81d4808700d400b853d0782001402181ef08321662021c017078200d431990bd007e000476c800503e208dc028861f1b563f6486588f5094e134c864403f802e000c0008f01042e0f0400280350a7a1a0400494a905fa166415c819d03e21aec028812110463f6201ec7ef1c0d00d604280d7010e00d493f888a806b030c1e0861e802f0f0457180058b36013c0048005006a163c35d8121168619945ab83c1145a18042b8801715de346c4388b20806b00242cd804f000a2d5c351801715de2cec1c983ad1686199480d8a48800b0f042cd804f0002002400286a90932017430c81bd041a1a040ec40058b36013c004805d0002001430c803c800b166c027800927ca28b400b80050002475c11b861f037a185c10680c716a61b8c34080e50d6a1aec0ec8121098e0ed42da8034807b00f401f8f09043a41a201fc223043e3b7a01ed0b31dee088482e40178012166c0278001290200348ba90470bf60e4c1d783ad0aee28b4104801711de022468d822904b21a445ab8b3b016a20443b58430802f17eca40800d208e15dc104804f0ade346c13a8229002e2d0c3328b57128a28b200bc05d1171000600480170b36013c0008005810a020400285fb0a15001606b8081010a393400288d480030f740008009061e005c2c786bb0242166c8ba80a30012013c1fd86bd0d6a162c2bd8001007a01ac5aa801b007e0d9c11e8233033204c45ac8b651732296c5be83910c2a2e8201fc30b04660aa41b9823f067604c40a9861900ba3e1452d403d8af615e402780bf01c6038411e841d0146048c11988ad02622e4a000c017000200f42c583fb0af6082201ec0010166005c2cd804f00120fbc1d7846b01c2037c01b803d06ee0acc853403d8b123bd40e78419041500de00684cc800302cc00b859b009e00240cd803700d611ac2c791750d760484022823300023e9410a8fd8806f038c070941f16760f749b2849e806b2e4473f4017806a011c03580bb16fe0f742c386bb02421ad42cc882f17220f0405f861b01c6083c0368009006e0f9c2b680170cda033c37a8d810f09005e02e801721c900de01a804700d602ec5bf83dd0b0e1aec09086b50b3220bc1e080bf0c36038c107806d03c60024516803709be17542ef85b6806f15b401b403587ba00d201bc17d019d00d60d380350a7a00a41e08047001202cc035806d041e02fc0718d55001a17ec13984230452107401b86bf0c360f9c090824b007a01741198fda807b175409f8fd8806f02cc3e68a2d0336127c59d81f9189100d60148021034e011c00480350d0204dc8388301016601b41878027047e) (q (ReplayFast.packedGroup 6 0x19e434a91c1231a2bb41c180c3017e03142348053081a052409d84dd026a05542c2808706c20d9c1ab8a43019205dc18b8261088a377a0bbc8b512ad052624e84dd0206105a029c84700a60d0a078c6790292221c2d6911907063edc07894f6829305240b0c07300e202fc7bf41498062225c58a81931f6a3aec1e68fb8828b15fc29a40f98daa2c72078c0f9028a512a065c43b08f502ee14b8254812b4b9c4eb401187420042043c3e5114e087410b8f9e810b254c4c781a51331020e1d489e480ef0fcc8858da880731ba44eb4021a1920b2404180850102021c81190a31ed600847ff82ed05d6423c86a9461038a05e401c8fe901e205840f5814910fe1cc495380950b2244a201cd0c900423ffc04290a305da0bac499808328c202047b582c90fe2423c83382110ebe37b2010c0811ed6021485180832046008486482c90df61c8c93380391fd201dc17490d528c20a0c6f6933320cd01de04190230df61ca48ef87230e0a499c0bb80f3010e43740408f6b010a428c05d80770046423c14086dd04221ebc5aa82411e0e08d406582d30806493201cc2c90106408c37d872923be1c8c079808721ba02047b58085214643240b080391bfe4384a3082e9211e4904894837b0b22446486b416789fa1b4c2e586950c9e1a72012c3b123ba009402881668193276c06489df0d42068406e817b0b820024018417b93be27740b789da82eb19043c74173872e00c20b8d2ed0f1d05be3dc866b0baa4c1a0b3c24b0989058e181815a806300c44fd415f83d21a9a098c5f5006904b633381d70d4e1aac14681e30f2a412c137403181ba04b44c8815f026226f40b189e1006227fa0b1c1630b5e04b40b3899082c704c44de815f01ba04b44c8880f1032463c9de805e8263057c098816301ba04b44c885af1ef2278402f824f139d04c606e812d13220a5c0b1842d026227e42e2885313c20a9c732895c826304b44c880dd101e20644058349139d04b62f6816302de1b5418f805f02620c0c7bc88530b5e273c4ff89f90ce21e8409641318262057e30189fe826304c40af89fe826326f402f80dd02c6213c428918f0f3e1f2c4fc81730261057e4de815f139d05be0b785af01ba278414f85ed02c610b42e289f90c0218b440c937d00bd05be06e89e1053e17b40b789f90b6a18043168819231e017c2fd854902e205ce0f186e9139d05c62fd8b5304b505be4f089ff00be058c09881e301ba0a7c28189ce82cf17c406e8163085a3de402f80351379058e4fe842d02c627fa0b2c025009d058e2f687a482bf0cb49fc414fa2fa03720a6d4230d6e1b1a06ec0dd10c205341be84eb026625ec4c485f3029e261ca4f85af0b8a260c3298975065a16ac4b9414f81ba12b41d2898909d604cc4bd8df706fa01c44bc8dbb10c2013c2de85850b064bdc1bf8833063a1bc433e8315130505360a689870baa057c540414d92fa19940af80dd293e17144c185af02c503760a680dd029e17142d7897d0cca057c4c181638a7226220a7c989029e057e2f68984829f1a844a8814f09be03744be86651302057c946897682bf03744be814d1ef225cc368805e829f26244c0814d001225e406e897d09c219e433286a1029e171434a86d512ee25440d2928d0ffe06d4314903e829f25e44c187f50a5e14cc4bf84991b9e145c292837112f503760a68861064625e40af89890cf213bc248810712f611ec2f98e9701ba053a0afc989029a0c8c4bc810712f6137c2f984910cf2218402f80dd0cce053e2b48982829b261c0a6814f09be04cc02785d503c626244c3805f288e25d20a7c987029a017c0ae81e3029e25ec2f98d6e829f261c0a6805f02be20b48c7814e82bf1754345415d809e1b2c58f802509da17320a7c8cb076246b4276922c829b261c3c2814d12f6013c0f185f3130e35bc02f414d9312261c3c2814f12f24c8c4c185d50299053e2de806113090536335834d1309052e0c18e90806319cc01841478b3a081a09fc3ad09ed04f62fb842e826315dc3d3412f8e6a0b72023c047124d04b62f68724824b0eb41a7411d8b6a1d3208dc4ad065504562fb8f86821717d46ba41018bea062207fd4230d6e3aba07ac663101903b62ea92f6811f12446dd84eb1bee456c26e40158bda39ea002c01501da302c07a8bdd011e2d844d989d710a62eec19b8005181900560478b6115fe26cc60485b513ae0d24405801481eb2d8457f89b301ea30242da829913ad03d657f80ed181603d42e0800917cd03d64d98b61011e2bfc0768c0b0b8a0d1c15382970d4639942ba408f811e26ca076cb61136617c44008c0c811f180c606408d881217bc0a1941726b24b9c0b9877b0eea1df43ae87dd250e1cfc87f850d1ace05a4323848d091e08bc118808f011a178422c921a81c3085c00140df8c22173206aca0b06da281a01dc29703d200ec9e240cd9faa1a4c7f240c98cce017a063cda1009d02e64a9831712dd017e02f80cf136a02e406680c88173033c4db89b500be109429583b10bf202e49a780c701aa037c4d68485095a26ba06fc4930a320e749cd935081ab033c4da89b70cd625c4449882b21ee14bc9eb89b2819f03544d7805f019e26da06ac67900be13bc24889b710d203544d485f30646269c06e89b10ce20a742978533030e26b206ec5c5102e15dc34a916d0d5a) (ReplayFast.packedGroup 6 0x15ec24893630d02150402b84b71b9608241ad830080af00b402885fb006700cc9a740518042002c88e858303de00b4248936300a20e742be810f0b650146009802d00660c3c010800b223a12449b185fb0d021fc42a084b90ba62b8c180402d8042002c88e849126c61a046d583ad005a1fc408d816c805b36ac49f8021001644742bd85fb001a0782009c021001644742bd85fb001a004c49f8dab005a0002009c6810042124400593630f9204dc88e80330bc615f2005c6550d624b4409094830016014427586b10242195496880330042019400982e905d6016c16480710c1a015c28385cf0b5a47fc03f929d05a2176c2008429250209ec079924d1d3a114c30f406580161ac4090805b0d5217ec01991210b9a4ca2005c05109d61ac4090865525a2016c354803300421644038915f02b60b24009860d05d60ba400585070b5a176c13d8057241a4a742eb8401047e080c0e285d880af056c00982e90b5a183400585db04f60bac283807f0d520b2420680ef061e0d642149281249a3a7422a82ff0c25014635881210caa4b4402d86a90d5a00842488557097a0e949da801300ae014417583c51fc60d7494182e1244d015e009805700a3056c5d4806e806713bc01983b1074a0eb402886ad0d521b1c58e93b500af004c17591a680a317ec01984ef00420034248911d26c6160c3fc8124806713bc0108681001a12449d587891b521aec35b86b10d2a4474423802d8b020782010c65d05760084968802d09de047c6d4402d80a2197401085fb0b0e4b4415d8659001a173401688270786157a016c0210cba17ec2c680510b0e4b442d781e3006612b401682bb055a00342488127023e05646d484c309be019402b823880cb1adc05886be80af551c032868b105a463c02b406588f60c6c55a8acd15aa4f5456240518cba4b4415d811f1b5500ce01082bb0572014408f922280430aec32c8021010207f2010c03305762a0c03282bb0572196400685fb03fa0eb4a4c80d70b0a008441387c11106223a032c4bb23ba0ae415d80331eba1974340802d001a12ec2a6865909be13bc31185fb03c607f406b82950a6224b4353828d122a2444418890c80a3003424885fd013a06b40289498805b00b4019c65d25a100b615d865900ea00b40fe84ac805b06d432e85fb00ea0aec32c81fd0b1a0034019869b0fa20ae4016948b0f824894072855d00ca121c06f4075801a030403a85fb05ae14c203ac659001a00cc2938dca8067003435a8075095a1b5c1c1803280eb1ad4006807520e214c41b581b680eb1adc35a8659001a06d41b283a1070e158a039c6e1033e01ba032c13905e20b9c1b740578582017a024c04f036a0c3c4048003205e40a476a90311e82084c2138b3a80770e8c16a402f8246035c43d8fd88053144ca469351097d006e06e80f91f161b548c686790d2a00a40868087003608042c28da908de0974a9f81f90b5a225c22e8b1523764c6c12b86012282424477583cd2111006e08686d50cf21a542d7918d005e006c14680db007611bc98d85ed0c0218b440c881b0f3e1f2c03280748077508c1308da8803700bc08686d50cf21a548c680730036508c6d48261017a04ec08180c2803701cc043802f00764634237953f02521b5433c8695238202cc00685af231a07e433a85ad00360dcc19091d905b2127408187870cc21d542b785968037003406c82cf2266006c02b80a104be0122039c03b001a1b5433c802f0166021c086918d011211bc02f953d03f20abc33a85ad00e6201c37982db0bf615046e583210b1a0dcc2218da480e719e4086808908de463402f953d0f964c6a01dc02f021a463401d846f1f32017c402953c807736a48f28fdc805f043436a86790d2a16bc8c6802f051a00ec04f808908de3e6402f80c928ca1dec3ac9467100a01cc39d409f805e00ec8c691d7046e05e201dc5fb0076378436a86790d2a463401385d702760314576403b8cf20434044950908de17ec285822903924c6a017c037021a19e48c6802f045200ec0448f9900be07a4226877b277a54f2039c117138100ee01786790622135ca7d402f810e043436a86790d2a463401d8bcf013e032407882cf027602f402f803100e600bc05c40f1821a19e40618f9904ba00bc02f40c3893a05146d4409f820655340aa403b821a1b5433c869501123e6412e805f019200be0f48f4f0b5e0ac414b802f007502262488da9031a1372043d18d041900a68c6820d0051015e04f80a1001a0b32014c679231a014c0b0802880a7064c09183c728da1244452402980a6373c07886d50cf21a548e0918d1b5210340618bcf09ae136c28f817702fa00a400680870142022409a84510292017c39d852906ae4c9c12c8a4300ae0324973877d0e7e05ac0b4831302860fb47e24087a31a1b5434a802902fa2f3c6e7851f081a021c01381030cc2160431140878daa463409d82cf018a095c6e584490aca14b2014c40d005204ec06287db078d00a60148d55078e08dc043417d817a02fc0bcc1f5027505de00d801f02ab516409d4149881a021c1b991d90206212209ac40d06ce061416780d9010e06cc00d8d5503fe0282061d18d01e21cec20680530cf2373c06180890fb62c54456844911b5030e02f80c925ce1df439f87db28da04d40b48143143607e44e140538daa)))) (q (q (ReplayFast.packedGroup 6 0x541a039c7c50d9d01be69d8ac326f2348a036c687105a463c03782c7137601b2037c687105a463c3748a8b00ca3262036c5d50d0e20b48c786e9194e18fc647406b8b6a203a032c117058e065c72340638bea0694a0e40299e8a11e41249052803b018c5048a310bde1a8c02f86670e221c3c40c87510eba28d448193ff0c5e16bc00e83ff1ff635fc2f285e1072609142b794e11339007651886a30026289c0318a0900be199c00e80650926148c6bd851d0a5e093426f802880cb004c5138063141228c450f93d51469018e51885ed003a14ac351805f0cce477401287110d56043427688190efe00c416380af03c62c7c51640518d4e1e8473f8819043e18ba00eca310bda017c119932f02f5004e032801300da02ac028899d00d601bc1198123014a018c05f80a701b6107c00e8fc91f5208f41218fc280df01444ce801300da02ac4b58a0914621a8c02f866701d612b2028c01300da02ac032805113de223c0378527063e17ec09f950328de195430692d100e501be019806d143e004c504896b1462017c4468233011a05ea036c5210d5201444f786d700da0c7c6e5406d91e6004c035899d141225ac02f8667146217bc35186ab0e82371c3a8929f02d2285408684931b3e0e4c08a401382f60504009899d146217c4997805e80270504294805113de0c7c2fe80130246292c02889ef12d6287c0a19503125636d2009c5fd00a227bc18f814112d6019436b83a70d36547c4958a1f028636d4200801300e50196032917100d901960f1806500bd01b602f8a310bda199c2258a3480cb1ba40644051946a05ec4c3832500be0144504896b0f3a46d48c281e3145a1e8c8c78b1f29362852028c5f300be199c068404b81f60dd2019c03300961e3c019866b1121012e416804b00a220b402589b280a320b43c687671215012e3c6804b11ce1d9c489404b806601fc03e8d6101d900ce025887300a200cc431405190be0194028805e80cb07a402f40518cce0a6c03c807d016e1914040403380da01ec03f8079010e250c45b80331272355c3f38741013900ce032806f010e252436980510065021e037888100da02244098795009601ec03e808f010e245a047c06d00ca1b4c444808910221dbc047874900f601fc28786370bda20f2044c0650da601b403f807d01121794047c07b00fe24f46ab850d126a14bc00584a081131f9c3ca804b00f601f404480951241022603f807d0bc900ce293803280df022445b88b100da01bc454408981122242037c07f200d01b6036891300da22dc0368065011e02444a484f9021a01ba048c06d00f601e449c80910f261cfc04ecd7311cd02460368090811f01b40478d5d0e6e4a1c048408f80962492036c07f00fa023c04488b100da0272044c07b00fe01f40448d5d0e7a1cdc3ae92870bca02566d9890a8113012c03d807d11f224842f68088811f023c04a409d809601ec03e889d1b66227a047c07f00fa17944098795013a012c047409d80fe01f42f288130f2a01ec6d980c8812b012c032826d128d01be03788e681231d9c473408f91f21d9c46c40899ad62362043cdb31209020603c807d021617d48834051925624c2025c04b00a201d6279801a80a322cc4a68051126e23942f686a300f601e494f4051916601d4469894d0bda094403d807f00f201f4472890f2a4e1e4419887510eba014412988390bcd01d6128804b0dae01ec03f831f1496250403a876f0102143449b852f0a4e14440474075929a01fc03e881100e90206459807b00f21cfc6b988e480eb17944a7404b809601d44a7804b110201d44a0807b00fe361c299894d00fe18f203ac01b10fa01d4277887880eb094400d84df00f601fc03e8d5722ee1f8c1c9875d00ea26cc47385e90e5a221203ac07f00f6355c3f387950ece21b2037cd9d0ecd012e032801b0096244c350806f00ea13bc480407591ae01ec03c929f113901be2fa85f3119e159c47e404b80de017c03d807900fa1d9c3c887930ea21cfc6b98d631ad617d4025406f803601fc03e806f0ece1e443ae84ef126a179449c406f803613bc46e406d9ba61e42032c8e50cce253c350807f00fa35c44a64051872601fc09e83b1125d012e45185671129006600c82648093017c97380c8808f025402f4033801a372a016c3ad009213b400d80510a6e011c36281e3021a110435b800b078212446e8802d127e0034185820d0d7e1c64364804b22be039c1fe849f0b5e160433086691a8601943bf88370d0e00cc51640659412015c3a940518a6e011c36281e3021a110435b800b092212b42768dd1005a24fc006828d00da18e4024801b05460c2c22385af0b0219843348d4322be01448a88e37093e28243318687105a463c02b80f50121015e1638c1880a30d144e2849f01aa2822024c4ed1ba2110435b800b095a24fc7a1915f061a06d43e680ab101240c2023c4410d6e002c02b8f4300160f0422086bb127e14dc02886390a1643b4256805709da37448af8639009e011c02480e916a9015e028893f03bd014600684410d7624fc35b800b078213b4137827721da31ac0a7805100360c2c0a740519e860c32023c307145a127c019cb3b00ba3122016c4ed23610086023815a802714ac179400b801600b402885fb001a1fe4009813703fa00ca009c00d0042002c88e802d0026) (q (ReplayFast.packedGroup 6 0x198c024882d231e1c4432286a317564f1460840498baa001421b86870d164c8c31d8092804b005402d87cd000a20b42ea8025002a016c3e68005105a463c04a803d0cc630c460c8065022e0122032c7b51a6900562ff804f03c600f406e8d4300ca00542f980671cf62f02033c5f300cd005662580151a39019e2ea80f480cb0014416803d0cc601943da8d1c80cb17cc0434063a7a6021a01ec03d0baa4bdc416918f01ba4c240548c1928ca018c99685ed105100f601e805b009e078c2ea92f7105a463c0529308807b175433586a10ea6175497b88370f3220b43c6918f183217b4032803d00ce018c42189e480cf0ce42d08c9e807b175497b88370f3217b40328c190bf620b48c7866b015a045ca4d803100ae487419c8c7f2646078c156800d03761a0c3e680670079025649f809481671a0c0ae409580160062031c6e903c6018c0274017802e0252032ca4715ae2a3c1ca8aa080c3145c00840258cc61c449849096803301bc100806f0032355401284ad076e2a0a012c019004a018403240198d060c2c0ad87cd004a01bc06080b30b0a173400c87ab0cbe130426f8064803307b400c86c5092e167a059c47b0baa431a012c06f0d0617e41d8852b0742477401286c509620c2c0ad93632925019603781e300be1754345882d231e3ab403286e705be1d4a049c03109ca23c4284406f809e01bc58f87ed0d9501be02785f90baa1a0c018934f072601bc04986a309ca1a2c2a3882c812700c42ea8683009e17e49a7839300de1a8c33180930342315a049c0310baa1a0c02785f9269e0e4c3e3806f8f9a013c2ea89b327661a1c416918f00de314c5a093bd172e016c05583d280df17549d9868710561e04419874b105a1f3c27281a314fe291c15784a9095e200c245848902320f540f28213010101b6292801080cb1904335866f05822f02030c6630062139c48c899914061a8433581710125015633d869680270c9409640118186018402f89e700aa004400981670062199c06e85c11a864aba008c06d000a20b433180110f6a2b0a008c011000a019441686630f6a348a032c5d5018e01549bb806509ca078c018804f22ba354a036c0610f99004602f801100da1cd4aa284970baa3ba426f868b10661bc45108a1d0c0618aa031c5d502ca464491b405580c2279c02f8a1912c628840d286670d42018c0378055017202ca02ac6670d42018c6548b7900aa4de460e800b193102e62f985ed064a3dd405c83891742031468640b98baa3502037c1a500de17ac2f68ca705620c9405786ef03c64bcc50d406f8cce1a840d280b30e221e8c0e18b1880ab0c9c35081a500aa4dca030c061017a007405d8005105a365c3da4061819e018405e801d14421a8405d8005105a4f3403780b880c3018405e801d14421a8405d800525da365c02d80d11b622fb2068c0bd003a018402d806d809e078c510866b0baa01b2030c061017a365c05d801d000a20b43da8d3a80df02f400e8011944219ac2ea806d03c600440274061819e154405e801d14421a842ea80d10062139c030810100de02ec005899681a302f400e80bb000a20b46cb80870f6a17d42f980bb01a2002c5c640d1817a01bc00e40cf817a0074063ca210cd61a842ea8c190ea502f605e805f019228344b18d4305622194061c5ed143902f63e080bb817602f46028c5f1b2e030c5d085f516964ef48b8844b1441030e51080bb017a030c68685f30bf6301462f82af1b2e1a84225870f22e21e7c3788b4b0582078c6a087cb145a3bd42d784f0818702ec05e8ac5180a03140618a20818b043408b812f1a49030e35080bb017a317c602849b1a8102f602f8a210cd61a8405d8d97017a030c2df8b3502e236c205ec0c5017a288402d85d50cd61a843a985ed00dd031605e8a210cd61a842ea80c30e6a14ac09783b12a8a125c08684bd09be35a42f6805f020a3172061c04f03c61d4c2f98bed2a6e3102060c5fb1132390c09f86cc817b175451086a1132e17d405d8d97258502ee510801b09de3e2c01884df019e258c50689c3065e037415786a129661b9436d877b0efa0e4c2f587550eda1cb42558a1b0c8e16ec304934a81735434691404d8ae6013205bca0f2582017a059c325102902c60fc805d0d263ef2057d4450fbe2152034c5d509c64de403440678642019a055c4e526c102a62fa85ed16f5029e60c8710814b3064374833881434e9485340299e8a00a41848f5a813f47740548010802f005c271927a802317e458f80c70a5607741d88010813b15dc4208586807300e402f409598323ab452240918bea057a047d1690c921eea02dc52900b6540a046c201110e1632043c005105a1754331871126124252002c08f000a175434584df0b4205940f1808f0016175497b808716ce10ac01940878f1e212c3c7863b0cc6021c5564005811e002c2ea868b09be4bdc0468ba502ca17d40f18033000902362ea868b09ce0244047800b0baa1a2c26f878f0c764bdc331813302ca0f0467881e3171202345f440918baa10da047c78f0cda175497b8a2f0baa1a2c97b83c10e7102360438092804319640108e2081134e6c2af4087a2e24bb40ba82c0806703d431d864524f9003e019800e810300cc455407f80661b7a03ed05f217500062e3800080a317cc333805080f707a405d4079852e) (ReplayFast.packedGroup 6 0x7486384cb1b9e005c05f8679293a1a5c77e86b70066008485d804b00710076002910b01ba002ca01801b002e02fc30282ab0141006e2e28014802f064c1e3401180120052002c015000a002c00b830300be199c06e89c1003628042f980110e1a1b6c3cf805314261f2c2fd80291421006e00a85f9002e0c0c002800b1382037402f8667003601b43528131132a010c0f193810efe1aac2f68a128037005400d80170d2600740234005a5e20012008c42500620374351805f00164c6c4cd801112d100c600a801701ba002c09186a300361a4c2fd8029263628ac2da8dc8800b005400b830300361a4c02f800b0062001408b80dd009a01442fd8029041a54fc4af873b12ce16d4846847b07d6161c98d856f0c020472028c04d01ba017c0288091019101464c980c901ba017c02894391335013601880dd009a014e00a800b002e0c0c02f953f02623e62026c031009a017c02181e30d4e0322026c00b00be00fe2f693188063005400b8303006217d42f6803f16e200542f5801b002e1a4c00e805f09be052c5c8806d008f377c1f88046807f005400b800b00361a4c00e85eb26a6137c02f85ed0be600fc0a5812300da0c0ca4080290416345c02d8b38807f005402f801b09be00fc036886b0fae1dfc16381e30087005400b801b0d261b542cd809a807f005400b8303188d00c600a801b09be023c02f4029802a002c0218015007e006a00bc0150daa19e434b8f8b00520054018800b002e018c02f86670036137c36a80051ee602dc23790031f16009431885750fea265402485390a660c7c6e585f300da2802018c0151f160374034805f022e014c00a800b2006006c27980b700c611bc36a86790d2e16bc00b805f0cce137c024804d0fea254c29985fb26a601b41fa895f006201f2029c015001601a4801801b09e602dc031846f00be045c36a86790d2e16bc00b84df02e6257c2fc8049009a1fd44a9853300a501a600a86d50cf21a5c014c01b0016048c26f80290199019e1fb8fd480cb238400a40298052005400d80618ac22172014c01511c2005436a815700520d1443b831f11c603da014c01508f6018406584391cbe10f40ab867b1ef201940b1845100ce025c2bf83a30cc2478c014810902a5019e00a847b00c210e4032816308a23de433d8433087a032c0ab845f23c62d344718029802a16bc02f8667001616142bf802904d63a9c52c8a5d0bda14e44338a5680cb46e4030c06100c7219c00a406188ba21d46e786bf06ee015a018c5f30e221edc40c8031043a13ea02dc5b50161012635786b102b639dc37091b901c61552023c015003a3de400586d50ba60da46ef836300c60374024953f004a011c8014049802a00741b48f790016048c9a980dd00b6174c031806100ca005413e800b0036137c1a3805f004a0a5c7628fed132a034c312804880cb3f7c1118ec080c73e2c00a406184323f2c75e82211ada3e8a02dc147043100d6a9f8f731f32170c01a805e803b00547c586550d5e161c00a801d0036221c265869f0c261414a784057a7c211ea029c06d26a5013e00a86770d2e1ad401f9134809b199c03c401183d21da403d400b802a0044191867909de002c02984ef0036002c182814c802319e42778b1d0b8a15dc1e186b50d5a03fc89385870b12099418e400b802a0c8c277804f0b8a0eac005801b054e041c2488057095a4eac2e88da908f606d4a5788470d7600443d7847728da3fbca7c92d7009a021402f8cff03d2054202bc01509de013c19180770b8a0eac005801b054e0edc1d285851b9e0d2c1ed855e809f005427786810016124434a80ff0d6a1ab435b85432756523413293890249013681e903b0a0a403a01cc039217d01260478643255900169328004808f0dcc18f8f99052e42b419680c8800b01d40024039a18a141480b402180420182018c3d5006100ce1e78030805b138401840258b8200c2008c5230021008624c8010803b1aa400840198c9a008200bc12305f500160028232802b0074002c017002a002c00a80050166005443786a9002e35548dd8088800b001400c801700c6006404f8014800b350c00b8005105a463c00a85d50166078c17c80251376015a00cc0170016005200bc015003200b400b8c6d002a006449f804f03c62e440244017802a0f0400c401580be00e40238015009a17ec00b81e30baa17b4019404d8bf6005c0f185d5276626cc343882d231e54dc1638c53022e29fa00bc1b100dd005601c8047002a01341e0806f1366078c2ea8017006501363518047002a17542f6816f07821a0c2a790d2808f013400a85d50cc6011c21b882d0f6a2b440348d46809b4bc401c80150baa03740238437105a1fcc4d9804d13ae31947468d48809b175421b882b0f0231b4271937126f204640888a7f15a20fa475681f9055e07940268080809317543a980331821011e2ea843710661d5430c88f50072175406e868302460c2c7ed846f2636400c307953e80730054002882d231e1754024806500b602ac27180310072275c02383c1057e526c2528ac926722b2a032c005105a01248c786630f6a327c98d92e680b7001441680490baa198c0d1805b25e230c4388405b800a20b4024931d02de4c6a024d2f10cc6029a01ec0270c15009602781e30149005600a85a1007a00949dc801501ba))) (q (ReplayFast.packedGroup 5 0xc02f877b058219146e340038de2000c519401381ba1824009808f0132005619280c88027001c2d786090d42017c3338575005100060008006801f1a8c300881c801318647f54007803a002400385ed1465001e00580070012542406e829f212e01e49dd400980161a84003950901ba004401292af142e001c004800b00be284c512800f0246014c98d807d1f3613fc008802c801f00342fd86a100260322004c00b0d42542430185ed01ba0044012943e800f017c064800b01064cbc2f68046800301b4000400580660002001c60100d50006032803500320004001805b05ed000e0018019040a006c002815b0006001c0058019002a1ad4017857700e601dc051803b004d001e01080028003000c00c800102ae0022002c02300de000c00c8023010e15dc00d86b50d5a028c2c39285004e1ff41d14003804601bc00180050116038c0044005800e00640028ebf004601bc16484d30996373c7668eff1df60164077817f02561154928800910ea018462d8eef1daa003c78140058032000c005803d1c09000e00380230996134c03780190226001400b8031222e000a00bc02300de1abc046815a800700641648017078e007c1bc80711df23b3477f8ebf008201640bf80ef02561c8c03f81bf0382000c71f8eec800b00640028edb00621ea2003c009000e008c037801902ae00ac01ac4d3004500c600c8093010900ae02d8084804f01a401886b500160272010c039009d00660058065004e020401184df004a00aca9f80b70012012443a805f01060a7c85587ff1ca6008400d8967006a017400c820a805702040918023004a3f6400d80671d7e002443a8fc7041a0382013c0650246014c7b9807b1f1d008e0408065001201d435b86b50112446422e8dcf00ad006601580270046175c3ea80910bfa00dc00684430d81005602a8014800b001400c407380e60052049c0052339024615b8014811f00143b14089902e0052043c6cf0029021629d8014810700146194081839a005203ec0051aa101ee0028cfe80f30014a6d40778e5a005203ac699002901be27a801480db1a3c00a40698cf20052031c00513c9016e002834080a700140da4051800a278a026c00512b5012e00289e8808f00144f64043800a27c201fc00513d500e62e4801480671a4c00a40318d2e0052014c005131d00863468014803b527c00a4009802a0024002802120660074861805f00ca002c09180831faa00b49604021800a005447081b4803b0014005801d1faa017c7398e75186600842d780dd007e4aba010d0c7004a037200ec015003a39dc01086770d2e1ad4264872d06ea03f49b14021802a) (q (ReplayFast.packedGroup 2 0x11ba000c0130016017c0078063022e001c00280030022164409180010012182402140018016000403181170bf600b4006804b008a103436c80510be605cc05a4013809a003e06e800f12da00548da400f80be037433380070b5e0a7c0078a33015e0322007c5ed001d000e009899f00be004c06e81e90bea) (ReplayFast.packedGroup 0 0x70036017c06e8001007e28bc14f80c9000609a497540038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39100 : (runProg 6 (evenMask 217) (s39100,get4 s39100 0) p39100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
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
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s39100 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,Z7289,(R u1 Z4 1)⟩,⟨Z942,(R (R Z4849 u12 12) u76 76),Z942,Z942⟩,⟨Z1873,(R (R Z5381 u90 90) u127 127),Z1873,Z1873⟩,⟨(R u56 Z2826 56),Z6292,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4023 u12 12) u76 76),(R Z7595 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4964 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z5519 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6580,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4383 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5083 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2295,(R (R Z5704 u117 117) u127 127),Z2295,Z2295⟩,⟨Z3359,(R Z6846 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),Z5245,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u114 Z2590 114),(R Z5992 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3572,(R Z7063 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7392,(R u65 Z28 65)⟩,⟨Z986,(R (R (R Z4882 u12 12) u76 76) u127 127),Z986,Z986⟩,⟨(R Z1922 u117 117),(R Z5426 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6364 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4072 u78 78),Z7682,(R Z295 u78 78)⟩,⟨Z1203,(R (R Z4987 u78 78) u117 117),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5549 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6700,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4455 u117 117),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1553,(R (R Z5113 u84 84) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z5763,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,(R Z6896 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z772,(R (R (R Z4784 u12 12) u76 76) u90 90),Z772,Z772⟩,⟨Z1743,Z5290,Z1743,Z1743⟩,⟨(R u99 Z2649 99),Z6052,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3614,Z7083,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,Z7490,(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4910 u78 78) u84 84),Z1076,Z1076⟩,⟨Z1966,Z5456,Z1966,Z1966⟩,⟨(R u57 Z2941 57),Z6452,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4127 u84 84) u90 90),(R Z7757 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5029 u78 78),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2186 u122 122),Z5596,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z6739,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z606,Z4643,Z606,Z606⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5153 u84 84) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2426 u43 43),(R Z5833 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,(R Z6936 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4803 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5326 u90 90) u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u56 Z2685 56),Z6136,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3665,(R Z7108 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7527 u28 28),(R Z162 u12 12)⟩,⟨Z1113,(R (R (R Z4938 u78 78) u90 90) u93 93),Z1113,Z1113⟩,⟨(R u71 Z2013 71),(R Z5487 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6520,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4299 u90 90) u117 117),(R Z7844 u40 40),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),(R Z5060 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2253,Z5636,Z2253,Z2253⟩,⟨Z3320,Z6807,Z3320,Z3320⟩⟩,⟨⟨Z657,(R (R (R Z4741 u12 12) u76 76) u78 78),Z657,Z657⟩,⟨Z1643,(R Z5201 u90 90),Z1643,Z1643⟩,⟨Z2498,Z5902,Z2498,Z2498⟩,⟨Z3522,(R Z6992 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z859,(R (R Z4826 u12 12) u76 76),Z859,Z859⟩,⟨(R u99 Z1850 99),(R Z5350 u90 90),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2740,Z6224,Z2740,Z2740⟩,⟨Z3737,(R Z7147 u40 40),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R Z7297 u28 28),(R u1 Z9 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z4857 u12 12) u76 76),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1879,(R Z5398 u90 90),Z1879,Z1879⟩,⟨(R u56 Z2830 56),Z6308,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z247,(R (R (R Z4035 u12 12) u76 76) u117 117),Z7611,Z247⟩,⟨(R u7 Z1148 7),(R (R Z4969 u78 78) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z5525 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6596,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4405 u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5091 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2316 u46 46),(R Z5716 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,Z6883,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5257 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6011 u40 40),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3579,Z7069,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7401 u28 28),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z4888 u12 12) u76 76) u127 127),Z1023,Z1023⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u56 Z2891 56),Z6392,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4091 u78 78),(R Z7693 u28 28),(R u7 Z304 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z4992 u78 78),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2157 u46 46),(R Z5564 u93 93),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6713,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨Z1562,(R Z5120 u84 84),Z1562,Z1562⟩,⟨(R u126 Z2388 126),Z5769,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z6900,Z3428,Z3428⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4788 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u114 Z1750 114),(R Z5308 u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u99 Z2658 99),Z6068,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3619,Z7089,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7500,(R u65 Z65 65)⟩,⟨Z1082,(R (R Z4919 u78 78) u84 84),Z1082,Z1082⟩,⟨Z1972,Z5462,Z1972,Z1972⟩,⟨(R u57 Z2947 57),(R Z6476 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R Z4184 u84 84),(R Z7764 u28 28),Z334⟩,⟨Z1341,(R Z5037 u78 78),Z1341,Z1341⟩,⟨(R u107 (R u99 Z2217 99) 107),Z5606,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3231,Z6748,Z3231,Z3231⟩⟩,⟨⟨Z620,(R Z4671 u127 127),Z620,Z620⟩,⟨Z1614,(R (R Z5168 u84 84) u117 117),Z1614,Z1614⟩,⟨(R u107 Z2434 107),(R (R Z5849 u117 117) u127 127),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,Z6942,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R (R Z5330 u90 90) u93 93),Z1818,Z1818⟩,⟨Z2700,Z6163,Z2700,Z2700⟩,⟨Z3675,Z7122,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7566,(R Z166 u12 12)⟩,⟨Z1119,(R (R Z4944 u78 78) u90 90),Z1119,Z1119⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5493 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4312 u90 90) u127 127),Z7851,(R u71 Z370 71)⟩,⟨Z1372,(R Z5066 u84 84),Z1372,Z1372⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5648 u117 117),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3325,Z6816,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z4747 u12 12) u76 76) u78 78) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1650,Z5210,Z1650,Z1650⟩,⟨Z2504,Z5930,Z2504,Z2504⟩,⟨Z3530,Z7031,Z3530,Z3530⟩⟩,⟨⟨Z875,(R (R Z4831 u12 12) u76 76),Z875,Z875⟩,⟨(R u99 Z1854 99),(R (R Z5362 u90 90) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2745,Z6240,Z2745,Z2745⟩,⟨Z3750,Z7168,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,Z7303,(R u1 Z15 1)⟩,⟨Z971,(R (R Z4863 u12 12) u76 76),Z971,Z971⟩,⟨Z1894,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1894,Z1894⟩,⟨Z2837,Z6328,Z2837,Z2837⟩⟩,⟨⟨Z267,(R (R (R Z4047 u12 12) u76 76) u127 127),Z7629,Z267⟩,⟨Z1187,(R (R Z4977 u78 78) u93 93),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5535 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3116,Z6664,Z3116,Z3116⟩⟩,⟨⟨Z450,(R Z4416 u93 93),Z450,Z450⟩,⟨Z1459,(R (R Z5098 u84 84) u117 117),Z1459,Z1459⟩,⟨Z2321,(R Z5734 u117 117),Z2321,Z2321⟩,⟨Z3385,Z6887,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4772 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5264 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6028,Z2613,Z2613⟩,⟨Z3594,Z7073,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7447 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1041,Z1041⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5439 u117 117),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6409 u28 28),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4107 u78 78) u117 117),Z7728,(R u7 Z312 7)⟩,⟨(R u57 Z1242 57),(R Z5007 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z5570 u93 93),Z2166,Z2166⟩,⟨(R u126 Z3198 126),(R Z6721 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4551 u127 127),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1569,(R (R Z5126 u84 84) u127 127),Z1569,Z1569⟩,⟨Z2403,(R Z5779 u117 117),Z2403,Z2403⟩,⟨Z3445,(R Z6922 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u114 Z1755 114),(R Z5314 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2671 56),Z6100,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7510,(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R Z4924 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1976,Z5468,Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z6492,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4240 u117 117),(R Z7787 u40 40),(R u7 Z339 7)⟩,⟨Z1358,(R (R Z5047 u78 78) u117 117),Z1358,Z1358⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5613 u117 117),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R Z3235 u64 64),Z6775,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z638,(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),Z638,Z638⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5174 u84 84) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5868 u127 127),Z2454,Z2454⟩,⟨Z3501,Z6957,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R (R Z5338 u90 90) u93 93),Z1838,Z1838⟩,⟨Z2722,Z6180,Z2722,Z2722⟩,⟨Z3710,(R Z7129 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z3997 u12 12) u76 76),Z7585,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1125,(R Z4953 u78 78),Z1125,Z1125⟩,⟨Z2058,(R Z5508 u127 127),Z2058,Z2058⟩,⟨(R u57 Z3029 57),(R Z6548 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5072 u84 84) u127 127),Z1379,Z1379⟩,⟨(R u107 Z2273 107),(R Z5662 u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3335,(R Z6834 u40 40),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1655,(R Z5218 u117 117),Z1655,Z1655⟩,⟨(R u57 Z2518 57),Z5960,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,(R Z7043 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4837 u12 12) u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1859,(R (R Z5369 u90 90) u117 117),Z1859,Z1859⟩,⟨(R u62 Z2781 62),(R Z6256 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,Z7184,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,Z7366,(R u65 Z20 65)⟩,⟨Z977,(R (R Z4876 u12 12) u76 76),Z977,Z977⟩,⟨Z1902,(R Z5420 u93 93),Z1902,Z1902⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6348,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z286,(R Z4061 u78 78),Z7641,Z286⟩,⟨Z1196,(R Z4981 u78 78),Z1196,Z1196⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5543 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3120 u122 122),(R Z6675 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z460,Z4440,Z460,Z460⟩,⟨(R Z1470 u30 30),(R (R Z5107 u84 84) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2344,(R Z5746 u127 127),Z2344,Z2344⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R Z4777 u12 12) u76 76),Z758,Z758⟩,⟨Z1734,Z5275,Z1734,Z1734⟩,⟨(R u99 Z2642 99),Z6036,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3609,Z7079,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7460,(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1049,Z1049⟩,⟨Z1961,Z5444,Z1961,Z1961⟩,⟨(R u57 Z2937 57),Z6428,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4120 u78 78) u127 127),(R Z7740 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5013 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2175,Z2175⟩,⟨(R u126 Z3203 126),Z6734,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4587 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1579,(R (R Z5144 u84 84) u117 117),Z1579,Z1579⟩,⟨Z2415,Z5818,Z2415,Z2415⟩,⟨Z3452,Z6928,Z3452,Z3452⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4799 u12 12) u76 76) u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1760,(R Z5319 u90 90),Z1760,Z1760⟩,⟨Z2675,Z6116,Z2675,Z2675⟩,⟨Z3656,Z7103,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3973 u12 12) u76 76) u78 78),Z7518,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z4933 u78 78) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5481,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z6504,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4263 u90 90),(R Z7833 u40 40),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),(R (R Z5056 u78 78) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5628 u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6795,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1638,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1638,Z1638⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5886,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3512,Z6980,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1846 99),(R Z5342 u90 90),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2731,(R Z6196 u28 28),Z2731,Z2731⟩,⟨Z3725,(R Z7135 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4011 u12 12) u76 76),(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4958 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2074,(R Z5513 u93 93),Z2074,Z2074⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5076 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2280,(R Z5686 u127 127),Z2280,Z2280⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5227 u93 93),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5976,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3566,Z7056,Z3566,Z3566⟩⟩,⟨⟨Z926,(R (R Z4844 u12 12) u76 76),Z926,Z926⟩,⟨Z1863,(R Z5375 u90 90),Z1863,Z1863⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6276 u40 40),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3760,Z7261,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,Z7293,(R u1 Z5 1)⟩,⟨Z943,(R (R Z4852 u12 12) u76 76),Z943,Z943⟩,⟨Z1874,(R (R Z5393 u90 90) u117 117),Z1874,Z1874⟩,⟨(R u56 Z2827 56),Z6296,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4024 u12 12) u76 76),(R Z7596 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4965 u78 78) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),(R (R Z5520 u93 93) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,(R Z6584 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4384 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1427,Z1427⟩,⟨Z2308,(R Z5707 u127 127),Z2308,Z2308⟩,⟨Z3372,(R Z6847 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5247,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u114 Z2596 114),Z5996,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3574,Z7064,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,Z7393,(R u65 Z29 65)⟩,⟨Z989,(R (R Z4884 u12 12) u76 76),Z989,Z989⟩,⟨(R Z1923 u117 117),(R (R Z5427 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2879 56),Z6368,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z296,(R Z4079 u78 78),Z7683,Z296⟩,⟨Z1222,(R Z4989 u78 78),Z1222,Z1222⟩,⟨Z2136,(R (R Z5550 u93 93) u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6704,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4456 u117 117),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1554,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2380 126),(R Z5764 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3424,Z6897,Z3424,Z3424⟩⟩,⟨⟨Z773,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z773,Z773⟩,⟨(R u114 Z1744 114),(R Z5294 u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u99 Z2651 99),Z6056,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3615,Z7084,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R Z7491 u28 28),(R u65 Z62 65)⟩,⟨Z1077,(R (R Z4911 u78 78) u84 84),Z1077,Z1077⟩,⟨Z1968,Z5457,Z1968,Z1968⟩,⟨(R u57 Z2943 57),(R Z6456 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4129 u84 84),(R (R Z7759 u28 28) u40 40),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5032 u78 78) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),Z5598,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3228,Z6745,Z3228,Z3228⟩⟩,⟨⟨Z609,(R Z4647 u127 127),Z609,Z609⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5155 u84 84),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2427 u43 43),(R (R Z5834 u117 117) u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4805 u12 12) u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5327 u90 90) u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2686,Z6148,Z2686,Z2686⟩,⟨Z3668,Z7112,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3983 u12 12) u76 76),(R Z7529 u28 28),(R Z163 u12 12)⟩,⟨Z1114,(R (R Z4940 u78 78) u90 90),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5489,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6524,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4300 u90 90) u117 117),(R Z7845 u40 40),(R u71 Z367 71)⟩,⟨Z1368,(R Z5061 u84 84),Z1368,Z1368⟩,⟨Z2254,(R Z5637 u127 127),Z2254,Z2254⟩,⟨Z3321,(R Z6808 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z663,(R (R (R Z4743 u12 12) u76 76) u78 78),Z663,Z663⟩,⟨Z1644,(R (R Z5204 u90 90) u117 117),Z1644,Z1644⟩,⟨Z2501,Z5906,Z2501,Z2501⟩,⟨Z3524,(R (R Z6996 u28 28) u40 40),Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z4827 u12 12) u76 76),Z864,Z864⟩,⟨(R u99 Z1851 99),(R (R Z5351 u90 90) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2741,Z6228,Z2741,Z2741⟩,⟨Z3738,(R Z7158 u40 40),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,Z7298,(R u1 Z10 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1885,(R Z5401 u90 90),Z1885,Z1885⟩,⟨(R u56 Z2831 56),(R Z6312 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z259,(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7623 u40 40),Z259⟩,⟨(R u7 Z1149 7),(R (R Z4971 u78 78) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R (R Z5531 u93 93) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6600,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4407 u93 93) u117 117),Z436,Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5092 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R Z5728 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3378,Z6884,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5258,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6012 u40 40),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3589,Z7070,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨Z1024,(R (R (R Z4894 u12 12) u76 76) u117 117),Z1024,Z1024⟩,⟨(R (R Z1945 u40 40) u46 46),Z5433,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6400,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4092 u78 78),(R Z7695 u28 28),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4995 u78 78),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2159 u46 46),(R (R Z5565 u93 93) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6715,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4539 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1564,(R Z5122 u84 84),Z1564,Z1564⟩,⟨(R u126 Z2391 126),(R Z5770 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z6918,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4789 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1751,(R (R Z5309 u117 117) u127 127),Z1751,Z1751⟩,⟨(R u99 Z2659 99),Z6080,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3620,Z7092,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7502 u28 28),(R u65 Z66 65)⟩,⟨Z1088,(R (R (R Z4920 u78 78) u84 84) u127 127),Z1088,Z1088⟩,⟨Z1973,(R Z5463 u127 127),Z1973,Z1973⟩,⟨(R u57 Z2948 57),Z6480,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u90 90),(R Z7768 u28 28),(R u7 Z335 7)⟩,⟨Z1352,(R (R Z5038 u78 78) u117 117),Z1352,Z1352⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5609,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R Z3232 u64 64),Z6749,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z621,Z4704,Z621,Z621⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5170 u84 84),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u107 Z2438 107),(R Z5852 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3488,(R Z6949 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1832,(R (R Z5332 u90 90) u93 93),Z1832,Z1832⟩,⟨(R u114 Z2706 114),Z6168,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3677,Z7126,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z3992 u12 12) u76 76),(R Z7568 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1121,(R (R Z4950 u78 78) u90 90),Z1121,Z1121⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5499 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3019 57),(R Z6533 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,(R Z4313 u93 93),Z386,Z386⟩,⟨Z1373,(R Z5068 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2269 107),(R (R Z5649 u117 117) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,Z6817,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4749 u12 12) u76 76) u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1652,Z5211,Z1652,Z1652⟩,⟨Z2505,Z5942,Z2505,Z2505⟩,⟨Z3531,Z7032,Z3531,Z3531⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4833 u12 12) u76 76),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1855,(R Z5363 u90 90),Z1855,Z1855⟩,⟨Z2772,Z6244,Z2772,Z2772⟩,⟨Z3752,Z7169,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3809,Z7305,(R u1 Z16 1)⟩,⟨Z973,(R (R (R Z4864 u12 12) u76 76) u117 117),Z973,Z973⟩,⟨Z1895,(R (R Z5417 u90 90) u127 127),Z1895,Z1895⟩,⟨Z2839,(R Z6332 u40 40),Z2839,Z2839⟩⟩,⟨⟨Z268,(R (R (R Z4048 u12 12) u76 76) u127 127),Z7632,Z268⟩,⟨Z1193,(R (R (R Z4978 u78 78) u93 93) u127 127),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R (R Z5538 u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3117,Z6668,Z3117,Z3117⟩⟩,⟨⟨Z457,(R (R Z4419 u93 93) u127 127),Z457,Z457⟩,⟨Z1461,(R (R Z5101 u84 84) u127 127),Z1461,Z1461⟩,⟨Z2334,Z5736,Z2334,Z2334⟩,⟨Z3386,Z6888,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4773 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨Z2620,Z6029,Z2620,Z2620⟩,⟨Z3595,Z7076,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R (R Z7448 u28 28) u40 40),(R u1 Z37 1)⟩,⟨Z1044,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z1044,Z1044⟩,⟨Z1951,Z5441,Z1951,Z1951⟩,⟨(R u57 Z2933 57),(R Z6411 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4115 u78 78),Z7732,(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R (R Z5008 u78 78) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,(R (R Z5571 u93 93) u127 127),Z2167,Z2167⟩,⟨(R u126 Z3199 126),(R Z6726 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4564,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1574,(R Z5127 u84 84),Z1574,Z1574⟩,⟨Z2404,(R Z5782 u127 127),Z2404,Z2404⟩,⟨Z3446,Z6923,Z3446,Z3446⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1756,(R Z5315 u90 90),Z1756,Z1756⟩,⟨(R u56 Z2672 56),Z6104,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3637,Z7098,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R Z4926 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z5469 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R Z6495 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R Z7788 u40 40),(R u7 Z340 7)⟩,⟨Z1359,(R (R Z5050 u78 78) u127 127),Z1359,Z1359⟩,⟨(R u107 (R u99 Z2224 99) 107),Z5615,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3302 126),Z6782,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4734 u12 12) u76 76) u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1633,(R (R Z5177 u84 84) u127 127),Z1633,Z1633⟩,⟨Z2461,(R (R Z5871 u117 117) u127 127),Z2461,Z2461⟩,⟨Z3503,(R Z6961 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1839 u35 35) u40 40),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨Z2723,Z6184,Z2723,Z2723⟩,⟨Z3712,(R Z7131 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z3999 u12 12) u76 76),Z7586,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1126,(R Z4954 u78 78),Z1126,Z1126⟩,⟨Z2067,(R Z5509 u93 93),Z2067,Z2067⟩,⟨(R u57 Z3031 57),(R (R Z6549 u28 28) u40 40),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4340,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5073 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u107 Z2274 107),(R Z5671 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3339,Z6836,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1656,(R Z5221 u127 127),Z1656,Z1656⟩,⟨(R u57 Z2521 57),Z5964,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7053,Z3550,Z3550⟩⟩,⟨⟨Z917,(R (R Z4838 u12 12) u76 76),Z917,Z917⟩,⟨Z1860,(R Z5371 u90 90),Z1860,Z1860⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6260,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,Z7185,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z7367,(R u65 Z21 65)⟩,⟨Z980,(R (R Z4878 u12 12) u76 76),Z980,Z980⟩,⟨Z1919,(R Z5421 u93 93),Z1919,Z1919⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6352,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z289,(R Z4063 u78 78),(R Z7650 u28 28),Z289⟩,⟨(R u56 Z1197 56),(R Z4983 u78 78),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3121 u122 122),(R Z6680 u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z461 u12 12),Z4441,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1471 u30 30),(R (R Z5108 u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2345,(R Z5748 u117 117),Z2345,Z2345⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨Z761,(R (R (R Z4780 u12 12) u76 76) u117 117),Z761,Z761⟩,⟨(R Z1735 u50 50),(R Z5276 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u99 Z2645 99),Z6040,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3610,Z7080,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7474 u40 40),(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z4906 u78 78) u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1962,Z5447,Z1962,Z1962⟩,⟨(R u57 Z2938 57),(R Z6432 u40 40),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4123 u84 84),(R (R Z7743 u28 28) u40 40),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5016 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,(R (R Z5586 u93 93) u127 127),Z2177,Z2177⟩,⟨(R u126 Z3207 126),Z6735,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4624,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1585,(R Z5146 u84 84),Z1585,Z1585⟩,⟨Z2417,(R Z5819 u117 117),Z2417,Z2417⟩,⟨Z3454,Z6932,Z3454,Z3454⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4800 u12 12) u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5320 u90 90),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2676,Z6120,Z2676,Z2676⟩,⟨Z3658,Z7104,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3975 u12 12) u76 76) u78 78),Z7520,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z4935 u78 78),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5483,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z6512,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4272 u90 90),Z7837,(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5057 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5630,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3317,(R Z6796 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4738 u12 12) u76 76) u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1639,(R Z5193 u90 90),Z1639,Z1639⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5890,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3517,(R Z6982 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1847 99),(R Z5344 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2732,Z6200,Z2732,Z2732⟩,⟨Z3729,(R Z7136 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4012 u12 12) u76 76),(R (R Z7592 u28 28) u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4959 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),(R Z5514 u93 93),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3048 121),(R Z6564 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4372 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5077 u84 84) u90 90),Z1390,Z1390⟩,⟨Z2282,(R Z5692 u127 127),Z2282,Z2282⟩,⟨Z3353,(R Z6842 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5980,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3568,(R Z7058 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z938,(R (R (R Z4845 u12 12) u76 76) u117 117),Z938,Z938⟩,⟨Z1864,(R Z5377 u90 90),Z1864,Z1864⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6277,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3762,Z7262,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,Z7294,(R u1 Z6 1)⟩,⟨Z958,(R (R Z4854 u12 12) u76 76),Z958,Z958⟩,⟨Z1876,(R Z5395 u90 90),Z1876,Z1876⟩,⟨(R u56 Z2828 56),Z6300,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4031 u12 12) u76 76),Z7601,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4966 u78 78) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u120 120),(R Z5522 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3092 u64 64),Z6588,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4391 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5088 u84 84) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,(R Z5713 u117 117),Z2310,Z2310⟩,⟨Z3373,(R Z6874 u40 40),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5254 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),Z6000,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3575,Z7067,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,Z7394,(R u65 Z30 65)⟩,⟨(R Z992 u28 28),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1924,(R Z5429 u93 93),Z1924,Z1924⟩,⟨(R u56 Z2882 56),Z6380,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4084 u78 78),Z7684,(R Z297 u78 78)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z4990 u78 78) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2140,(R Z5559 u93 93),Z2140,Z2140⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6708,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4467 u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1557,(R Z5117 u84 84),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z5766,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,Z6898,Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R (R Z4786 u12 12) u76 76) u90 90),Z774,Z774⟩,⟨(R u114 Z1746 114),(R Z5297 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u99 Z2655 99),Z6060,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3616,(R Z7085 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R Z7496 u40 40),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z4914 u78 78) u84 84),Z1079,Z1079⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨(R u57 Z2944 57),Z6460,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4131 u84 84),(R (R Z7760 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R Z5034 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2188 u122 122),Z5601,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3229,Z6746,Z3229,Z3229⟩⟩,⟨⟨Z615,(R Z4648 u127 127),Z615,Z615⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5156 u84 84) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u107 Z2428 107),(R Z5837 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3470,Z6940,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4806 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5328 u90 90) u93 93),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u114 Z2694 114),(R Z6152 u40 40),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3670,Z7114,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3984 u12 12) u76 76),Z7535,Z164⟩,⟨Z1116,(R (R Z4941 u78 78) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2018 71),(R Z5490 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6525,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4307 u90 90),(R Z7848 u40 40),(R u71 Z368 71)⟩,⟨Z1369,(R Z5062 u84 84),Z1369,Z1369⟩,⟨Z2256,(R Z5643 u117 117),Z2256,Z2256⟩,⟨Z3322,(R Z6813 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4744 u12 12) u76 76) u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1646,(R Z5206 u90 90),Z1646,Z1646⟩,⟨Z2502,Z5910,Z2502,Z2502⟩,⟨Z3525,(R Z6999 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z866,(R (R Z4828 u12 12) u76 76),Z866,Z866⟩,⟨(R u99 Z1852 99),(R Z5352 u90 90),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2743,Z6232,Z2743,Z2743⟩,⟨Z3739,(R Z7163 u40 40),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z7301,(R u1 Z12 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4860 u12 12) u76 76),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1888,(R (R Z5402 u90 90) u127 127),Z1888,Z1888⟩,⟨(R u56 Z2833 56),Z6316,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z262,(R (R Z4041 u12 12) u76 76),(R Z7625 u40 40),Z262⟩,⟨Z1182,(R (R Z4972 u78 78) u93 93),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R Z5532 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3114,Z6628,Z3114,Z3114⟩⟩,⟨⟨Z440,(R (R Z4408 u93 93) u117 117),Z440,Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5095 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2319 u46 46),Z5730,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,Z6885,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5260,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6020,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3591,Z7071,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3859,(R Z7444 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,(R (R Z4896 u12 12) u76 76),Z1032,Z1032⟩,⟨(R (R Z1948 u40 40) u46 46),Z5435,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6404,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4093 u78 78),Z7703,(R u7 Z306 7)⟩,⟨Z1235,(R (R Z5001 u78 78) u127 127),Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R Z5567 u93 93),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3195 126),Z6716,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4540 u117 117),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1566,(R (R Z5123 u84 84) u117 117),Z1566,Z1566⟩,⟨(R Z2396 u78 78),Z5772,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3441,Z6919,Z3441,Z3441⟩⟩,⟨⟨Z782,(R (R (R Z4791 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨(R u114 Z1752 114),(R Z5312 u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2661,(R Z6084 u40 40),Z2661,Z2661⟩,⟨Z3632,Z7093,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7507 u40 40),(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),(R Z4922 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,Z5465,Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z6484,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4197 u93 93),Z7772,(R u7 Z336 7)⟩,⟨Z1353,(R Z5040 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2221 107),Z5610,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3233 u64 64),(R Z6754 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z623,(R Z4715 u117 117),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5171 u84 84) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z5864 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,(R Z6954 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,(R (R Z5333 u90 90) u93 93),Z1833,Z1833⟩,⟨(R (R Z2717 u84 84) u120 120),Z6172,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3707,Z7127,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R Z3995 u12 12) u76 76) u93 93),(R Z7578 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z1123,(R (R (R Z4951 u78 78) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u71 Z2023 71),(R Z5502 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6535 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4316 u93 93),Z387,Z387⟩,⟨Z1375,(R (R Z5069 u84 84) u117 117),Z1375,Z1375⟩,⟨(R u107 Z2270 107),(R Z5652 u127 127),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3331,(R Z6819 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z705,(R (R (R (R Z4750 u12 12) u76 76) u78 78) u127 127),Z705,Z705⟩,⟨Z1653,Z5214,Z1653,Z1653⟩,⟨Z2506,Z5950,Z2506,Z2506⟩,⟨Z3545,Z7033,Z3545,Z3545⟩⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1856,(R Z5365 u90 90),Z1856,Z1856⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6248,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3753,Z7172,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z974,(R (R Z4866 u12 12) u76 76),Z974,Z974⟩,⟨Z1897,(R Z5418 u93 93),Z1897,Z1897⟩,⟨Z2842,Z6340,Z2842,Z2842⟩⟩,⟨⟨Z269,(R Z4055 u78 78),(R Z7633 u28 28),Z269⟩,⟨Z1194,(R Z4979 u78 78),Z1194,Z1194⟩,⟨(R u121 Z2117 121),(R Z5540 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u122 122),Z6672,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z458,(R (R Z4420 u93 93) u127 127),Z458,Z458⟩,⟨Z1464,(R (R Z5102 u84 84) u93 93),Z1464,Z1464⟩,⟨Z2336,(R Z5737 u127 127),Z2336,Z2336⟩,⟨Z3388,Z6889,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4774 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,(R Z5267 u127 127),Z1714,Z1714⟩,⟨Z2635,Z6031,Z2635,Z2635⟩,⟨Z3596,(R Z7077 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R Z7449 u28 28),(R u1 Z38 1)⟩,⟨Z1046,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1046,Z1046⟩,⟨Z1954,(R Z5442 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z6412 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4116 u78 78),(R (R Z7736 u28 28) u40 40),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5010 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R (R Z5577 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u126 Z3201 126),Z6732,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z531,(R Z4575 u117 117),Z531,Z531⟩,⟨Z1577,(R Z5140 u84 84),Z1577,Z1577⟩,⟨Z2405,(R (R Z5785 u117 117) u127 127),Z2405,Z2405⟩,⟨Z3447,Z6926,Z3447,Z3447⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u114 Z1757 114),(R Z5316 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 Z2673 56),Z6108,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3641,Z7099,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,Z7514,(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R Z4929 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),Z5471,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z6496 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,Z7792,(R u7 Z342 7)⟩,⟨Z1360,(R (R Z5052 u78 78) u117 117),Z1360,Z1360⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z5616 u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3303 126),(R Z6783 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1634,(R (R Z5183 u84 84) u117 117),Z1634,Z1634⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5874,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u40 40),(R Z5340 u90 90),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2726,Z6188,Z2726,Z2726⟩,⟨Z3713,(R (R Z7132 u28 28) u40 40),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4000 u12 12) u76 76),(R Z7588 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1127,(R Z4955 u78 78),Z1127,Z1127⟩,⟨Z2069,(R Z5510 u93 93),Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R (R Z6551 u28 28) u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4356 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1384,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1384,Z1384⟩,⟨(R u107 Z2276 107),Z5680,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,Z6837,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1657,(R Z5222 u93 93),Z1657,Z1657⟩,⟨(R u57 Z2522 57),Z5968,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩,⟨⟨Z919,(R (R Z4839 u12 12) u76 76),Z919,Z919⟩,⟨Z1861,(R (R Z5372 u90 90) u127 127),Z1861,Z1861⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6264,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3758,(R Z7217 u28 28),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z7384,(R u65 Z22 65)⟩,⟨Z982,(R (R (R Z4879 u12 12) u76 76) u117 117),Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z5423 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6356,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4067 u78 78) u93 93),(R Z7651 u28 28),Z292⟩,⟨Z1199,(R Z4984 u78 78),Z1199,Z1199⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5546 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3123 u122 122),(R Z6684 u40 40),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z462 u12 12),Z4444,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5110 u84 84) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,(R (R Z5749 u117 117) u127 127),Z2346,Z2346⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩,⟨⟨Z762,(R (R Z4782 u12 12) u76 76),Z762,Z762⟩,⟨(R Z1736 u50 50),Z5285,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2646,Z6044,Z2646,Z2646⟩,⟨Z3611,Z7081,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7480 u40 40),(R u1 Z42 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4907 u78 78) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1963,Z5452,Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z6440,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4124 u84 84),(R Z7746 u28 28),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5019 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2183 u122 122),Z5588,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3208 126),Z6737,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,(R Z4635 u117 117),Z599,Z599⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5149 u84 84),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2423 u43 43),(R Z5828 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3455,Z6933,Z3455,Z3455⟩⟩,⟨⟨Z811,(R (R Z4801 u12 12) u76 76),Z811,Z811⟩,⟨(R u107 (R u99 Z1796 99) 107),(R Z5322 u90 90),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u56 Z2683 56),Z6128,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3661,Z7105,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3976 u12 12) u76 76) u78 78),Z7521,Z141⟩,⟨Z1110,(R (R Z4936 u78 78) u127 127),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5484 u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2962 121),(R Z6515 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4275 u90 90),Z7838,(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R Z5058 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5631 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3318,Z6804,Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R (R Z4739 u12 12) u76 76) u78 78),Z653,Z653⟩,⟨Z1640,(R Z5196 u90 90),Z1640,Z1640⟩,⟨Z2484,Z5894,Z2484,Z2484⟩,⟨Z3519,Z6988,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1848 99),(R Z5345 u90 90),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2735,Z6212,Z2735,Z2735⟩,⟨Z3733,Z7141,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4019 u12 12) u76 76),(R Z7593 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4961 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,(R Z5516 u93 93),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4379 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5078 u84 84) u90 90),Z1391,Z1391⟩,⟨Z2285,(R Z5698 u117 117),Z2285,Z2285⟩,⟨Z3355,(R (R Z6843 u28 28) u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),(R Z5233 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),Z5984,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩,⟨⟨Z940,(R (R Z4847 u12 12) u76 76),Z940,Z940⟩,⟨Z1870,(R (R Z5378 u90 90) u117 117),Z1870,Z1870⟩,⟨(R u126 Z2818 126),Z6284,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3763,(R Z7283 u40 40),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,Z7295,(R u1 Z7 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z4855 u12 12) u76 76) u117 117),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1877,(R (R Z5396 u90 90) u127 127),Z1877,Z1877⟩,⟨(R u56 Z2829 56),Z6304,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4033 u12 12) u76 76) u117 117),(R Z7607 u40 40),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4968 u78 78) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5524 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6592,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5090 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2313,Z5715,Z2313,Z2313⟩,⟨Z3375,Z6879,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6008,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3577,Z7068,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,Z7397,(R u65 Z31 65)⟩,⟨(R Z996 u28 28),(R (R Z4887 u12 12) u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1931,(R (R Z5430 u93 93) u127 127),Z1931,Z1931⟩,⟨(R u56 Z2885 56),(R Z6384 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4089 u78 78),(R (R Z7692 u28 28) u40 40),(R Z298 u78 78)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4991 u78 78),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2151,(R (R Z5562 u93 93) u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6712,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4468 u127 127),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R Z5119 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R Z5767 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z6899,Z3427,Z3427⟩⟩,⟨⟨Z778,(R (R (R Z4787 u12 12) u76 76) u90 90),Z778,Z778⟩,⟨Z1749,Z5305,Z1749,Z1749⟩,⟨(R u99 Z2656 99),(R Z6064 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3618,Z7086,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7499,(R u65 Z64 65)⟩,⟨Z1080,(R (R (R Z4917 u78 78) u84 84) u117 117),Z1080,Z1080⟩,⟨Z1971,(R Z5460 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z6472,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R Z4147 u84 84),(R (R Z7761 u28 28) u40 40),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5035 u78 78) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2216 107),(R Z5604 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3230,Z6747,Z3230,Z3230⟩⟩,⟨⟨Z618,(R Z4659 u117 117),Z618,Z618⟩,⟨Z1606,(R Z5165 u84 84),Z1606,Z1606⟩,⟨(R u107 Z2432 107),(R Z5843 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3471,(R Z6941 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4808 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5329 u90 90) u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u114 Z2695 114),Z6160,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3672,(R Z7118 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z3985 u12 12) u76 76) u90 90),Z7562,(R Z165 u12 12)⟩,⟨Z1118,(R (R Z4942 u78 78) u90 90),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6528,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4311 u90 90) u127 127),Z7850,(R u71 Z369 71)⟩,⟨Z1370,(R Z5065 u84 84),Z1370,Z1370⟩,⟨Z2259,Z5645,Z2259,Z2259⟩,⟨Z3323,Z6815,Z3323,Z3323⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4746 u12 12) u76 76) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1649,(R (R Z5207 u90 90) u127 127),Z1649,Z1649⟩,⟨Z2503,Z5918,Z2503,Z2503⟩,⟨Z3527,Z7005,Z3527,Z3527⟩⟩,⟨⟨Z869,(R (R Z4830 u12 12) u76 76),Z869,Z869⟩,⟨(R u99 Z1853 99),(R Z5356 u90 90),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2744,Z6236,Z2744,Z2744⟩,⟨Z3741,Z7167,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7302 u40 40),(R u1 Z13 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z4861 u12 12) u76 76),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1893,(R (R Z5411 u90 90) u127 127),Z1893,Z1893⟩,⟨Z2836,Z6320,Z2836,Z2836⟩⟩,⟨⟨Z265,(R (R Z4044 u12 12) u76 76),Z7628,Z265⟩,⟨Z1184,(R (R (R Z4975 u78 78) u93 93) u117 117),Z1184,Z1184⟩,⟨(R u57 Z2102 57),(R Z5534 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3115,(R Z6656 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z447,(R Z4415 u93 93),Z447,Z447⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5097 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z5731 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,Z6886,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4771 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5261,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6024,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3593,(R Z7072 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7445 u28 28),Z35⟩,⟨Z1038,(R (R (R Z4897 u12 12) u76 76) u127 127),Z1038,Z1038⟩,⟨(R Z1949 u46 46),Z5436,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6408,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4096 u78 78),(R Z7723 u40 40),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),(R Z5002 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),(R (R Z5568 u93 93) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3197 126),Z6720,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4547,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1568,(R Z5125 u84 84),Z1568,Z1568⟩,⟨Z2401,(R Z5773 u127 127),Z2401,Z2401⟩,⟨Z3443,Z6920,Z3443,Z3443⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u114 Z1754 114),(R (R Z5313 u90 90) u93 93),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2666,Z6092,Z2666,Z2666⟩,⟨Z3633,Z7096,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7508,(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R (R Z4923 u78 78) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,Z5466,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6488,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4199 u93 93),Z7783,(R u7 Z337 7)⟩,⟨Z1355,(R (R Z5041 u78 78) u127 127),Z1355,Z1355⟩,⟨(R u107 Z2222 107),Z5612,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3234 u64 64),Z6764,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z625,(R Z4731 u127 127),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5173 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z5865 u117 117) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3500,Z6955,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1834,Z1834⟩,⟨Z2720,Z6176,Z2720,Z2720⟩,⟨Z3708,(R Z7128 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z3996 u12 12) u76 76) u93 93),(R Z7583 u40 40),(R (R Z190 u67 67) u84 84)⟩,⟨Z1124,(R (R Z4952 u78 78) u93 93),Z1124,Z1124⟩,⟨Z2057,(R (R Z5505 u117 117) u127 127),Z2057,Z2057⟩,⟨(R u57 Z3022 57),(R Z6536 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4319,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5071 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2271 107),(R Z5659 u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3333,(R Z6829 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1654,Z5215,Z1654,Z1654⟩,⟨Z2507,Z5956,Z2507,Z2507⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4836 u12 12) u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1857,(R Z5366 u90 90),Z1857,Z1857⟩,⟨(R u62 Z2780 62),Z6252,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3754,Z7179,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R (R Z7357 u28 28) u40 40),(R u1 Z18 1)⟩,⟨Z976,(R (R (R Z4867 u12 12) u76 76) u127 127),Z976,Z976⟩,⟨Z1899,(R Z5419 u93 93),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6345,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4060 u78 78) u90 90),Z7639,Z270⟩,⟨(R u56 Z1195 56),(R Z4980 u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2119 121),(R (R Z5541 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u122 122),(R Z6673 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z459,Z4439,Z459,Z459⟩,⟨(R Z1469 u30 30),(R (R Z5105 u84 84) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,(R Z5743 u117 117),Z2342,Z2342⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z754,(R (R Z4776 u12 12) u76 76),Z754,Z754⟩,⟨Z1723,(R Z5273 u117 117),Z1723,Z1723⟩,⟨(R Z2637 u35 35),Z6032,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3608,Z7078,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7456 u40 40),(R u1 Z39 1)⟩,⟨Z1047,(R (R Z4904 u78 78) u84 84),Z1047,Z1047⟩,⟨Z1957,Z5443,Z1957,Z1957⟩,⟨(R u57 Z2936 57),Z6416,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4119 u78 78) u127 127),(R Z7737 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R (R Z5011 u78 78) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2173,(R (R Z5580 u93 93) u127 127),Z2173,Z2173⟩,⟨(R u126 Z3202 126),Z6733,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4583,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1578,(R Z5141 u84 84),Z1578,Z1578⟩,⟨Z2409,(R Z5788 u127 127),Z2409,Z2409⟩,⟨Z3451,(R Z6927 u40 40),Z3451,Z3451⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u114 Z1758 114),(R Z5317 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2674,Z6112,Z2674,Z2674⟩,⟨Z3653,(R Z7102 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3898 u78 78),(R Z7517 u40 40),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z4932 u78 78),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5472 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),Z6500,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4259 u90 90) u93 93),Z7813,(R u71 Z361 71)⟩,⟨Z1361,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1361,Z1361⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5625,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3306 126),Z6793,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4736 u12 12) u76 76) u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1637,(R (R Z5188 u84 84) u117 117),Z1637,Z1637⟩,⟨(R (R Z2477 u46 46) u64 64),Z5878,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3510,Z6978,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1845 99),(R Z5341 u90 90),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2729,Z6192,Z2729,Z2729⟩,⟨Z3715,(R Z7134 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4004 u12 12) u76 76),(R Z7589 u28 28),Z194⟩,⟨Z1128,(R Z4956 u78 78),Z1128,Z1128⟩,⟨Z2071,(R Z5511 u93 93),Z2071,Z2071⟩,⟨(R u121 Z3046 121),(R (R Z6552 u28 28) u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4369 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R (R Z5075 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2279,(R Z5683 u117 117),Z2279,Z2279⟩,⟨Z3351,Z6838,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R Z5224 u93 93),Z1658,Z1658⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5972,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3564,Z7055,Z3564,Z3564⟩⟩,⟨⟨Z922,(R (R Z4842 u12 12) u76 76),Z922,Z922⟩,⟨Z1862,(R Z5374 u90 90),Z1862,Z1862⟩,⟨(R u62 Z2792 62),Z6272,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3759,(R Z7248 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7388 u40 40),(R u65 Z23 65)⟩,⟨Z983,(R (R Z4881 u12 12) u76 76),Z983,Z983⟩,⟨(R Z1921 u117 117),(R Z5424 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6360,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4071 u78 78),Z7656,(R Z294 u78 78)⟩,⟨(R u56 Z1200 56),(R Z4986 u78 78),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2126 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R Z6688 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4452,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u126 Z1541 126),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,(R Z5752 u127 127),Z2347,Z2347⟩,⟨Z3420,Z6895,Z3420,Z3420⟩⟩,⟨⟨Z768,(R (R (R Z4783 u12 12) u76 76) u127 127),Z768,Z768⟩,⟨(R u114 Z1741 114),(R Z5288 u117 117),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u99 Z2647 99),Z6048,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3613,Z7082,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z7484,(R u1 Z44 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4908 u78 78) u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1965,Z5454,Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z6448,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4125 u84 84) u90 90),(R (R Z7754 u28 28) u40 40),(R u71 Z322 71)⟩,⟨Z1296,(R (R Z5020 u78 78) u127 127),Z1296,Z1296⟩,⟨(R Z2185 u122 122),Z5591,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3209 126),(R Z6738 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z605,(R Z4636 u117 117),Z605,Z605⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5150 u84 84),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2425,(R Z5831 u127 127),Z2425,Z2425⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4802 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1797 99),(R Z5325 u90 90),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u56 Z2684 56),(R Z6131 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3663,Z7107,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7526 u28 28) u40 40),Z160⟩,⟨Z1112,(R (R Z4937 u78 78) u90 90),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z5486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6516 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4284 u90 90),Z7839,(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R (R Z5059 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,Z5633,Z2242,Z2242⟩,⟨Z3319,Z6805,Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R (R Z4740 u12 12) u76 76) u78 78),Z654,Z654⟩,⟨Z1641,(R Z5197 u90 90),Z1641,Z1641⟩,⟨Z2489,Z5898,Z2489,Z2489⟩,⟨Z3521,Z6990,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1849 99),(R Z5347 u90 90),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2738,(R Z6216 u40 40),Z2738,Z2738⟩,⟨Z3735,Z7143,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4020 u12 12) u76 76),(R Z7594 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4962 u78 78) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),(R (R Z5517 u93 93) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3059 121),Z6572,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4380 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5081 u84 84) u90 90),Z1392,Z1392⟩,⟨(R Z2294 u76 76),(R Z5701 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3357,(R Z6845 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R (R Z5234 u93 93) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u114 Z2589 114),Z5988,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3570,Z7062,Z3570,Z3570⟩⟩,⟨⟨Z941,(R (R (R Z4848 u12 12) u76 76) u127 127),Z941,Z941⟩,⟨Z1871,(R Z5380 u90 90),Z1871,Z1871⟩,⟨Z2825,Z6288,Z2825,Z2825⟩,⟨Z3764,Z7288,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39100 ok39100)
