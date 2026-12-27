import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128649974415371) (lf 57349) (lf 57349)) (node (lf 102815948431523) (lf 1035930175722176564) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 1103490772168654896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140754200461544) (lf 7231844337501482516506) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 918828892453707908) (lf 900814488306286616) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 837769598262853778) (lf 1053965470321688630) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549287205720621080) (lf 6493974564656153624584) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3277079) (lf 6494019616045590200356) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 126458870415384) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819325111) (lf 7822338331533634011208) (lf 12819325111) (lf 12819325111)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 127554758049834) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 819749693805723692) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 1103472077786349576) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 693635712381304852) (lf 131407411765419) (lf 131407411765419)) (lf 3441009))) (node (node (node (lf 1597587) (lf 15032909835) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458380) (lf 954875276826345524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448841) (lf 1103496270666399806) (lf 5436448841) (lf 5436448841)) (node (lf 17248936159) (lf 909828290133966874) (lf 17248936159) (lf 17248936159))) (node (node (lf 1712289) (lf 136347495333912) (lf 1712289) (lf 1712289)) (node (lf 105015777091735) (lf 1008916280176607290) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 7674593206973476683784) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 1071984265669754916) (lf 3178785) (lf 3178785))) (node (node (lf 102265051635858) (lf 900805692213329948) (lf 102265051635858) (lf 102265051635858)) (node (lf 15235342531) (lf 8634058121173113978952) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 693631314334793740) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457357) (lf 1044946176036126768) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 1008908582655574060) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 765688910319009804) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 7674584206371291693076) (lf 7449960527) (lf 7449960527)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 123159530078219) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1117012562409111604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 134705745477726) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 7674584212968361459744) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 1053944574500093976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 9150611983537613340730) (lf 34638576115739) (lf 34638576115739)) (node (lf 8265136760400524181660) (lf 127555697967112) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260715) (lf 127555698212902) (lf 3260715) (lf 3260715))) (node (node (lf 103914654638235) (lf 7379535384781250838556) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907571876035) (lf 1026943874033811532) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 7453250294686092181516) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 127557308973136) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 134705744920602) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 7674728321559367811092) (lf 958547) (lf 958547)) (lf 128649974185995))) (node (node (node (lf 221195) (lf 1053967664244621323) (lf 221195) (lf 221195)) (node (lf 4362477613) (lf 1008916279908171830) (lf 4362477613) (lf 4362477613)) (node (lf 1098995421161226388) (lf 7674512142180183867400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 7453367399271520305184) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747780) (lf 954875276826345496) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844155546) (lf 1035944469373550656) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1153045214564941984) (lf 936823495189987336) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522871) (lf 8191291208715307974694) (lf 3522871) (lf 3522871))) (node (node (lf 8117414157133615939724) (lf 8486403079600620503068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412634141899923931268) (lf 1035951074228093018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 8781559983183671934988) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457381) (lf 8191291225207982391364) (lf 3457381) (lf 3457381))) (node (node (lf 126456052375714) (lf 8486529189186280128556) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495239061920104460) (lf 1103478676869480486) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 991349) (lf 7453232285785140805654) (lf 991349) (lf 991349)) (lf 981879282806915083)))) (node (node (node (node (lf 548869) (lf 981884780365135883) (lf 548869) (lf 548869)) (node (lf 102266125508770) (lf 119852807749684) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465223) (lf 134701986283568) (lf 5436465223) (lf 5436465223)) (node (lf 3113076) (lf 720660608680460314) (lf 3113076) (lf 3113076))) (node (node (lf 385055) (lf 1026915279751708696) (lf 385055) (lf 385055)) (node (lf 1387172460461588500) (lf 9150611981338590085174) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 7674566185375712411656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 7305703376888051138596) (lf 3490073) (lf 3490073))) (node (node (lf 10330573015638421438472) (lf 1117018059967332376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926223028256) (lf 8486421118188385828936) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 101166881636400) (lf 3342661) (lf 3342661))) (node (node (lf 1297071879269629976) (lf 954857684640104492) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 48933166964745) (lf 134702523547656) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 6493974571253223391252) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091))) (node (node (node (lf 872488965) (lf 918844280247222279) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1053954470104891444) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 134705745264708) (lf 15101206733) (lf 15101206733)) (node (lf 17181819102) (lf 7674737332057157451802) (lf 17181819102) (lf 17181819102))) (node (node (lf 1543675923) (lf 981884780365135896) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 9150485882748046737466) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 7674611221371986198536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326241) (lf 7305703377987562766374) (lf 3326241) (lf 3326241))) (node (node (lf 119859250946194) (lf 123155771719708) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 1053965471529648200) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 6272613637970259607564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 909831590682116158) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 900814488306450476) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747652) (lf 134705744805900) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076833839) (lf 7674593213570546450452) (lf 61030076833839) (lf 61030076833839)) (lf 3473789))) (node (node (node (lf 13221666949) (lf 1117009263874179083) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 136354475212852) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 5903588682303826657288) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 7231871362397781671968) (lf 3449251) (lf 3449251))) (node (node (lf 46731190542357) (lf 119852807749656) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414164371814629402) (lf 981894675969933376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 192420910841886) (lf 7674728314962298044424) (lf 192420910841886) (lf 192420910841886)) (node (lf 3440941) (lf 7453367402570055188518) (lf 3440941) (lf 3440941))) (node (node (lf 121506572230805) (lf 9150422815860589019164) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747322053) (lf 8634103159368411021388) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 792710506137124876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7453367415764194721854) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 8043735273822407524396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 134702523744288) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 8191264177221939052564) (lf 811091) (lf 811091)) (lf 837755296490422283))) (node (node (node (lf 42334217805837) (lf 774704900767711256) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450156) (lf 9150503894947532996662) (lf 1450156) (lf 1450156)) (node (lf 14967005335) (lf 5903633718300100444168) (lf 14967005335) (lf 14967005335)) (node (lf 3162383) (lf 909815091565248544) (lf 3162383) (lf 3162383))) (node (node (lf 10256632912558071889926) (lf 1117004865827602456) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107357) (lf 1026940568519524416) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 127552476348424) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7453277332776530870314) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 1008922875233206300) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 9150612001129799385178) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 6124994653782087483412) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 1071984267817238596) (lf 3408231) (lf 3408231))) (node (node (lf 3288637449) (lf 100059853537332) (lf 3288637449) (lf 3288637449)) (node (lf 121510062301387) (lf 1103490771497566246) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 909828289865531414) (lf 2040053) (lf 2040053)) (lf 1053936877918584843)))) (node (node (node (node (lf 286739) (lf 981886979388424203) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 136347495432244) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 134702926594110) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 7453232287984164061210) (lf 2105533) (lf 2105533))) (node (node (lf 1155209) (lf 109955995041816) (lf 1155209) (lf 1155209)) (node (lf 65425170161703) (lf 954865381221597242) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558297154224209946) (lf 7453223270889304653832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 1044931881579446308) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 7379472334386467536924) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 1008922878185996360) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245796859940) (lf 7453160222693544607756) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3260743) (lf 7453367408067613327408) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 1116987273641361452) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 1103492968507588616) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 7305631310497920057364) (lf 15906726093) (lf 15906726093)) (lf 3408249))) (node (node (node (lf 1409392645) (lf 123158724673547) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1026937269984591924) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1103512763877933126) (lf 6107603027) (lf 6107603027)) (node (lf 2105593) (lf 1044946174559731738) (lf 2105593) (lf 2105593))) (node (node (lf 10403094675) (lf 1053942375476805656) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 1008922877246472250) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853197) (lf 7453277314084833198088) (lf 14832853197) (lf 14832853197)) (node (lf 3326247) (lf 1044931881713664038) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 9150611991234194735176) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 7453205258689818394636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 127556503666756) (lf 3424597) (lf 3424597))) (node (node (lf 55528894275619) (lf 1026915279751872556) (lf 55528894275619) (lf 55528894275619)) (node (lf 1044949476249747592) (lf 1103478675661520916) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449747505) (lf 828759098391920660) (lf 7449747505) (lf 7449747505)) (lf 85763786211339))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 7379535399074901999670) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 5534689829625983565832) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3383707) (lf 7453277327278972731424) (lf 3383707) (lf 3383707))) (node (node (lf 83417800140907063963435012) (lf 918844280247222296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 1053952271081603136) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 7453376393276635529224) (lf 1843423) (lf 1843423)) (node (lf 3375413) (lf 7453376409769309945894) (lf 3375413) (lf 3375413))) (node (node (lf 121506840682645) (lf 1026906483658850332) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853765) (lf 9150566961834990714964) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166769830) (lf 127555697999884) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3244383) (lf 909831584239665214) (lf 3244383) (lf 3244383))) (node (node (lf 1368103) (lf 1008926174841880620) (lf 1368103) (lf 1368103)) (node (lf 128657491845314) (lf 134702523777060) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007267) (lf 1044949472692011028) (lf 2007267) (lf 2007267)) (lf 1116978477548142603))) (node (node (node (lf 9887797121271134789642) (lf 981870486713761816) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3557187619) (lf 8634031089679745056822) (lf 3557187619) (lf 3557187619)) (node (lf 14899888278) (lf 828744803935240200) (lf 14899888278) (lf 14899888278)) (node (lf 3293455) (lf 936836689329520672) (lf 3293455) (lf 3293455))) (node (node (lf 12215050386) (lf 1035944469373550616) (lf 12215050386) (lf 12215050386)) (node (lf 35738356244535) (lf 125359358771264) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 5903624713299868942348) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 127555698245674) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 1008926173768138780) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 1117018066946818148) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630363545428901930) (lf 675621313871790100) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3391851) (lf 8191291228506517274698) (lf 3391851) (lf 3391851))) (node (node (lf 32438613270563) (lf 123157516566580) (lf 32438613270563) (lf 32438613270563)) (node (lf 121509793849485) (lf 134705745018918) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 7453367393773962166294) (lf 8121147447) (lf 8121147447)) (lf 109955995041803)))) (node (node (node (node (lf 1204357) (lf 1116994970222805003) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 123158724673588) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 134704134553680) (lf 7449862223) (lf 7449862223)) (node (lf 1941725) (lf 7305676349792728727578) (lf 1941725) (lf 1941725))) (node (node (lf 1319049) (lf 15032811544) (lf 1319049) (lf 1319049)) (node (lf 105015777091763) (lf 1116994970222854202) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 828753600028393480) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 7453340379872779288612) (lf 3440925) (lf 3440925))) (node (node (lf 102814874558611) (lf 8486276978811053899804) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 7231817308207136849932) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 7453376415266868084784) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 1008906383632285740) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 1103512759717183496) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 6125057704176870785044) (lf 15906480301) (lf 15906480301)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 1117004865827602439) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 123159932780596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 134705745363024) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 828752502127362080) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 954865381221548056) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 9150566947541339553850) (lf 16644513974) (lf 16644513974)) (node (lf 15101304989) (lf 891813890416492552) (lf 15101304989) (lf 15101304989)) (node (lf 3522857) (lf 909828290939273254) (lf 3522857) (lf 3522857))) (node (node (lf 1279039888305635340) (lf 8043600157037493141532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 97926681079912863791333380) (lf 1008922878454431820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 738667310608580620) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178841) (lf 127556637884486) (lf 3178841) (lf 3178841))) (node (node (lf 6778429477) (lf 1008916279237083180) (lf 6778429477) (lf 6778429477)) (node (lf 58829979623499) (lf 1103478675795738646) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317522141232) (lf 909828289731313684) (lf 202317522141232) (lf 202317522141232)) (lf 112155286503435))) (node (node (node (lf 9740205143286557491204) (lf 126458870415371) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450033) (lf 981884780365217846) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 6124985639985762959368) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 936849888300892192) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 1026930672914726936) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 1117004865827602496) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 7674755336560062316552) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506485) (lf 8191264187117543702566) (lf 3506485) (lf 3506485))) (node (node (lf 121506572181645) (lf 7822320292945868685340) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907840311429) (lf 1117015867118256212) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835915977) (lf 7674755338759085572108) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 1044943978355015748) (lf 3514795) (lf 3514795))) (node (node (lf 12215181474) (lf 1026943871886327852) (lf 12215181474) (lf 12215181474)) (node (lf 42336231399437) (lf 134701180977188) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7453205264187376533526) (lf 1859763) (lf 1859763)) (lf 900814488306286599))) (node (node (node (lf 95118293049477) (lf 1053928081825431576) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 8486484158687564480566) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 6272586614173472079880) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 7453232293481722200100) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 1035947767908483096) (lf 18143619768329) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 1035953265466703936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7453376411968333201450) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 1117015863360159772) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 1103458883646619656) (lf 15503777987) (lf 15503777987)) (node (lf 131407546245291) (lf 7231817312605183361044) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 127557308186704) (lf 3285391) (lf 3285391))) (node (node (lf 90067113590792198824411146) (lf 102258876825652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 101166881873968) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161204) (lf 127553415872534) (lf 206716307161204) (lf 206716307161204)) (lf 15032811527))))) (node (node (node (node (node (lf 90117) (lf 136347495333899) (lf 90117) (lf 90117)) (node (lf 129204227498147) (lf 1116994970222805044) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 909823889604427824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410180968632) (lf 7305631313796454940698) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 253963) (lf 954857684640038936) (lf 253963) (lf 253963)) (node (lf 1387172460461703204) (lf 1117015865104990262) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12691900403601361141784) (lf 828750301493461000) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293463) (lf 7453250307880231714852) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 128657893703704) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819316918) (lf 8043699260418551283784) (lf 12819316918) (lf 12819316918)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 882806693846089776) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796184) (lf 837764092583641132) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 40136939708425) (lf 1103473177297993736) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 6051252713483388846100) (lf 129207851638955) (lf 129207851638955)) (lf 3457393))) (node (node (node (lf 1597603) (lf 125351036977163) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 981896874993221684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1513254010252525640) (lf 134705745215550) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248936127) (lf 7453340374375221149722) (lf 17248936127) (lf 17248936127))) (node (node (lf 1712305) (lf 900819985864507416) (lf 1712305) (lf 1712305)) (node (lf 101717107859607) (lf 8412616119798322495546) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867210) (lf 747672310840082440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211553) (lf 828755801064947750) (lf 3211553) (lf 3211553))) (node (node (lf 119857237680274) (lf 918820090991247388) (lf 119857237680274) (lf 119857237680274)) (node (lf 14161633475) (lf 9150566955237920948296) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 8781343810401557757964) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490125) (lf 936845485422542896) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 1103478675124649996) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960495) (lf 6494001592850987663380) (lf 7449960495) (lf 7449960495)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1035944469373550603) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 125359358771252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 134706148212846) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 738678305724858400) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 1116994970222805016) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 9150639005135377612858) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7453340364479616499720) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 121506840682651) (lf 8043618171436002656284) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289283) (lf 1035951073288568908) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 765688908372852748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391835) (lf 15570763864) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 1103472079396962336) (lf 129206375243971) (lf 129206375243971)) (node (lf 974947) (lf 7674737328758622568468) (lf 974947) (lf 974947)) (lf 774704900767711243))) (node (node (node (lf 352267) (lf 1117018059967332363) (lf 352267) (lf 352267)) (node (lf 401453) (lf 8633977046484216512566) (lf 401453) (lf 401453)) (node (lf 9003002017000365523092) (lf 666607517547266056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 7674737335355692335136) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 981896874993221656) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 1053958868151468096) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005126304) (lf 8191291192222633558024) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359035) (lf 1044949473899970598) (lf 3359035) (lf 3359035))) (node (node (lf 8117414155484147122316) (lf 9150485866255372320796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 1053965472737607770) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 8191291194421656813580) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506533) (lf 1044949475913236548) (lf 3506533) (lf 3506533))) (node (node (lf 3288653861) (lf 9150611975841031946284) (lf 3288653861) (lf 3288653861)) (node (lf 1495237412451287052) (lf 101166210785318) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958565) (lf 7453250300183650320406) (lf 958565) (lf 958565)) (lf 123156845395979)))) (node (node (node (node (lf 155659) (lf 123157516566539) (lf 155659) (lf 155659)) (node (lf 128654404575394) (lf 15032909876) (lf 128654404575394) (lf 128654404575394)) (node (lf 6376005711) (lf 127555160940592) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 7453223280784909303834) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 1116987273641295896) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8634112154473037873206) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 720650713075810312) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 7453277329477995986980) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 1117021358502264856) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 8633995070778330677320) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245797105732) (lf 1044916486805815308) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3162439) (lf 127555698294832) (lf 3162439) (lf 3162439))) (node (node (lf 15100813469) (lf 981879282806980652) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852101) (lf 1103486371437723656) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062978719843958954) (lf 828750302298767380) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424627))) (node (node (node (lf 1409359877) (lf 954873077803057159) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 1117004865827602484) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101206729) (lf 1103512763743715396) (lf 15101206729) (lf 15101206729)) (node (lf 17181819070) (lf 7674755346455666966554) (lf 17181819070) (lf 17181819070))) (node (node (lf 1812111379) (lf 123157516566552) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552530086) (lf 1008918479199895610) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 7453277330577507614758) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1026906483658752028) (lf 1286173) (lf 1286173)) (node (lf 46734143692867) (lf 1117015866312949832) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 828750301761896460) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 909834889216999492) (lf 3260753) (lf 3260753))) (node (node (lf 8338730055520019054755) (lf 954857684640202796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936859236700815496) (lf 1103512759985618956) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503516619794991923246) (lf 6494019607249497178132) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557))) (node (node (node (lf 13221798021) (lf 123159932780551) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1117018059967332404) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 7231754255613330292744) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 7453232291282698944544) (lf 3482023) (lf 3482023))) (node (node (lf 46732801155093) (lf 15032909848) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814563866) (lf 123158724673600) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1576312102422429726) (lf 882780299661443080) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3457325) (lf 7674728331454972461094) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186381) (lf 900805692213428252) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907840344261) (lf 9150611993433217990732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999238) (lf 882806691430170636) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3539291) (lf 1044942878440718398) (lf 3539291) (lf 3539291))) (node (node (lf 125355399856260) (lf 1008922876306948140) (lf 125355399856260) (lf 125355399856260)) (node (lf 128656552321218) (lf 1103492970118201376) (lf 128656552321218) (lf 128656552321218)) (node (lf 811059) (lf 1044946174157078548) (lf 811059) (lf 811059)) (lf 85766202163211))) (node (node (node (lf 9887652997285959254020) (lf 819740897712504856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 6051207670890045292552) (lf 14161600663) (lf 14161600663)) (node (lf 3211535) (lf 8191264183819008819232) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856673923078) (lf 981901273039798296) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12684992669) (lf 1035947767908483136) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1071984263790706696) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 792726998811541546) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 9150639022727563657306) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 828744804740546580) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 936857580050448454) (lf 3424615) (lf 3424615))) (node (node (lf 162730942447652) (lf 900819985864507444) (lf 162730942447652) (lf 162730942447652)) (node (lf 130306155323595) (lf 1103492970520854566) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007269) (lf 936849887629803542) (lf 2007269) (lf 2007269)) (lf 1116987273641295883)))) (node (node (node (node (lf 548883) (lf 123157785034759) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 918844280247222324) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 134703329247300) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 6494019610548032061466) (lf 2007277) (lf 2007277))) (node (node (lf 1319053) (lf 112155286732824) (lf 1319053) (lf 1319053)) (node (lf 11437512784544503578662) (lf 981886979388473402) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 7674584199774221926408) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 909828290805055524) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 8412670170690432434248) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 6125012663782550487052) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 7379517379178834346028) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039078920) (lf 1103496267042521096) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906726061) (lf 7453205263087864905748) (lf 15906726061) (lf 15906726061)) (lf 3424633))) (node (node (node (lf 2483134469) (lf 1117002666804314123) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1035944469373550644) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586627) (lf 936859781019861066) (lf 6107586627) (lf 6107586627)) (node (lf 2105569) (lf 8191291202118238208026) (lf 2105569) (lf 2105569))) (node (node (lf 12013707411) (lf 1116992771199516696) (lf 12013707411) (lf 12013707411)) (node (lf 1515702) (lf 9150539925943575281722) (lf 1515702) (lf 1515702)) (node (lf 14832853149) (lf 7674638242969750470664) (lf 14832853149) (lf 14832853149)) (node (lf 3408169) (lf 855785095410728998) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 6863008536317934354460) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 7674566187574735667212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 909835988728627270) (lf 3473749) (lf 3473749))) (node (node (lf 3557138469) (lf 1116987273641459756) (lf 3557138469) (lf 3557138469)) (node (lf 1044949476249731208) (lf 134702523645972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 24696963152) (lf 7453277320681902964756) (lf 24696963152) (lf 24696963152)) (lf 94560952975371))) (node (node (node (lf 581639) (lf 1053962166686400523) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 7822257256844736544822) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 5682263782215928414216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 882806692772347936) (lf 3178761) (lf 3178761))) (node (node (lf 83418980732527781374738436) (lf 954873077803057176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399583387) (lf 1117002666804314176) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 7674737322161552801800) (lf 1827035) (lf 1827035)) (node (lf 3391797) (lf 891803991590617126) (lf 3391797) (lf 3391797))) (node (node (lf 103914654638221) (lf 1035913683047809052) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571875973) (lf 1026943874570682452) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 7453340366678639755276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 1044946176975650878) (lf 3277151) (lf 3277151))) (node (node (lf 6912663591) (lf 8412697176895033917484) (lf 6912663591) (lf 6912663591)) (node (lf 1679437) (lf 1103489671851704356) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 7453178242589612261398) (lf 2007251) (lf 2007251)) (lf 94561490010123))) (node (node (node (lf 11611119757) (lf 123155771523096) (lf 11611119757) (lf 11611119757)) (node (lf 3557187603) (lf 9150539923744552026166) (lf 3557187603) (lf 3557187603)) (node (lf 14094483606) (lf 7453160220494521352200) (lf 14094483606) (lf 14094483606)) (node (lf 3326223) (lf 1044949473497317408) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 1117009263874179096) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 126458870415424) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181459491) (lf 6051198665889813790732) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 7453340383171314171946) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 1117019166458445926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630361895557480490) (lf 5903651739295679725588) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441003) (lf 999910174259609674) (lf 3441003) (lf 3441003))) (node (node (lf 58827831877675) (lf 1026920777309929524) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 1103478677137915946) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 909809594007109654) (lf 7986798647) (lf 7986798647)) (lf 112155286732811)))) (node (node (node (node (lf 1335429) (lf 112155286831115) (lf 1335429) (lf 1335429)) (node (lf 11068262641749675245580) (lf 1026930672914726964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 16443179096) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 7453250302382673575962) (lf 1941693) (lf 1941693))) (node (node (lf 1450121) (lf 125351036878872) (lf 1450121) (lf 1450121)) (node (lf 101717107957927) (lf 7527172404258653405242) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 7231871349203642138632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473693) (lf 7674728330355460833316) (lf 3473693) (lf 3473693))) (node (node (lf 120407060603027) (lf 9150359765465805717532) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 1008926176720928840) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 7305604284502109274124) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 891809489148756016) (lf 3195211) (lf 3195211))) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 666609718516678668) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 6272631656766815633428) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539321))) (node (node (node (lf 10000343173) (lf 1117004865827602443) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 1026940568519524404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 1103512764549021776) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7010501426313609642016) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 123157785034776) (lf 14161207443) (lf 14161207443)) (node (lf 16644513974) (lf 1026943872825851962) (lf 16644513974) (lf 16644513974)) (node (lf 14832804045) (lf 909828288926007304) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 936849888703545382) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 8412535038512355262492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 9150539935839179931724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643239) (lf 828753600296828940) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227993) (lf 936859785516154954) (lf 3227993) (lf 3227993))) (node (node (lf 29140078338053) (lf 8412616112101741101100) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979639883) (lf 134702523662358) (lf 58829979639883) (lf 58829979639883)) (node (lf 24696717360) (lf 936849887495585812) (lf 24696717360) (lf 24696717360)) (lf 116553869885451))) (node (node (node (lf 13490004101) (lf 128657893703691) (lf 13490004101) (lf 13490004101)) (node (lf 3288719405) (lf 1116992771199598646) (lf 3288719405) (lf 3288719405)) (node (lf 121510330671253) (lf 6493920521460625080328) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 101165807894560) (lf 3326217) (lf 3326217))) (node (node (lf 116558702747794) (lf 1035937872303685656) (lf 116558702747794) (lf 116558702747794)) (node (lf 102816351084699) (lf 981901273039798336) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345375905) (lf 909801897425715208) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522869) (lf 1044946175365038118) (lf 3522869) (lf 3522869))) (node (node (lf 6936696433977169445004) (lf 8043681221830785957916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899593) (lf 909804096448970764) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375461) (lf 909834882774548548) (lf 3375461) (lf 3375461))) (node (node (lf 15436406946) (lf 1035951071141085228) (lf 15436406946) (lf 15436406946)) (node (lf 44535388872717) (lf 134705745002532) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 720658409657204758) (lf 1728691) (lf 1728691)) (lf 918828887084204043))) (node (node (node (lf 112710479093893) (lf 1116978477548142616) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 48933972287513) (lf 7453178234893030866952) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 7674593222366639472676) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 1053962166686400536) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732417495893935505438) (lf 1117018059967332416) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7674755355251759988778) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 1103463281693196296) (lf 126457260597442) (lf 126457260597442)) (node (lf 130307900137643) (lf 7305604288900155785236) (lf 130307900137643) (lf 130307900137643)) (node (lf 3309935) (lf 1071971067906162768) (lf 3309935) (lf 3309935))) (node (node (lf 90068884478223274941366282) (lf 900822184887795764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132676) (lf 134702523875376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1693419988264583256) (lf 6051252716781923729434) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15032811531))))) (node (node (node (node (node (lf 155653) (lf 100059853537291) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 109955995140148) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 1103492971191943216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140754200461496) (lf 7453205266386399789082) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 385035) (lf 981879282806915096) (lf 385035) (lf 385035)) (node (lf 1387172460461703188) (lf 8486529194683838267446) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549304248486395928) (lf 7305631303900850290696) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3326231) (lf 765702102512386084) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 136354475212824) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 1008918480139419720) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 909828291610361904) (lf 3178821) (lf 3178821))) (node (node (lf 1297054836638056472) (lf 94562295382060) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 48933703852103) (lf 1103475376321282056) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 6125039689778361270292) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3482023))) (node (node (node (lf 106663500726404) (lf 128649974513675) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351106279510409228) (lf 123158993141812) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556937) (lf 1103490773510832196) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248805055) (lf 1044942876024799258) (lf 17248805055) (lf 17248805055))) (node (node (lf 936845490254872712) (lf 918834384642424856) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 105015642841255) (lf 8486403096093294919738) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 1044926382142177288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244321) (lf 7453250308979743342630) (lf 3244321) (lf 3244321))) (node (node (lf 119859250954395) (lf 954848888547082268) (lf 119859250954395) (lf 119859250954395)) (node (lf 15235375299) (lf 1026943873765376072) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 6051252709085342334988) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 1044949474571059248) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 8486340038001930223660) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 134702523580428) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927759) (lf 828753600833699860) (lf 7449927759) (lf 7449927759)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1053958868151468043) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 126458870415412) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 6494001599448057430048) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465171) (lf 109955995140120) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 918844280247222336) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312102422429726) (lf 7305793433487435923464) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3375405) (lf 7453340380972290916390) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 1008908581581832220) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 1053965471798083660) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 828759097855049740) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440987) (lf 130854232637528) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 1008918478260371500) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 1103478676466827296) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 7674755343157132083220) (lf 974931) (lf 974931)) (lf 85765396856843))) (node (node (node (lf 614411) (lf 1053968763756265483) (lf 614411) (lf 614411)) (node (lf 4362477613) (lf 9150485880549023481910) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653250196) (lf 1044916486537379848) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293453) (lf 891800693055733792) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 123158993141784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 1117009263874179136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564843680) (lf 1044949471886704648) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391803) (lf 127554489614374) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615890572) (lf 9150503880653881835548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172895966150788) (lf 1117015867520909402) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355080093896) (lf 5682272796012252938260) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539301) (lf 127556502880324) (lf 3539301) (lf 3539301))) (node (node (lf 2617548809) (lf 9150638997438796218412) (lf 2617548809) (lf 2617548809)) (node (lf 1495239061920055308) (lf 134702523793446) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958549) (lf 7453277321781414592534) (lf 958549) (lf 958549)) (lf 1026915279751708683)))) (node (node (node (node (lf 286731) (lf 102258876825611) (lf 286731) (lf 286731)) (node (lf 128655344107691) (lf 125351036977204) (lf 128655344107691) (lf 128655344107691)) (node (lf 7449747535) (lf 134705745100848) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 6272640667264605274138) (lf 2105581) (lf 2105581))) (node (node (lf 647215) (lf 100059182432280) (lf 647215) (lf 647215)) (node (lf 34638307680295) (lf 9150639002936354357302) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 828752500516749320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 774704901304713244) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105700) (lf 8781316788803793485836) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3211591) (lf 7453340386469849055280) (lf 3211591) (lf 3211591))) (node (node (lf 15033704604) (lf 123156845461548) (lf 15033704604) (lf 15033704604)) (node (lf 44535120437257) (lf 1103489669972656136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 7010483405318030360596) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 954873077803057163) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 981901273039798324) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734856) (lf 1103496271203270726) (lf 123159329734856) (lf 123159329734856)) (node (lf 17181687998) (lf 909811793030365210) (lf 17181687998) (lf 17181687998))) (node (node (lf 1812127763) (lf 1026920777309929496) (lf 1812127763) (lf 1812127763)) (node (lf 855785096552530070) (lf 9150503897146556252218) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101305051) (lf 7231916385199915925512) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 7674638259462424887334) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 1035913683047710748) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505150531) (lf 8486529204579442917448) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 7231844329804901122060) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 936856486981271620) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 981879282807078956) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 1103472078591655956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943847) (lf 7453250299084138692628) (lf 16040943847) (lf 16040943847)) (lf 3539325))) (node (node (node (lf 73735) (lf 123159932780555) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1117019159478976564) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 7453115184498247565320) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 7674593220167616217120) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 125351036977176) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1026930672914726976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 8191237149027105013768) (lf 15101321435) (lf 15101321435)) (node (lf 3506477) (lf 882796792335859750) (lf 3506477) (lf 3506477))) (node (node (lf 121506572230797) (lf 954848888547180572) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 1008926177526235220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999206) (lf 909828289194442764) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3162463) (lf 7453376422963449479230) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 8486457131592242069548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128657491853515) (lf 1103473179177041956) (lf 128657491853515) (lf 128657491853515)) (node (lf 679987) (lf 936830092259754004) (lf 679987) (lf 679987)) (lf 954848888546885643))) (node (node (node (lf 9887797112474035109892) (lf 85766202163224) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3691421747) (lf 1008922876978036790) (lf 3691421747) (lf 3691421747)) (node (lf 14966907031) (lf 6124994647185017716744) (lf 14966907031) (lf 14966907031)) (node (lf 3244303) (lf 1044946174962384928) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 123159530078232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103916332482716) (lf 1053962166686400576) (lf 103916332482716) (lf 103916332482716)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 909828291207708714) (lf 3211583) (lf 3211583))) (node (node (lf 6375612447) (lf 8486457122796149047324) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1035953273654001764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 7453160227091591118868) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539303) (lf 1044949476047454278) (lf 3539303) (lf 3539303))) (node (node (lf 162730942431240) (lf 954863182198259764) (lf 162730942431240) (lf 162730942431240)) (node (lf 121509793849541) (lf 1103496269055787046) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 101165136805910) (lf 2007253) (lf 2007253)) (lf 4295393291)))) (node (node (node (node (lf 548899) (lf 123157785034763) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 954873077803057204) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 134703463465030) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 828755800259641370) (lf 2007261) (lf 2007261))) (node (node (lf 1450125) (lf 116553870114840) (lf 1450125) (lf 1450125)) (node (lf 11437512784544503578646) (lf 123157785083962) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 738665111585325064) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 101166076330020) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 1008900885000323100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8486457146985404858440) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 6272586616372495335436) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 882802289893998640) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 7822239236948668891180) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 134699301928968) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 7674566191972782178324) (lf 15906676941) (lf 15906676941)) (lf 3449251))) (node (node (node (lf 4630618117) (lf 1026932871938015243) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1053958868151468084) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 134705745313866) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 6125057710773940551712) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 900822184887795736) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 1008926175781404730) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 792708307113869320) (lf 15101305045) (lf 15101305045)) (node (lf 3424553) (lf 882806693175001126) (lf 3424553) (lf 3424553))) (node (node (lf 10477894764999764770828) (lf 7379517370382741323804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042086981) (lf 9150639012831959007304) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012120989734) (lf 720652912099065868) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3490133) (lf 936857586492899398) (lf 3490133) (lf 3490133))) (node (node (lf 6778363941) (lf 7822320301741961707564) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 134705744871444) (lf 1663051) (lf 1663051)) (node (lf 24696963120) (lf 7674638249566820237332) (lf 24696963120) (lf 24696963120)) (lf 4295163911))) (node (node (node (lf 1122313) (lf 1117012562409111563) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 900819985864589366) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 5903624711100845686792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 891813892027105312) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 981894675969933336) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 981896874993221696) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212113) (lf 891787498916200456) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 7674755353052736733222) (lf 3424565) (lf 3424565))) (node (node (lf 121506840682637) (lf 1116978477548437532) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 1035951073825439828) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835916005) (lf 7453367388276404027404) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 8486484153190006341676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1103490771363348516) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 6051252714582900473878) (lf 2007219) (lf 2007219)) (lf 837764092583575563))) (node (node (node (lf 13758603405) (lf 1026906483658555416) (lf 13758603405) (lf 13758603405)) (node (lf 3959873587) (lf 1008926175512969270) (lf 3959873587) (lf 3959873587)) (node (lf 14899789974) (lf 675614716802023432) (lf 14899789974) (lf 14899789974)) (node (lf 3178773) (lf 828753601907441700) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 123159932780568) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244511) (lf 128657893703744) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 6124985642184786214924) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 7453367404769078444074) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 1117021365481701482) (lf 13490512067) (lf 13490512067)) (node (lf 13355938164155175485482) (lf 6272586620770541846548) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457387) (lf 127556905533514) (lf 3457387) (lf 3457387))) (node (node (lf 58827831894059) (lf 1035927976698888244) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323589) (lf 909820591069544490) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 1044946174291296278) (lf 2039929) (lf 2039929)) (lf 116553870114827)))) (node (node (node (node (lf 1597573) (lf 116553870213131) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458404) (lf 1035937872303685684) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535523156041) (lf 16443572408) (lf 44535523156041) (lf 44535523156041)) (node (lf 1810621) (lf 765696604954247194) (lf 1810621) (lf 1810621))) (node (node (lf 1712265) (lf 126450682724376) (lf 1712265) (lf 1712265)) (node (lf 101717107957911) (lf 7822320309438543102010) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 7305658325498614562824) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490077) (lf 936838888352776228) (lf 3490077) (lf 3490077))) (node (node (lf 120409073885339) (lf 819740897712701468) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 8412697192288196706376) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7453178237092054122508) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375437) (lf 7674755358550294872112) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 9150404810258172526636) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 1103463281961631756) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 981901273039798283) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 1035947767908483124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 16443572312) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 7231862355198526914592) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1026922976333217816) (lf 12013756563) (lf 12013756563)) (node (lf 2031801) (lf 1035951072080609338) (lf 2031801) (lf 2031801)) (node (lf 14832803997) (lf 936849886690279432) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 101166210547750) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305586188) (lf 8486322014807327686684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 112713432342723) (lf 1008926176989364300) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 7453232280287582666764) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 111063023157322) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 8486403088396713525292) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1103496267982045206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 101165002588180) (lf 974965) (lf 974965)) (lf 119852807421963))) (node (node (node (lf 13422895236) (lf 136354475212811) (lf 13422895236) (lf 13422895236)) (node (lf 35737416622125) (lf 7822320307239519846454) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653364932) (lf 828743704423596040) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 127555698163744) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 1053952271081603096) (lf 116558232961156) (lf 116558232961156)) (node (lf 855787295844221098) (lf 123159530078272) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214564942032) (lf 8191264170624869285896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 8781559997477323096102) (lf 3359031) (lf 3359031))) (node (node (lf 8117288054694580748428) (lf 1008916278163341340) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670172896167502018) (lf 9150639019429028773972) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117020816129425608) (lf 8191264172823892541452) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391845) (lf 1044946177378304068) (lf 3391845) (lf 3391845))) (node (node (lf 126456052375714) (lf 1053965469650599980) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495239061920104516) (lf 1103512761596231716) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 134155586912434) (lf 738672808166719510) (lf 134155586912434) (lf 134155586912434)) (lf 954857684640038923))) (node (node (node (lf 112711552835717) (lf 94561490010136) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 1026943872557416502) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 6051252706886319079432) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 747687704002871332) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 1117012562409111576) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417495893667069982) (lf 1117019159478976576) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 7010429357724455305228) (lf 15772475619) (lf 15772475619)) (node (lf 3473729) (lf 909820589123387434) (lf 3473729) (lf 3473729))) (node (node (lf 35736342749213) (lf 9150611967044938924060) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 720650715021967368) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 7453178241490100633620) (lf 131407411962059) (lf 131407411962059)) (lf 3375473)) (node (node (lf 90068884532267570048622602) (lf 954865381221548084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8117504253868195217548) (lf 1103486374122078256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 206716307144792) (lf 6272613645666841002010) (lf 206716307144792) (lf 206716307144792)) (lf 125351036878859))))) (node (node (node (node (node (lf 286725) (lf 954863182198259723) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 116553870213172) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 1103496269726875696) (lf 5436465227) (lf 5436465227)) (node (lf 136905574121656) (lf 7674566195271317061658) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 647179) (lf 123156845395992) (lf 647179) (lf 647179)) (node (lf 11363716796102272647188) (lf 8634103147273783115830) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1794139) (lf 7453205256490795139080) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 828759099465662500) (lf 3408153) (lf 3408153))) (node (node (lf 10330573015638421454868) (lf 1053967664244621336) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 175926223028272) (lf 8412634141893413404744) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 666609716570521612) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 936849889374634032) (lf 3227973) (lf 3227973))) (node (node (lf 1297071879269629980) (lf 900814488306352172) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 44535120453641) (lf 1103478674856214536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690218) (lf 6272613642368306118676) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3539313))) (node (node (node (lf 1089541) (lf 136347495432203) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 1035940071326974004) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432137) (lf 1103496271069052996) (lf 14027432137) (lf 14027432137)) (node (lf 16040845503) (lf 7453376403172240179226) (lf 16040845503) (lf 16040845503))) (node (node (lf 1204243) (lf 954863182198259736) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 8633977048683239768122) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 828759099599880230) (lf 3277089) (lf 3277089))) (node (node (lf 981886983818403986) (lf 981870486713958428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 1035951073020133448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 6125039685380314759180) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 1071984266475061296) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 1103490769752735756) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927727) (lf 7453232284685629177876) (lf 7449927727) (lf 7449927727)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1117009263874179079) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 128657893703732) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 828753601639006240) (lf 3416479) (lf 3416479))) (node (node (lf 29139004497941) (lf 116553870213144) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629418) (lf 954873077803057216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422429726) (lf 7453367386077380771848) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 8486340029205837201436) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 1117015866581385292) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 7453277316283856453644) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 130857454469230) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642914) (lf 9150503889449974857772) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 101165808132128) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 909808494495481876) (lf 974899) (lf 974899)) (lf 819740897712504843))) (node (node (node (lf 1155085) (lf 1117021358502264843) (lf 1155085) (lf 1155085)) (node (lf 532529) (lf 1008918478931460150) (lf 532529) (lf 532529)) (node (lf 14967005383) (lf 5682272789415183171592) (lf 14967005383) (lf 14967005383)) (node (lf 3326221) (lf 7674755349754201849888) (lf 3326221) (lf 3326221))) (node (node (lf 10256524826167014998022) (lf 1026932871938015256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 123159932780608) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214430625952) (lf 8781587002582412951560) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3440955) (lf 828759099868315690) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 8486529214475047567450) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 136355080077512) (lf 5903633724897170210836) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359079) (lf 1044957172494745668) (lf 3359079) (lf 3359079))) (node (node (lf 3288653833) (lf 837769590141796404) (lf 3288653833) (lf 3288653833)) (node (lf 114912724082885) (lf 1103489671985922086) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 792716003695263766) (lf 958517) (lf 958517)) (lf 1035922479140667403)))) (node (node (node (node (lf 548875) (lf 954865381221548043) (lf 548875) (lf 548875)) (node (lf 128655344099490) (lf 126450682822708) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302214727) (lf 1103512762401538096) (lf 5302214727) (lf 5302214727)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 9961593105864873558022) (lf 4295393304) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 34638307581975) (lf 900822184887844922) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 7305649318299359805448) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 792723700276658212) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 6715389547731715719196) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 6272568601973985820684) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227975) (lf 7305793455477668479024) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 1035922479140732972) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 1103490769484300296) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 7231844334202947633172) (lf 15906726117) (lf 15906726117)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 123158724673543) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511141) (lf 123159530078260) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 134705745281094) (lf 1728595) (lf 1728595)) (node (lf 15973728446) (lf 8191264180520473935898) (lf 15973728446) (lf 15973728446))) (node (node (lf 10134659219) (lf 1035927976698888216) (lf 10134659219) (lf 10134659219)) (node (lf 828762948696850582) (lf 8043735281518988918842) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853205) (lf 7305703361494888349704) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 792724799788285990) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 1053928081825628188) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 8634103157169387765832) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 107764488273988) (lf 3391829) (lf 3391829))) (node (node (lf 29140078338083) (lf 123156845559852) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044945627757707400) (lf 1103473178103300116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040935654) (lf 7674611227969055965204) (lf 16040935654) (lf 16040935654)) (lf 3383707))) (node (node (node (lf 188423) (lf 1026940568519524363) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1117021358502264884) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 7674476113383164837896) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3547567) (lf 7453250305681208459296) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122309) (lf 136347495432216) (lf 46732801122309) (lf 46732801122309)) (node (lf 105016045559979) (lf 1035937872303685696) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321435) (lf 1044942874816839688) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 8191237165519779430438) (lf 3522861) (lf 3522861))) (node (node (lf 103914654638229) (lf 123155771818012) (lf 103914654638229) (lf 103914654638229)) (node (lf 125908377215173) (lf 8412697198885266473044) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044962122311188646) (lf 936849886958714892) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211615) (lf 7674755366246876266558) (lf 3211615) (lf 3211615))) (node (node (lf 125355869642884) (lf 9150539918246993887276) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173263995074) (lf 1103478676735262756) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13651122103079349665842) (lf 8191291198819703324692) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 981870486713761803))) (node (node (node (lf 9887797121270128132100) (lf 900805692213133336) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959857203) (lf 8486457137089800208438) (lf 3959857203) (lf 3959857203)) (node (lf 14899888326) (lf 6493929528659879837704) (lf 14899888326) (lf 14899888326)) (node (lf 3260687) (lf 8781559994178788212768) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 1026937269984591896) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1117012562409111616) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 101166478983210) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 1053967672163516516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545429098538) (lf 7674521155976508391444) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359083) (lf 127556637098054) (lf 3359083) (lf 3359083))) (node (node (lf 1400875) (lf 981884780365135924) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 134701315194918) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7453340372176197894166) (lf 8121147495) (lf 8121147495)) (lf 109955995041799)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 981894675969933364) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 134703731900490) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 7231889373497756303386) (lf 2007229) (lf 2007229))) (node (node (lf 1712269) (lf 119852807651352) (lf 1712269) (lf 1712269)) (node (lf 11437512780695877238806) (lf 1035930175722225722) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 1044925282630533128) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391773) (lf 127555698196516) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8634031099575349706824) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 828747003226963980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408201) (lf 8191237171017337569328) (lf 3408201) (lf 3408201))) (node (node (lf 3422871587) (lf 8043600165833586163756) (lf 3422871587) (lf 3422871587)) (node (lf 128106595147973) (lf 134705744773128) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 720657310145576980) (lf 15906676909) (lf 15906676909)) (lf 3473785))) (node (node (node (lf 4630683653) (lf 1053954470104891403) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1117009263874179124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 127557308424272) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 6493992592248802672672) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 918836583665713176) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 8412697184591615311930) (lf 16644513974) (lf 16644513974)) (node (lf 15101305037) (lf 1044931879700398088) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 891813892429758502) (lf 3457321) (lf 3457321))) (node (node (lf 1279039888305635348) (lf 7822239228152575868956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505150469) (lf 8043735291414593568844) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777123) (lf 7453223273088327909388) (lf 131407277777123) (lf 131407277777123)) (node (lf 3539285) (lf 108863999901766) (lf 3539285) (lf 3539285))) (node (node (lf 3557072901) (lf 8043681230626878980140) (lf 3557072901) (lf 3557072901)) (node (lf 50033081294923) (lf 1103472078725873686) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317522141232) (lf 8781442893991406600212) (lf 202317522141232) (lf 202317522141232)) (lf 4295163915))) (node (node (node (lf 4899151881) (lf 125359358771211) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 954863182198341686) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 6051198663690790535176) (lf 121510330785989) (lf 121510330785989)) (node (lf 3227913) (lf 909828290536620064) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 123158724673560) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 123158993141824) (lf 105015911276699) (lf 105015911276699)) (node (lf 141302345490641) (lf 1044943974328483848) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 909818390100131878) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 7527172387765978988572) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 1053965472334954580) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608659657) (lf 7453376395475658784780) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342687) (lf 891820484265033796) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1103496268921569316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795)) (lf 94562295316491))) (node (node (node (lf 13758734477) (lf 1035913683047514136) (lf 13758734477) (lf 13758734477)) (node (lf 12550856883) (lf 8412697182392592056374) (lf 12550856883) (lf 12550856883)) (node (lf 122059885166742) (lf 5903651732698609958920) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195157) (lf 7305658340891777351716) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 1026940568519524376) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211759) (lf 136354475212864) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772459235) (lf 6272559594774731063308) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 1044942877098541098) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1026943870812586012) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 9150639028225121796196) (lf 15503794375) (lf 15503794375)) (node (lf 131407546245323) (lf 828747003763834900) (lf 131407546245323) (lf 131407546245323)) (node (lf 3506539) (lf 999913472794493008) (lf 3506539) (lf 3506539))) (node (node (lf 58827831861283) (lf 1116992771199516724) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724033677) (lf 1103492970789290026) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693419988264583256) (lf 8191291199919214952470) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119852807651339)))) (node (node (node (node (lf 1335443) (lf 119852807749643) (lf 1335443) (lf 1335443)) (node (lf 11068262641749675245580) (lf 1117002666804314164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465229) (lf 134706147819630) (lf 5436465229) (lf 5436465229)) (node (lf 1153055660864929980) (lf 7453277323980437848090) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1450145) (lf 128649974415384) (lf 1450145) (lf 1450145)) (node (lf 105015777091751) (lf 8043681238323460374586) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7453232278088559411208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522845) (lf 1044949473765752868) (lf 3522845) (lf 3522845))) (node (node (lf 120409073868947) (lf 85766202359836) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 8486484168583169130568) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7674539165976971395084) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391821) (lf 909823887658270768) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 7379535393577343860780) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 1103473177566429196) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 828752501322055700) (lf 7449960551) (lf 7449960551)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 123159530078215) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 1053962166686400564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1794259) (lf 134706147213400) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 7453223284083444187168) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 1035930175722176536) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1117015865373425722) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 101164197281800) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397525) (lf 9150404801462079504412) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 9150566957436944203852) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 828755799320117260) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 114361558040656) (lf 3342681) (lf 3342681))) (node (node (lf 55528894275589) (lf 8633977040986658373676) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1103475377529241626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 7453367392674450538516) (lf 958563) (lf 958563)) (lf 15032582151))) (node (node (node (lf 106507) (lf 1035953265466703883) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 8043681236124437119030) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 7453151213295266594824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 7453340377673756033056) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 1117002666804314136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855787295844221082) (lf 1026937269984591936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1013431976714698912) (lf 8781559980984648679432) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408183) (lf 936839987864404006) (lf 3408183) (lf 3408183))) (node (node (lf 8117414157133615939732) (lf 8412616103305648078876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7822338331541218279556) (lf 1026943874973335642) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093924) (lf 1044946173620207628) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424613) (lf 936856480538820676) (lf 3424613) (lf 3424613))) (node (node (lf 15436529831) (lf 1117015864433901612) (lf 15436529831) (lf 15436529831)) (node (lf 12248998395249496195084) (lf 792724801734443046) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007157) (lf 828753600967917590) (lf 2007157) (lf 2007157)) (lf 981879282806915079))) (node (node (node (lf 112711552966797) (lf 94562295316504) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 1035951071812173878) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 6125039683181291503624) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 1044926384021225508) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 125359358771224) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732412989545260630046) (lf 1117021358502264896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 1044946175633473578) (lf 3506497) (lf 3506497))) (node (node (lf 35736342749209) (lf 9150638988642703196188) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453701) (lf 1103469878763061256) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 7674539170375017906196) (lf 131407411962027) (lf 131407411962027)) (lf 3408241)) (node (node (lf 90068884532267569981440010) (lf 123157785034804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707800064226900869260) (lf 1103489672657010736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303956185273) (lf 828750302701420570) (lf 141303956185273) (lf 141303956185273)) (lf 126450682724363))))))
set_option maxRecDepth 524288 in
private def p34556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421c18282b31cad40ce1248ea51c22378469e806302e20b0c056821503fa1b0c3aa8693022604bc04c8e4aa03b05c4028828f20dd1a46027901c81cf039c85a463f804600840e68fe101bd039e073863f1d563a9464f8e111bc2018c1618171015a1a4408980931c9604b46d3908d0082018c12481ff03fa063c0c98211038a39e2348c2c300c6092434887790d8207fc0fe818f032608448198e788de702b40b8804d0586092407686830dde0bfa17dc30505f519fe02080d88c7f0acc84d40e7a16a18fc3798eab1d4a327c7088de11a7a092403182c302e202b410a81fd0d7e1e3433f804d01ce03f476b463fa15e42d4030817121763aac7528c9f1bc234f412482c3009a02b410a863f03f942ee0b8806100a2094c85d8ee91bca0b0c0ca80ad217b07fc31fc63f0d7d42ee129805102e2018485c82c3032a07fc35f878d0cfe079c63980ad01d942e60f38ca6a16f03f477e50b59d8a42ce78690b183ce330a857ce1118f6079c70f50ada0ca07fa855c79f0dda0bf2832d0650d211bce1478de503ce31ca377c7550de51aae355878d0ddd426e782902583ce32ea345c79d0d1519a6032909b204a19a2854c0950481429e0588024a14b0a8c07850a38332072a850c1990391427e1bb84728cdf023c33787790ea61312828d05103fd122e2458f9ea13b19bc047509b880e023a820d04100dd1c6e38586528c8b01340328645211d1c3e3cf871a8cdb023c334866d0f3a1e34329870f00b200241b55099871a108a84bd04d031142560ff80110225424e014806ea11f101c0268313211d4246026908f870e0db2339c673011d423635f878d0cfe422e02680f901cd0b061608f9ea0d303e483450898cd2023a843c2c305f118e602680590c72194a842c04d01f203aa378c7790de1404e04790130311409e18784090c77005c04790270c75420e3aa86c2a0fb05c4030907c8e0f1e343835081833608fa83fc0af20a51c5637a8714a0fb0be408986f30eaa1a4a820d041011d41ee021822d20f3066c0e250778cd6023a82fd05f061541d60cc9030a0e70134035805920e3195c330506f815a03920fcc06303f141b60f586b70f2d41ae130830a8dcb1e943725069809a05a40c180e520cf40e435250658ef21b02831c72d0dea199a830c6c30eaa199282fc7930df541762fc87a38c121e443d287a2a0b71b5c35bc7850d6d17ee2f0843108fa17ea80ed01d0d7d1d0e3d28742a0b316742a6505784ce0c1a3c9c7950f2519c6338808e8e5f1e9439746e38bce09bc1424651860e1944371505584de0a0a33bc6770f3e1952829c2a101e1414604790270d791aee3ce86baa09f1e34355504d8d4a195e3c68656a097013c073504981f2060a81ac04f2069411e3d786e2a007179c14190030bf1197e3cf865e9f3f173c3048f9f0f111abe2e786af0eb541163cf86bca087059c097808f00da4106334879d0cb9191638a808f0c8a19ca81fc66d011d40f6047836d0cda40ee3c6870ea06f40dc04750398f1a19fa81bc66f1f8a039281ac08f0cda18fe31f867f01d940ce02181c48cf71e7433d5021809e4082818c29f03b140be3bc8690a05b05bc07246398c7219ec073502b8f3e1a32814c19b041d1c2e3ce870aa04f1e7c33550258c72408e3508184a027404c3505021815a407e047866d203b18fc33f80e6a03702bc07846818d021de435650198cf61e7432950178d461dc63cf86768d5f1ebc3c446438c861aba0e7c7a50ee1071e0e3801b039d405605b8128a0271e74334501183320762807c19903b51e0e2da864b8c961e0a806c01d004607123d0c7a10c11402e20d83fa8dc317b41a484bb08b9193e32786e09ffb3ff437146058bda18120d1c1a3034a1772326c5e90ab218022fdc44f0e6a17ec3268798a01301d420250078bde17da802c10d026d400e3c886d38f4a1b4a324c7930c921bec183500184b20c1a37bcfb90049194632886f69fff1bdc36ec7af0db91b5636a83090c921bea7fec7af0da13fee1428fbb8c123eec36a4ff986123fde37c86478c8e1e8c3044ff584da074c149478b8f16173a398c7950e611d063a087af0d293fce05e85dc8d1319343444ff1808e07227f7c7490eb21ba27f6c7af0e813fae34c8fe98f2a1b527f3c01f0042141a7f2c4bf00ea062c0b04fe38352082a7f0c4bb0b2a0d541fd4fdf803200841af4fdd833a066c1714fdb85c63f660cd820a9faf11b423380c09fab02cc06c4fd3863a0f227e8c31d07a13f3e05780d89f9b036400f81ca9f970b9c1714fc9870a335a7e3c009000a0004204838506d6039c3888fc58ef21a027e1c37b1f8314e42ee4fbf8bc614447dec6090ebe3eee3ca87a69f7306740cf85dc9f6f12dc2004fb58bae11c23a6c79d0e993ece2f4860489b7108c385879d0e49135e26d84d90c3d135626b84d50c3d3eb618b8fac9f630e547d7c31506f53eb61f383c89f57182418387a30f4a1be27d4c4bf05d6187a7d3c4bf0c3d3e961dc8fa3891a3e8630487411f3f1ebc3d04f9d834208227cdc3b90ae13e662f085f90a1a3e5e3c8875d8f4a1d727cac21d1f27182436587850f513e461dc84929f1f02fc0914f8d8bae07642a74f8b8bc217c42fd4f89887610f40124f8784ca16ea7c2c27505e20b1a7c1c1a103c13e06132821c9eff074c0f545f78bc217da7bec421168d) (ReplayFast.packedGroup 6 0x65412386ed0d821bc40f38f4d03ce078c0ca8de904c202646268c910f5604ac35186c3815e1b0a6f7c1fd0d7a023c1458def1ea302648464def832a091c37686bf2072079c6f78f4d8132330a6f7c1e702e202643798c728ddb07fc0fd82c3042a354a35ec1fd011e0a2c04886ed1e1a387c7748c051962093c161819503fe1afc3609039205e07947828e8b1e42010c0498e510d7a36cc3d78de5015e037406c82bd097a055c2ff861f0a3608dc0e347af81f21e7a376c09103fa42e40fe8091011e024c8588195048e0a2c0f38c8718f60c141618de903fe411437642fd9c0a0c140b582fc8cff40e4076463f81561e920fec08f051638447628ea51d560b0c12781710c7e34f433f821503fa1afc360908320721bc43328de9060a392c04c8c9f005201ac09586f31bc202bc36181e91cf11bce05680ec8c7f384476281711d4a093c1618eab011e0a2c0488c9f0de637840498e4b060a0be43d686ed1b4e411402080af03fe07f40c7801103260844012907d1cf204ac04080970c7d1eb60b390b48f57093c819463f803a18fa3d4c05f2081191620786448f4b093c6f7479d8832132a3cac05f20e51e360238fcc8f1705a48454785881242423bdc05f21251de602381c48eeb0e447e44059809a0162287c5e30a1d044e030811280df017c03741fb80c607ea08ac0610229045e030811686df014c1b7436d80a60db2035c05f00d50efe03283be86d7014c1b5437380a60dca1b8c05306e1075602881d481db013c07640e9809e03a2075c04f01d5039602780e4877b01941de406d80be01b2038c05f00e10a1e2f38286850b179c14242898bce0a22228c5e508a111562f2845488a71794229444f8bca113a141c5e7050507fe03181fe8bf317842fc45fd8bc217f2226c5e5089907f603181fc8a23178c288450b8bc6142a286c5e30a191dae3ca878a8ebf1e543b546b58f2a1ad23acc7950ebd1c7e3d2871e8d8f1e9436346978f4a1a5a31ec78d0c791cee3c6873a8cf31e3433c47198f3a422231bc79d0c6d1c0e3ce87188e031c0c38046eb8e061baa36dc7030db51b3e38186ce8d731c0c35c469f8e061a7a3a4c7590e911cd63ac87348e471d64391469d8eb21a723b7c7850ee91c863c287208ec31e143b045cf8f5e173a3b3c7af0edd1d5e3d787668deb1bd43ab473f8dea1cfa396c6f50e591c2637a87088eab1d543bd47538ef21d4a39ec7790e791a9e3bc86a68c131eb430447a78f5618223c4c7a90c1119063d386088b9f1e242e740178c82005a31ec63d002d18de31b80169bd30b0c0b8824f05f11e7e056804f20591b0e02380d88d7b059c863466b8bce4152303c0471fa9148e2f585228c0317a4300445f8bda117a290c5eb0a4114a62f585288a4b17ac29245278bd6149a232c5ed08c911862f6846088bb17b422e44638bda118a301c5e90c050bee2f4860681cf18cc30f408f81ce3b147868e231de601441238061032a0bec72f81671bd2354c10a812f03f61af4361879f0eaa19ac332808f00d6009c01480351e9a330a6f4cf0d012242c2349c1051ea10bee04c90b282bb165430f40e781ce057417d90c91c3e3aac7748d4700c205c412982c3032a07fc36187550d2637a2865c105030942561248c87212a3132864d0c52192423470850c9a03609240b882c30cfe03c41248195014e37bc0f386a398be04c4626467f80c634f46d38215015604c40fe906502250bee0ae80e705f6387c6588eab1dd201840b882c304a606540ff86bd0d861e7c3aa86a30d26024c72890c71b6602bc33f812b030a041478f50c780c202ac096811285f7057417d90c5a1723a92861c503004943060828efca17f040c77e50bb8dae1b2e3c286ca85f70574073809321760bec84650bd820a38b217dc19500c6092416181ff0d7a1e7c37681e702e2092417d8c86a177092464f8e111c9605c41618305216a406c6d350b581fe04b43468182a11b079c63d415d81ce057470f8eab1dd201840b882c304a606540ff86c30eaa1a4c0488d471bd303c403080a7015e044c0988db282bb039c1248de9211a026404890af2159056e0ae861d02b542be01e81e31d0542b680d8ef99a82393c70d806100a236b4018805d1dfe02741cf83a51df63be477a840907b6410a855c59904754236028824900c6065404c8091211a3474702821502d607ec35e879f0cd6023c0f18e0b1c6200f402e8e27813a0e7c71584091c4d425610a812f20654236124819501e2029c0578def210f421c097812d1a05421e69881311b2540ce03182c303fe1b0c3aa86651bde00140354def80c605c416190ad022537a61248ea51c22018c0b882c30132392c0488d3d042a04bc0fe86c30eaa199434990868d1b018c35386a30ef21e7c360868d2129039e0738de91d8a3c347118ef31bde0144123806102de065404c8e5f0122354c10a812f03f61af4361879f0eaa19ac332808f00d6009c01a8f4d9e92017404e83991e9e10247a64de99bd2387c7558ee91bca01840b882c3015a01441298195051e42f26f4c091206637a470d8de31a8202647279067860a04bc833906f81f63bf2833c171203a419c0c14de9a0de0acc6f4508780d60014089506f832a018c1248175051e02648378d1d1c0a085418281fb21561af2837c28f02ea06540318249058607fc35e879f0dda)) (q (ReplayFast.packedGroup 6 0x40477e4d5f9796329c0bd82471abe378c1509053003242b26afcbcb1a82329c6af8027006a3bd402e83a51dfd357e5e58d41194e078c7418eff007a027477d812f00ba0e948498ef51aab0f6c0364bcb979635540138de1218a357c018803500ba36fc83f8df5074a37c26dfcdcb074a36fa6f0cd5501f6336c07d80271ab600d402e8f75074a3d6a6aac195048e42fc6aa8d5f9a2241fc6818d578202356a6aac247032a42fc07d8d5a979706540b3824700a2078c8138d57218a355410a812f179607ea6aac0271abe344483f805d1a060e9401b8d549aaf0144123819503c6409c00281671bc2355c10a8f0c9aaf009c0b38d5f013a356402e839f1ab63f1c6ab50cd8976117a813c16700c242fc6268d5f1a6e00f404e8d59219a3444829805d014e409a866c09d1ab200f40b38061015a0174813c3a5073e35548138d56a18b3134639803120fe317a6f0cc4d042a04bc6f081faa17f04bc7e6c2151e513d460f88fcd1ea238127e6c1f1047a3f347274665a17e36b20f8ce1103e23a9211bc08f012208dc7558e1f1dd232c40498e510d22199404b8f1ca167008c0e546758cea1a840688183050642263698e618df20c1a348c0ff01f236cc83f8de48ccb059c3488de520fe36cc015812d0cca324602c90890cb11a461268195015a07947458f210cca18e40178f110a3a071c1088f0c8cff3ee40e5466587223c7a11bc091046e4312195c3911df908de04b832a846b08dc11a861e865742cc0ca80510122023c04981e303ce324463d8cd9190e059c3328c5f20fe31cc0568e6120fe31cc02182450d2207ec1088779038e19fc00f812b065519960b3812d0cca19fe12280630cfe07ec13081830d4219e438c50c9a08e1e82863c31506bd37ce08280f91be542e6004836a9b8f04146e350b383e23842858c7192045426e22580d2a1173f740e24e6d8256037a730c0fb19b537860b38bcba1121b02351c46d18e519fe822867920ed19960808cda847b07c40ca8245011e078c0f38de10cfe2f2c6988c871c7e39b410a803d03f6420c332823d215e017409583a500d600d4730467f83ce065412286a30132426c845907f056607ec639828b0d7e05bc056867e8d47091484581fb2106199404c86a2a117085404c8c4c9bc3079c0498de09ac3102c2068d611ab941f60818d5a9ac3189c6b04e699bb203f47345065820639a2737c11320ca07fa735c2bf0225399e733840d081639bc3138e6aa0cf3ee40e64d6d9ada03d40818df29adb35b407e8dc685fb0a8417e5055861e0db2819c593047508f66989087047a364a6f7c16f015a412a351cc4d0d46317c11ec03100d508e611e861b047137860488c869b4f07140cf858a99bf0c541cb83628f5b1c9421146798816103466e862719bd10762c8861e83e3023c20e8e4b2066327c75c81f101fe41f20f8d033193e3ae40f88d3d21160854097802920fe01ac6f08661015a42ca0f8d033193e3b6c75c81e91cf22fac122804320aa084413081f11b4e41fc3bc8de1038e007c056851b065604ac0ab815920d2187c1458dee8657037c04080971fc107c6026816700c604b4055802b0f5a060c0f886a50d4218dc32b8679061a0164069837d06561124764851d06c5415675c90b120ce369c83f8de102ce415481150679cf242c48338ed6a16b3fb424650678086059c81186bb03f6063c85a837d071e0e241c890671d9142d601580ab00b219543b881cb01a614742258ec8a1633ae40968da720fe37840568ed720aa194c858800703f61afc859d0390f1542c604b805907223b52857c78d0c0e036428a9095816a1772819ceb9212a42bc6d3907f20663782857c1011dad425612280911a7a08540978fd51cf200f40b38063211641fc02e8de1013a013c76a909300d6001c01a81fb1d9241141cc907708123b42849c0ad02ce198432e90390d160394089828b21230afc181508b9a7a085409781671b4e00c4035866321131a9c0c2507d9b4e03e483f8de0a0e714740e350679daa3b4428e83f720c30c541b05055815a19ec3c55041862a0d8a819c0fb1dad40b62c9823e9fab00cc0c98f2980d641840fd4f0d8d2207ea20ec245011e024c69e82150132327c20e8eb89df340e4825441d9a7a00a402680631df241fc6f082b302de0a2c76b80fd0f3e19f47e2865f0cb242740378059083a028476a4ef99a7a00a46d3813100d6198481c82b305160a846f080f50f3d3bce18d83190bb9388e0b987189bdf17fc15a47ab8c623eca17ed05301720b8c18141fd8c661344314408f811e0a2c0fe82fd1e1a387c774824f058605c40ca86ed83fe1b0437882fe8d7b187c108851b038d0bf635e81fd1bde0bf477990b91a82393c70d81e31d062fdc12390af20ce378c77c80af01b2037425e843702c23ee4175877885fb37bc0fe82470d7a023c14581950dda1b0437887ab05fa388a3d5c1fd011e0a2c0ca82470d7a1bb40f381e32106199436086f11bde40b43d58e571faa3ca2816d09519851eae81682150f56397c74c8f53025e00f4035805d006a0e947a447ab842a37a43d583050256421c7368e3f00761e3415e855b00b940b66988d531fab0c146f446ed83f61bb410a8d1c9bdf07f46f78fcd83ce02646534fc98e461e9a7a6c431065e1132356c6ad1f8a03b26f7c1fd0d7a023c1458def1ea2) (ReplayFast.packedGroup 6 0x134c3164de9840a0b722efc5df0f4d1ffe40b87ff1bcb09bc1664de380ca018c6e54dd98f261dca6e9c7a30bed372e27685729b8f10c42494d9380ca104c38c4d598032071269bc61b0c3a0fea688c4b10951334616182fe9987011c0e54cbb826601aa17cc249060a0be2653c5eb0395324627e8584990f092418286710dde0be2639c3d9006a01ba3d2c4b902c91e7e017838306da1c6e38d80588d471a8c78d838f1e1d1a8e1c183891e29199621f84a289cb02dc09044df8b32100a195c49d1f1d08de272860f09bd08ce01a83db00dd08be2c7823682a3048409280bf0945023e047822f02a23a9404d8ca70466430472742339dda026c6538bf7065607947418eff046642dc6f1432b813619946534151845e0cac6e58151217a3812349cfb90ef105466e5822f0f3e054419546758a0a430a0a8c6930cea1a8c83f81511cad1a4e34986748ddb150c2ee469399221a8c05780f105161a4c126819505861bb2349c6931cbd1a8e6f98e688ceb19d407f90648ceb371c6c9463f8a0e1772195c79f049a0654117808f1b9619d463d8c87065631ec051863e8cf312f430f463f9976336431f8cc3049a059c0ca806320fe31cc0568095189a04bc73782bf06060a2c33c90348c7f059c0ca80510f2a102c2048cdd19a21a8c0ca824d058607fc36086f1015a0a3c3d281811bd10cae643816718be0cac0798dd30c7d327e26884dc8f3f08bc33a8c9f1b96392c0828ed686430a7418fc321063e17723cac063049e0b0c82846919de60d7a346c43708b918fe661863f18bd0cae62f812d190d08be346808f045e0cac34846c388621232195ce1b03ca3a0c77f80950146350477d80290f3e344477a851d038e0844195879484671b0c02380af01ba12f40a782bd0bfe10dc30f8fb904661de23cfc12f013e393a348c08f045e026c653422f8d1a023c0ca824d0f3e08bc34880951a3a00a469b46919ab2059c0b781e5012a09340ca809f1a621a446ec4d59849a065402880951ab135861cb837a9ab335640318671210637926acc0a31ab235840978dd99bb235f26b0c0a3013e399a6accd611ab137d62058718845f1e7c117808f0d1a025468e8029049a065469bc0a31a6e016432986bb1bcb07ec6ecc21104d134de71583911c5918e631984d10c5908be3cf868d011e025404f80a3045e354c72f8f4f025e34447a48195049a35f410886391d3241cc7a94d1180520e341ed88c180b241c4036422f992209340ca82c303fe1afc3609039205e1a9c0f2901d045d1a468438d371a2204bc6ec422f8d2237d469b8de5045e061472b422f808e02bc36180dd056612f414e816105ca186c1178da7118134de09586c31a6e04bc71f4df59a2237646f8c12f03091a468438691015606146c94de5830a38fa6f0c5910b152f2e7ff83068f3f1a340478bcb0f3e026c63d479f849a065404d8095013e028c6268c8719b204bc0b3879f1ba731cc65d907f1962317c15f80ab1cdd1e7e0b3824d032a018c02880ad1cde0afc181828b0f3e3f1433c909c9b5b19ec8114d3d89ee1482658c2a106052f2e346824d011e026c04a809f18f6330c6438c4d19220b0c0978bca992305c40b38e5e8d1b023c7088ea50cea327c6588d3d005236b46e58e4b02ce1a341288edd01463b54648837d071a0e1c76d8ec91da20c546dfc53d06f51a360478e111d4a19d464f8cb11a7a1a346e58e4b02ce36b401486391cf2028c76a8c91005201341be838d070e3b6c7648ed10096147418a8dbf06c219741e9806c9b7f018438c840d08163b743138ed88d1b3a947088ec5049e0b0c0b88dbf0d1a372c0c28e4a9b97027c0474dbf9c2232c469e808f1b5b04bc04f8e4a996302540474bcb8d1a061235ec4bb0c3d1a461618171022519d604d808e8aa310dc37041f1861e0daa047c08f1e0a023c0f88eec847b0a9c2ee423789ee162a0f8c08f1c4207c40ca8247046e08540fd908300c60144047823d02ce04bc85f86711afa009c01a8cbb1e56027479d84091e660e6402e4237811e35340f8808f012240920a8c1051e79023e04782ef046e2f2c7558e1f1dd2300c6a3824d032a05447288167025e18e4745855119621a440148d7d0422071c790851d1e223c7c1c780590cb21a9c7d581828aa3351c755824d1c3e394409786391d16154483f8de50cea03ec78f4675807a027478e805d025e059c8498675006a3c441cc8f1f1f8e3c6233ac06b00da08441ed81c5038e3c4400f834f01b915466a38eab049a387c728812f0c7236cc0ad80310aa2040478f45519d5609340b38195015639bc1628e8b007a0bbc33a867b0d7607ec10886bd20963794829887900ba21ac00f81d3039221dc2ab83770b5a154235ec28b054203946f24639842e3f520a8cee91c3e351c04c8cb10c7236cc0ca824d180a07947458f21008e0af485785ff0256053c0a886bd1af918e631c81031e3d18e61268195026235f410881e51d163c8460286391bca0a84078801f003202ec05c81c90a2a177231cc0ab02de3c7c014863901423c7231cc3910c7135f60148f28979708dc04781f100a2091c7a88bcb1c3634740318195042a07ec8228dad1afa41fc6e9816920ee42341238e1b1a3a06546d68d7d007601747138e309b5b04cc0188fcc9797079c5e54d5f84de0b1a5e5cbcb1abe41bc6f1907f1b5a))) (q (q (ReplayFast.packedGroup 6 0x311a36ac6d50dc5473e2cb861ea39b0acc3d551cb8da61be4754c26706151e7e187879e8907196439e84829cef39dc0f48ea8a39309b48e1c1b92385471e7de9050a38b078c0f28cb4a38741448e0d135050546fe0f381031b3946f663780f718b546ee21b847298e332fc07d8c70a37303cc6384d6ba37203e407f8d6aa373362c07a8dd68d5b1ab40ea4cb783c632da832c2eb20c946de3188600a36b12cc30f51b3a23a1b8a8d8c6310c0946be02b8c82a35b079c0f28e86a35713d42a751a98cb21c441c3836b0012016217cc16b05f1469e13b91a585ce0b7a8d1c30f07020daa8d0c0dd01b212f422e519f803a008c8cecf8908c1466e2a0900ea3330fbc8cbc31707914656125903e893b12740945193834607627d3c2e91f4d1bce0b786f2a323013c0bb8670a31f110419285dca31b006c06c518b862e01240125189893e3f4a8c3c24d03a946161ad80470a4d460e85e85dca30310ac26e47a585d605843d280b1025142f62be832507953ec626881fd0c7218cc89590bd09ba406c15384370bda11bc22e86ed1f61138e0c584e2a2ff1e243b7856ca2fb1dbc3a3496b8ece1b4243ad17d22fe21d4065896aa2ff031c06688eea2fb226c49580c9146145ee3c8875d0a1545e621b85dc9e9f00ec02e47338ac21802228c3330e6611442e485cd0a1e44d414247338e661cdc3b086db1e9d45de2e58286a2eb0ccc8b9c4ed0a15447e2e285c7223d138e25c84e2a2e310fc2518f7508ed45be198850aa2db171c2fc516b8efe16ea8b4c3c50805455627a915487cb01a43c4872107c9459e2cf84ef0ad94596175859900fe08fa8b1c34106a600928b0c0450101457e0d691298bce44a28aec7590f01456e27a915986ee153a8abc5e10f4545562ab8520a2a717cc2778f9ea2a30bbc315514f836a14428a6c2ef21d9452e21085b2a293093438c5147862618ea85ec4372179451619a850aa2871cd42264401897e10028a0cd8b1aee04bc67d513f8da61b8a89ec2ef0c7144ee36d879b0bed44e62ce862aa26f17c47cc51358ec21b5a899c26d018e0a12898c26d050944be36d879b225b17c42fc500384da400a895c4b51db53d4e7a98608a2533eec335512784da449614285e71f75448e218844ea2430ee42b9511f889e0a1488ec6db0e6d446e7dd8282a233130c24751178a6e177288ac41b22271e2432585b2a223178c3c1c7830f11443e3c487610a1544363b7856ea21713d42ee51099cbe15ba883c7890c9616da882c4ed0a19440e177862ca20313442704ffb84de3fea838c02900b241c43bd50ff85e23fe268fc133025a347a87ec64b0f113a0e7418640a1f73c8422650f98bc2374a87bc5f121e543d636d879b0bf134d60988d34a1e7178482e50f18342076a877d01901c943b60f990eb8f42411c16350e9834e06a42ee50e7862a3582872c52f06e1438e1e583d109621f9a870c06508221c62075c0fd01d5437e16c81209e5f3cbc1c68f3ea1bb066c10450db8862123a7cbc5111f2e17e286cc4ed0a1d3e2e3d18f8aa1af09947d550d59bb215ba869c5b51b6f192c3cb4db39b6636dc2b58daa8e371c6c1b550d19a0e03f4676473f8e7e196a867c2b31f65431605080931a09430e02380dca13710c47d24037806e426a860c5910b0d034e1c7844b01a6016285fc0bd05ae19de269812881a719dc06950bd89a211c285bc0bd0251407e027901ea15f012c28e81ca9df305bc77c868f022542b60258024a12713fc2ee508d848a064c10981faa10f0b64181507385b20822837cfe90df5419625f807f02c94146275850ca04f12d422e40e18162048206dc0e10032036a811c5e30f4d40762ad86009fab11742eb85209f9b182437582ca9f9310e422e4fc78bca1e227bac31d06f53d4e34f813a9d570cc47554f518eb21dca7a7c2870b96143a755c4211bc63aac1ef43678bce1e221aec35d003a0d9a7a4c7891e7b192c2dd4f33808a0fbc18b835e9e5309b436d82829e431cd43d34f1d895e10e422f4f198e5e1d7428585c908993c4621c84629e1b017c03188509dfb0d542314efb8f421d9c2b84ef5869e3bb621b84609dbb1e243b785729db710dc22f4ed986aa149a76ac6e71fd21b8a768c2051f953b2627b85849d8b12c41e284a29d571d9c38e4ea589f6009274cc7350f3217da741c731089d39e61a584049ca3099c2dd48658b86142a42fc0d708c5216627d84f90049177e2ef863310b1210e2f08646902f3f241f047ff823a1f9e21f84a48bbf210c40b874b0dd61d1c3b786cb0e921ffc4328de310be177c2cb8e790fcd210e40b874910b212d442185e50f4d1ffe40b87470e961bac36587490bbe39e42c987e68bbf017c03185df0c3e1ffc72887e68fff018403182e70ffd39e640b87470d9639a602f80631ca3098c1104e4f85ce187a428c2650441205e42c8e4f1ca2214440b88430bca216426786290b3a39a2737c0cd027539a6323877f0b66399e20d84dc9cbf1dbc3c4481790b2133c21c84a5094617b4030805f00c618b431482ef0b5e15f42bb85810bba187c16b80bd102e0484165814b0dd62e843044e5190b2393c03080651b8e12442498843098610bc23784dd1f621172727c06100ca12b425a88511b8e210a718d0470d2938b610285869c571a7c3044e278366088a702c5e70f4209bc82382cc9be7) (ReplayFast.packedGroup 6 0x439265dc633220102b60568ef890c300c465d479d82f21e72370c4b30dc1214e025923c877b101c1de484f8062483a41bc4bf23a91ffe25987fe906b02dc07848258a5e177a40bc58f1d91200631a8fb28ff715fc7f147e58c6218aa3edc5c909251b8608e84a68aef1294267c5db05c50f8603080631bc9087e10f83e10dc2130c2bb85e700c2019402f84cf0b261fec3c487a10e423fb41f184910fb60ca419a88531d1621123f0c7771e19133e26786e1098615dc2f3806100ca017c3bb8f0d0fca1e243d087211fda0f8c24887db06520cd43f08e8b0fb9133e37084c300c2019441285930b1e20043628fed0922207c26787da87c30f8410f480180be018c3eb87e910450f8637087db0aee179c30c860d00ca017c3c487211cce0f823fec60d0c511fa60de82228fcb1fec3f2858f0fd11fee2cb859310c11f6e2bb861900ca017c031885b0b26163c3f18857037a088c36486c50d9a3fa47f6872307c60ca419a88410fb6118c06182888fb70184032842f0872124c42646e18aee1b842f3860d00ca018c3ed8de30ae215cc2ce85c90c521fec2618fa5109e133c42b47fb8c1a18a426185971f4a1f8426787e28fe7155430047db8bce397a370c5e700ca018c77d806500be018c7c982210b62205a2bbc5e700be018c2bb85970b2a1f6c37087f19f260882370c265103515de2bb85e700be018c41a85990fca3e4c1108265104515de3f886e10b2616642bb88368fe3018c02f81bd04461dde367871d8bce1822370c7db0b221fa42bbcde309da1dcc3ac8424892b09dc15544258372143210fc21f0aee10943f8806500be165c2c985990ffa200475587f2884b087c21287f30b3215da212c4250dc21ff410f806500be0f8438e87671bc620042c98576884b1fec20d84250c32183424a46e1843e165c2bbc2630fa5125626684dc884b087c032805f00c61fdc21287f30aee1d1c39083e10b6212543b78ee8892b178c24a87a68aef1fdc3fd8e810fea1864306806100ca124c248842f0986409c26e839508dd125621287f30c32019402f87230e9215dc1f144258ff61fdc74087f50c32183403080650b2a164437084250ffa200421784dd1bc6130c3bb874909293a0603080651b8e1d1c3b78e8100c201946e387470ede1c8410f805f00c60f8c1f083350b623ba63fe8f9b0b1e2002740c7f30b2a16443fe8de3100115de030806506520cd43fa925d08b9087e3068e81100615dc40085930b1e164410f87d30ffa1fcc36481b50eb24144288925b0bbd15de77485770bbd3ba677481cf0efe167c2da525d885e10e424987f68aef3ba43b987591d02200c30685770fa6165c2cc87fd0fe613b4285925b866219343f84ee99bc61ff42cb85770fa5087e02f8063043d3a2e21c9026843f164c2c787d30ffa06d410f4e818c1a01840328e8110023a2c3b98777039e1e4c3a4877f0bf216d42e2859d0c52134c26184950fed3a2e032805f00c6378c2b987fd0b86165c2fc87d30f221b1c11045778c1a017c03187ed044215dc36586fd22a20c1a740c06500c6164c2c782690fa61ff40e381b51d0215ec745457780ca017c031859d24b61f4c11086c50ece15c440085790aee09a4774525b8b2e164c3fe88011bc6073c3bf85b4a4b306d48285257803e00640e5466d8cda000c007871aa4ab007c17282dd03460ba421f8122a4a706640ee5251863e0dea927c00f06d537666ec85f6a49b13dc2c785229b6f16ec6db85fca497176c157436f861e0dba924c5810b5d461e0ca9186a48f10fc269846ea48b134c3f34e098c6618b269ac04701bd34866908d351c11490e25a845ea423028c04f8236a3ef0e1c9084fdb89ea152a7b7c2e3044e3f6a3bacf6f19ca1dd46744f6fa3ee3dba920d15d0b69127605f849ca47f187430c8203048148f6113851d0393066c0e4523b8872129291cc5dd1de648de2808024877b0c441ea83bca46b06841054e89817e12840944e779cee079c7445233816e414a495c5910a060f0c2c24917925624340dc8916925706cc0da892aa463007418b91a0a45f02bc14e80f0a45b081411d522b8346076a914c38b07b6102426d91a2a44f0c3c20482330cc2489681d836aa2f717bc275917b0bf1488e25f8164a44312ec231444d8862113290fc49f024548760b4901ea43707142934d21826604b46904c9f8c66327a90cc5db0561485e0b480a98152412a90ac1772095484e25e8464a4233d641c68f6c82a7054c30f4e8983ca3a22907c13300d9483625e8edaa417175c231520989761192903c21900dd48163cb85fca4071c0418352018f3617f28ffc2e9024547f636d8288a3f7176c23b51f9870e3cfa79ac3911e6947de1c483871ef147d60de828923e744d428851f1870232ba8f7c437204d47b687a9130a3d733641ec8c4ea3d3047413b82dea27744ec37151e789761a328f2c5c705093dbe7b683911edd478e388903b1f8a40fc005904aa3c313d42914cb78bae11ca652ccb71949477e2b3856509ea149a821c06120854776275850aa3b71b4c14451d989763b6a701c1e51b4134be8ec8e03026234ba8ecc133025a346a77ec43709763bf28ebc3c50b0947562cc807f0809474e18983bca04305bc81051d18f22314e3698282989306e43354c47988e3154622812f18a5311e6238c49026231da623c133025a)) (q (ReplayFast.packedGroup 6 0x11a42ee45bf96722d345ab83b90b7d4e8e217910b8bd6442a6e9c6090db60a0c2e38dd2a437486c3ffc4d30ffd486e2ca93a30696486c25f93bca7474e8c9d58a48a7474e8c174936327724eae9d684bf274649149dd82e926c616549ca93c9068a4eac17793c308f24e9456589b90be2099432453c9a672422c29353c7868a149a9dad3b512094f1623c93bf88fa235a86ad0d50bf14e8e174811d27764efc1a293a306524e549d693c527724e9c9878a40a7734ee454153c5a75a0ba408e93bb277e0d149d19395278643dc9d253c38bca43929d6d39516b228bc88dd3c10bc24eb488d53c18b8e43ca9d1c2bd274529be2f885ef14dd4efe08e93bb0b2a4efc290852909f607129dfc11d277612fc2ca91df038a008c9dec075270d48b625f859500f648b29ddc4bf0b2a007403d8359270d49962f38a8316e64ea49328b74a77309b42f389df276f06cc88d53b588f62caa9d9c2631e914ec6131821ca75f09b42f88292a673176427d9338a75b06cc4e553ab85d20b7c13e9392a7532d942188b58a74f292450c8479145d4e96536847914c14e8e1808495246a4e869c682dc9e7b3cf43cb50098142402290dc023003a13e490d539f88fe28629cec4ef0b3e15ba9cdca39144a3e4452353998bc243929cbd38d05bd4e569b6835b068e10dc9aa939385d24e349c8c025271f046499c5375a6ea2d929c6c27d04fe00929c5c4fb03554e260af809302c54e1e1e88402a70b025c201538384ca0c1a9c0c27706024cf4158537f8c1a18aa9bec2dd0ff617729bdc7a11fda3e429bcc5db06020ab29bbc31707954d562f59354a6eb179c5a38b2b0f120ee4390937388420f729b8c1b305054dbe08581ef0b7d4db625e868ca52b165494a536b8bd616547d35369a596149a9b3cfb903894d9606691fca6c709dc18082dea6c307bc9afc27706020b72996d32d21f14d760d992e6a58717c4961535b8bde41729acc59d0b694d5e012827d24714d5613e84fb0bb93f262578fc8a6a7086414443cf862e0f3a9a8c6310c514d3e21b846e98a73e643c885cb18a54d362e391c0a4fb49f42fe534b81863b6a9a4c0c31e394d1e2f38e2aa68b44d4828532b837a4caa9a1c1b31efd4d0628085dca67f015c084533da46a0b7299bc5d7266d4cee1ab8404a673082c171533783ae154a99ac5d905b94cce13b8e80a65719047f48759050e4cac287533180920d82997c20104814cb62e391d0a6570ca40618462a6531d7c2995327895e10e4992c04b008e118a991c5e71e514c862f482770bb94c7e7f492e6a4c34984105531d8bce191a324c6490bf14bd613b82e4a287096497a4763a2e6450c3b15009897e402298dcfbd22e54c663aa8712a62f0cd41998b0a889f032c227526189f64982985c6db26153c4e7898ecb03ce332298ac5e51f414c4e0258362a62305ec11b530f886243ea78cc3351e314c367f4930b8b8e0a0a984c0cb223d4c1e0f78240a60b06f495c530384d60b8a228c47b08a14c063ab878e85a34914168862c93eb17bc4fa52ff8bde2912752c5290a460d64752500185de400297ed13505114bee380906aa5f312842ee50fb8bca43ea974ca8325d2277a437c0cb10dd41be8378288a5ef09647d552f582f60c2a979c37708dd4bc60c08898a5df178c82e52ed8bde17e2975c04301014ba60de92e784da0a0a972c44b21b147f68fe8608a5c706f414452e18b3a152a96fc5d30c3d3ca67948608a5bb3e4c11152db819a447a96cc26d25954b5e89a8286a2d3096411d511fa23e45a296ac335019a4b4e3d38fbb050a1cd4968c5cd08a54b3e4b58572a59b17bc8f652cb835a0a0a964c09104854b1e0dc9050a58b0c0431652c38bce374a960c27721254afe18e83caa57b16748bf52bb82463f2a95cc4ed256f3ef4286517f89da45fa95ac4bb07ce117421d843907a14ace0c088fea56349f42fb52af964a11fc47f50a788ba117c18b90a6a55b00841e8485f89760d5c42f52ab8bc2178c52552a98c6218b2953d1df0a514a96010801d01b94a8e0658284a54317a431a861ea0bf417c2fb45fb819617ea94fc7670ef93ff6180862e9ff73ff46af47db8bce3fea2dfc7db0b7e17042b9929da2fa124a3edc7a11dba3fb43ed516da2da0b3294dcfa11b8d45462ce9150a533083c01183d09bb317bc6ec9166a52f11e4594529586964552949c0b7024545a62fb87910da61cbc8b451d1a3a217f2948c7910bf94a3e32386410f223fa48f2d1e50bf14a368c783d0a51738ac09e528989d6443a943cf2108a51dce2f98772a50b13b421252839fd20a22940c4ef1db949fe0788476a4fb476c3c8527b804a09fc93cc4430bb949de78c8790a4eb0334065886ca4e703bc060c443018149c602581caa4df44c4936d06f06153cbe7978cbea4d73fa43a25269803a072a933c377248d49961369152a4c737947fe866aa4c3066c293525f8696149a1a6c34d080949761ac925b8386149a3b9c76b0ee548f62f085e5146d48b61ac8404a41f06e47df52078196033443951f784ce3d22880c5e3220147560d0820ea32b02c406f5169889e1734142510189da3b727a9c5e5019a3d4a872c7a30bf91e9625c87a48f2b05c43ca4fe380be465277cc40b099133461278cd09dd3106c8fb4ec98b2648b2755c033240d3a2e25891689d0317b48bc4e5f882e) (q (ReplayFast.packedGroup 6 0x48e48bd8a44a5cb0d0c23152e38ff6292289bc0c3226d47967408437097a17b4174935f241a06a406b845d1de64e4a287c4bd0bc606f432087591fd20a2414180c30b96143c231513786521192833c3012679374e025906696df019c1f14af586ee0ea22fdcaf5002e374c5a98a4316de178417487ff16be10c489b8a7d06024d8c9af810b03de23fc9f685c30bf544de00b85e1035e27626e9caf5002e1fec5b84af5a26e4ba42f18af5131a191c32087911fd24794065888695eb44dc97487ff0bc60ba457a92e3148e06f46e9847d12054b8e27685e30c8e19043c88fe90eb24b8c51c843127ea44b44f84af595ea0bbc9f052e38bc606f497192e51ba52bd62f18af5260a282a9e8d063084544de5ab89cb25d20ba456e8a2f037a44dc536935f03de4f447c052e98ffe1fec5b293a927e61fec5ba82e9149213b42f186411fd24ba49fad36326be042c0f793ed8f4e1e843a48767091e4fb42b753f38ff6178c1808a491f764ba29f8c5e321c9408e3a49022a7df06e497352058ec2481289bc4ed226d4fb6261859d0c5d447688e8452a7d72d1436853e9866a0ccc58250b5a16a1d6a9f3c26d27cb4d2c89244518196114299ec277267a1252920c267248244129f1c7650eba1c043bf9265a4ca0c1a9c7c2e9003e4e3a9f0c5e321ad4f7e03d922285f70acc17d53dd81864492951c26d25454c7e0de931e82bf042c0af53db85de435a9ecc2670b694f5e06591fca7ab1be4835450f8652143a9e9c4ed0add4f3e0dc93cea7a3441436787648fe309943f853cfa5ce44d488253cd8bce4a028e0d1c122094f2e2f381bd279319047f48759277b0a0c2e5850ca7731c1418353b7a2ba16ea9d1c64724c30bbc3bf9260a73702640b2510d8f1213b4886539589de17cc2cf938183a614ca9bac01b003e03729b5c5e326354d661dc83dca6871794320875922e94ce619a9172a613032c89347fb8c6217a43fd90cea607178c98252b98bc64ae23b1c3350ec54bee0af816125c3010406e51038a42012c0e240178ffe005a067c55b236d005e067936b0c62005a382c64b0df9033e9ca8705019e291c51c8a25145e10c42f29102a58711ec50c5103931a18c4505826522054a06323877f04ca3eac932c2ef24c34d643f2521b8b3a130c9a8515984ce36da881c6471f4a1be42619103060d446e2ce82ef0fc9436e13389a8a0170ed48055007a5f618227cfc2630b693d3622085dc9d3309943c14b459fda123a5a1c04502c5299e8b18520908309ac965483f84ca16d2382c705019d1dae1a985248e0b46dc2f587fb0c624dac2f3855b0aaa1c1432386b30ed6173c323877f1e9216d4210859f164d1dae4e28a670ed64d0c5a147fb8c620ba43bec27706024e049af92c50fca1fec9d547578eae1df23b5c26313891c164ee8b4504c6156c7a484211651173e1318267135d16fe0659124899f032c144444d8aae153214bc43f0bb9033e3ff8017802e28e400b8a492436005c9ca923d052e033a056c4f501590a5e9ca82e9145e10c45238a2507721e9c3d08fa50e921d9c261939b02164ce49b182970b9e11345224017a436033c00b84cf0bce275c3208fe90b7e4d7453d45bf8bce275c3c486cb05d24d7c57781ef0b7d18de1bb83b0899f4e542678b750862179c3d3874905d22d1c9dc8fa50216130c9b1844d24c9133e9ca8b58802f005c2674193832618f435f81f889e7183429444cfa72a2d3447a811388fa4c2200bd21b019e005c089443589ea149200bc4cf0862179c17487a70f421d243b3843507723e947c884c302164ce49b182970b9e005c22689da852f170c2f885ef0ada29fc2ce8557015b0ddc2a540178bce1e9c3a484311f2201840858fa509860ee43208fe90f421b74174812b057e17ec05685cf0c6e09b47cf8283224a0a5c27981bb00a2005a31bc44d14fd173e27792810b9e07bc98144358bce19047f487890d96271421a89c505d24d7c0f78ad70b7f06cc7c044cf8bce2d143d387890c821d24365864b0f26133c8968a808b6f123c278c4c30c59133e4ee843105d24d8c9af810b03de371c24784c315ea09947fe82210b3a0f5c2db444da672155c1bb854f08de48d42674435a6ba299a219c37725c10cee27a855722b106be13693b682274e542f3837d05d204ac28482bf108220fc4e58b5716720ee43d386410e461d247f4811314da09b42f88285050606ec0d780170b9210cc21a8edd0c6e085c382833b07c5005e7d2876b1f2205cc27880ab002d044e9b1935f021607bc2df40cfa436033c9ca9007274e289450c89f1149228bc0898a38819f401c90d82bf02564e54067844c82270cbc2f88112819f4dd42f386090db61e9c3a48f4d08f24a5c9d28b05163626e44178831077209b42f884311b8e44941418fa51f3e02ac06781af02e613c400b444da72a179c5ac8a6d0be24172089ce990899005e089902f002d3d362f387a70e6a4b0c5338a611e9a29d2803d21b22364e549d3923d04ee0ba49b1935f021649842618a2f1f4229043d190069f433e8486d50079446285c197900721f64e8c51e511ba436446c9ca85e705d24d8c08587a70e924ee2930d2c50c1a49829dccb4727522d947c88b74a6eb2d1c5958b75065e4dd29b7d36f26bd4986930820b275b006c011835ea237446c2f393c521c9446e9ca911aa757) (ReplayFast.packedGroup 6 0xa403554d5a12a0362a69cfb91985534624f919682a30b640a854cf890e465aa66c1a1299714fc0ed54c9898a029ca63c487024553168748208a9871a9c0c4436d8626103c1b654c180520162a5fc4b509cd52ee00c94baa97b018c0308d14a97700841b0541180460084a0847098e12199aa5cc03d039607142cb8520a96f0bac2c9940ca96b18d427354b383420762a58c03b1f9d52be01d80dca95b10dc23854ab870a108aa41c58f290534461e28d10a95311f487c4feb9fd64012974c4af2489314e62985c325d1314e62985f8a94f18a4a52c4d30791528e2ed8470a943221c23e89caa93f108419885b322ba142aa4ecf8908b9526e1e384a2a933110c23941bb837619aaa35c4ed0ec21dbca35850ca92f012c6ed54958c6a1802a05c4d3281544362f1910ca92706b41215397a72e02dc01241558a5e3ce20a9c15502a5524623390e8a91f150487351a3882a468aa46c4092345522e207831306d552261c783d9118106a6106820903521612a43c16d2195521605b921e81a700ac069548389ee161a91dc4af24751c5e39787169bbb03e46ee44f185de13c2a40c34f0b2e4552a3fc65900b151f627e8e2ca8f73fac09b547985d20b7aa3bc3b50b0951d62c083caa8e70334898547184de0b22a37c3831ec551b62ec82ae852732642978cb884eb09d41788292a8d74f4c0d681ef047537a61738de8a8d317bc87954678b2e482c29354659c5a081499a4e2d8b2638b2a31c2b10bb611caa30c34f22a950ee2a481da99a305c4668521781e6485a26fc07f09bd4e4e2599392a4bb166492e52998b024a6276cc5951db13b261738ec89d17164474553f389664fca955c597287549562f392aaa4630c8c91851e384fa495281bc04f206d321e0b58c86a37f013c8f143ff83ca46fa1fec3ff0c320ff28d4c38d0f1700bc02c471b81f246a41c38fc50f16004c002871aa8bf0184810545d807a1bda936d26d0dc54d4e32386410df23fa49a9830aa8b7178c3234fb1896a3ec2a2cc4d1046d515e17790569e7b099c79e85f8a8ab099c7d55453819a1b8aa28c04906bd513e802944d9fd61b8aa25c63928930bbc7fc5447807e0172a22cf9d0aa5510e077837b08e5510607782aea87f508c93c543d8862114a9d2d3a5150550ee27d81c10a4550e60b281610162430aa1bc27b025150d60128119272d46e665f8e9503ca3af210ec1f3043935ae6b58c83237231724b5c1f3285225ac2b74eeb868e10ec2314e85886e217a6a4c1ef1abd350e30881649a7334e47758d49042e3a3a69ccd39042608646a14d399a7208547425433857a0aaaa12d423052d4fce08d93f2a20713dc29194251e3f012c2904d55806a355276bc5d9033a440a6acc01f1ab1336e76b8cdb03ce3c7a6edc317004935c65508479156131d61eb904298c731d46cb8c6301f235c263ac0f518ea03fc6ed40f581e603d46454a4f949e2642a18c323079148f62f3923ca85f28440d989b2a827508c2ee51ad80560162646d413191a46b473a542d84de43b2a15c1b303d550a60d9866a9ddf3c2474a82131ddd509e14e8472949f280c0f98a4ea84b13dc2c590790a45508e13c9424a81710fca055413a846504aa12c27b00494efe9df8b10a76b4ed45ac542383d2078c64c542199823c2ca0fc1e71d815076221827b0bb9506e25e8f89004a035422f541980fe1002a0bc5db0555505657b8add08f22b2aa09cea7235a32aaa08c2811de519b6029866ca81f012406e540d89724a8284ac0b3212939e625f8e7889bf12fc26f540b8966128aa04c441064d501e2ee80b908e51e560ca8794a80b099ca01c4211e9150060e98b72a7ef062c03987a4a7e7111c25253eda3b61dfa2bbc2eb09ee164c102858727da047425985770c4e0b829f6c4f70b2608142c3858b27ee0f2418b852127e63f4c17585ad00e608fc04d80a3239a4fb29ffc5e70f054ff62c993fb85d64fd29fcc26714214fde27b8593040a162c175807f097e49748b283c30482070404f8025023205829fac4b901cd4fce10282eb26bd4fb61d58564a7cf225423f8a14936b26d423c847d110126d64da847f11054f869c7801687d70fac30f51f3a3e60a0a9eec0f108e54e4e08e84a8a71f18cc25c84290316139a9a6c4ed0ad94cf600b932b860218e296bc32922f54af60da8f809f230cd47c852398b3a07f2897c63509a244ba8f2c3b922fb178c95e81fca29f06d4920512f8972062c2704b45968a1e8286cc6350c993e461998b0c8ff70ccc8a745fb8662453a287c33506662c0a00bc50f002e1fec5b885fb04ee43dc53e49dd897a117a2fdc50f002e17ec52189dd097a4f9a7c5d17d1f2127768f28a7c8a1f1fec287826b04ee3e2c5238b7513ba2a040de912f05053e2e287827f04fa09ac2ed85fb097a48e47c5845f08ba030c06b832925ae4364443802508fe0cfc4dc52d78bf6143c2ed84bd1f16117c06b845d247209f444c939308fe0cfc50c4f8b9f1617ec25e932b0a1d3e2e287923904ee3e2c4f852398ff6143c52485db0bf612f44ef826b24713e2e2f18f8aa1b306f496b90d8a65709ac2ed93dd08bd4c162b6917d092148e627685e32655143e2fd9239097a143c8f293e71331143e2fd84370a1e48e2974d34d0a194b8e2ee923789fe48da91cd2e3271e17ec2f684bd086e3b6c22e80d70652))))) (q (q (q (ReplayFast.packedGroup 6 0x4f14ab5c47f11d9450623e8b529a5734ac8a04dd788ce068a6b3ce5b190603f46eb491381fa040c0828d66921b2b944aa80cd1421220ea5089de90d321a4441891301962432441c0c701922622434c88310d2033443e5569aad237141ec8d04aad30f6c1ea8d02aacf2e34a918b90aacb17ac851556380960d92ab0c5e9057a2e92aafc04101bd548e02285eb0bda548aaaec04901bd548e18b9522aab717a415e8bb296f72e549078b7aaab317a415a8b88aaaf17a415a8c1caaab407c8df801380260daa4b6ce971d820794660487790ee25b4065892caaa702f4090526f818e49baaa8c38706fe333a1f6c3ed092e465aaa7c01b00460d8a968c0cd25a24492aa6c3950a414bde17792f6aa9703348924d8183021e9c34e81369a4334846c05549869e1a32aa3c217042a36728bfc5e322fd3ea62cc8fa89fdf3fbc2495147881e451a6bdd03b291534be6978d7aaa8b40448f054e18e2a5382a75c4fd29d512ae21f84aa9d4b165475255438046008414055418b2a1482a9fc4f52a29482e25d835524163b6299dc07705ce166412082430402028c99d80249f970084102827f045e3f2c08f83c8a4b7165c1ad925aaa7b081417390a91d9154ee27d81c11db14ad61aa8837256a137aa9cc2db0bb954de2698628aa6b09cc0628284aa6717843c155318bd617b45ff8cdf1801229e5cb95311871065e0cb8a36911b223445380cd10d554c61c38c2e832f0cd451541918322065c14150038be2400aa97d0f713e154b652181b5131942ce02590b306c554ae0dc81b313b11db62f585e90abd193e327876caa4f0e6c2b3520faa4e483aa94c5e9057a2e22a93c103020217a415e8bc901322e22907d5270bd222842f688f3089617ac9078908aa4f54a4a938898aa5330dc2f588ff2a4f185465dcc9f014232eaa92c4c308dd1abe357850aaa470fbc1b240a982ea02a2a90c09f0485547e4bc80cd16b1547623c8b52aa3722840de8908920311f4480530592de032c498529da60a0ee47cd85c925394c161dc93048a9b15342a983770acd54662c984fd0b0d4e062f99380a1ab13bc2cf90d4a857416ca15551789a64a4aa86c2db06564df2a84c4fd22d316b42c3515985e23e1418381ef22d110ce21982b32a19422612c946a920717b41758678886710cc47f915911325434a8b89030b5a232c15e82670fca0bbc8449508aa2f10cc47f950d09da44143ad87650ece1b6c33588bb0602545c9af81ef0ade16743f282bcaa2f5434173888711960af413293e2aa130c04a84550daa1a1eac4825515a966154aa89c1b522095446191849b07a1543e84a8024aa1b22642198c3711fd53f60de8c52a9f753ec23c94fcaa1717742a982a583460a92a82c2011f95540e2ce9112a9d716b42a553798c321172152c2a503b145660dc8898a0b353ac76d4c378372314a219d159086646dc482443388664a548ac84f50b2a14841aa88ed23c206b49e285fd0f2e1adc325950503d616d40e8905888674de44829503186e456427a85e10c8e1dfc21985b4aa07239446b8421186e540c2dd5379a2b246da61bcc3711ae13d48ac85eb04c6221c2cb92ab0a4247848b1804b068206b444c93790f221b4c93d95098cd622ea9bcd1b7120a44b4a0e88aa986f4564472837d084210b461b90fd26f1541e2cb8522a6f30df421688e50842456427a85eb0b661674a7f93790bba53fc27a91590a9a3d0414d82baa9ff18c43f95379920a53ec7bc5159aa0a155448285572a0e17f43cb864b11ae456447291d1884216ea8acc8cb22b2155448284f50aae53fca8385fd0f361c043c886d311320af418382ef086e23b4a848f0904de09b413488bb1156497424a82e726be4de40eb8227272e0d148ef51598aaa241427a85572a0e17f43cd87010f221b4c2f585dd04d645644729505119622648e89509035a3b644765509a6e20c2c443828502f6030c8329206a2b3155448285572a0e235c21091591195541e46b93c529f623b4a8088e50842540c2dd950584ce232aa81c64b06ce2262a80c4bb06aa1172a7fc8d70c32165c28c8595110e239413184211b6e4f14a7d94fd88ba23b2a1fd43f004953ee23c843711d94ede2d693509d634edc28846e1878a1b8273fc5ad0a99329621f9430992f39fc6528c969cff39fc0f381e51d2139fe73f81e91d6109c61388284a9f305bc0b38c68a9ef0134122909ca9eb186430d8160a9e7008c00d82e9274153c62f684af0c3d53be25684b90245527630c861d047d268e25e949c9307268c0dc8982845708ac1344fcf886e3b6c22e80491f9d42d621884ed066a142c1dc90b4a9db44ac25a94eb8092117297cd2f905c5538e2c9820505c20b742ec80bd243e162aa6dc5e50bce2252695d4e329b634aaa74c5950a51539e05880b50949539625e8462a9c704cc69554e182d619ca13ac5f303a609d2328cf8505e21942a6fce971e16078c76054dd89ba02842704e018bca191a696ce01026204b46964e019a3204cc7004d7b9af634026c0cd071b0204bc6cb4d7b9b2204bc6bd4d2b9a5604b468b54db826237fa4f9c1b3036a292a4cdd4db13e606cc4cd54db837206d44c04ded805a0162638cc71020a03e46f64de79ab20362637cc6f020a03e46f34c6fa9ba31ba6eed4db020a3772a6ec0fb1969536e64a80fb18d5536600f80d8a9af) (ReplayFast.packedGroup 6 0x3b41bd852b051a33b4167800d1a12341c3428c45073a03a4868839119f21a0c7e283730c86196467a8059000e0752342c0990d5a03ec678439d851a03a47e290d10cb20e74adc400d804203b41bd852b08860a3467682cf014e2e740bb840b206a01840068cef19ea02f4ad2439da35233fca478d0a86e7007c379837281db0e7462280ed1f8a19643a9439d81da1a1404c839d073233c46828d07291a53223a9c28d1a160e6c1cb90d12b763412076c28d19da03b40b48cf101323114074c28d19da029c86880e881db0a3467680a701d90dce1468ced059e029c0108b9d0136027c6228cf101f205a407290371f8a0184001865919de016405e80bf06e51bceae4943b1a191b0600f95b0818309ec060448bab2a0dea1b9c37d1f86342a146c28d19fa562c67a8051016e33bc03080bb01720b3c0108b9d1a160dcc6808fc306fa0e5c1cd839f19fe34146228d07005e079c67c809f19e2059cabe95c30ca6342438c86272b2d0dce1468cfd2b1633d402880b719de018416780a700420dcc686852f2b0e105c67c809b013e028c6228cf11a0a059c67d909d0ce21914658902f0eaa340c15f8117090e16ac2b483d086e7008405b80b901762e74ac58cf51a16445c3ce828d19fa01446778061059e17743138d0902e642743a983731a0615f4ae9437382e612242654291854255ca146c373017602e45ce95d10d8240bc1b980b719de05c4177958b19ea02ec05c80a70042007c3ce828d1a0655dcae683d119ee121c379428d80420dcc05b8cef02e2562c67a80b901761e7436086f1205e0bbc053801f17362e7487195cd19ee0b0c66885dd022e0a4414684e90915438e0288b9d0ad217742bf90e2aba70f441e584b1094955de02885690b02438e3ca8cf68f3b2e743ce8d090822340c87185dc8f3b2e742368d010f3a103c68146c186e602dc67781712b1633d40288061017602e41678021213a1b046849577081211b46805577ab1633d47ebcd050146027477cccf91cbf079c622479d8b5e1bb62be85dc8d832e7420584151a021bb4ad3837a86e7343405b8cef02e2562c67a805100c20b3c3608fd7213a40fc3a9903b0f3a34041b98e5f19fe0df4a2395768f3b02dc6778171004211b4684879d1df2121c2448d051a060dec2138fd28d83343405b8cef02e20bbcac58cf500a2018405d80b9059e029c010801f173a177427e95cd19ee065416186c103fe15ac6818fd7213a40bc08b95cf890e0f427ebc0b9016e106420b8d091fae3402360c061059e029c3609045205e41dc08b84170826121c6808fd11a05573610791a50415562eac7958aab5314ec685558b803e0762167c2cf003e076416795a91a1a095cac555a9859e007cad44f6f8a8a1772167c021003233d41298247049a33f467c8cf701363114ae6938d05b20b3cae78f6f03ca33caae8d1171a15573e67a824d19ee5734010801904aa343400f8b9d0afe49eaae6ccf504a633f41268cf704aa343400f8b9d041e15fca0e8302ab9715fc2ee50e38afa438aae1c04d08161c6439290992b860f4c7e984870cdd4cde13c93372681572620695c581463412abdccf91a1614fc807957a8f0b05d407c8785203256f6ade80588f0b05d402780030012001401680e519e61a1481c900f0e2a14ac3c28d010a9234342068257207d55c667e816b2ae1523638a8cff2b8a523468055c788460f4cae08fd2ab8b342c0bd841b04b20e7c05255c38836340cab48407084519a604c8cf10cd2532604d8cf88cd303ec028806502da102c12386690ce6408480f812b0dea532467755c1890e1312adfd58719f155f60828058a37f46fc1b546ad8d5a342c04e8829813633e4a66809919e20c746818065062a33fc68283fd2ad2101c683838b084620a4392957d0e311ab61bd86ad28bf564c67a46ad88da33b4233837b0a562e74adf8d0b0a7a3f0c686825528be1ab467790bf19f956fe04e8d05081a34346df8d0aab7b0e4468355bba35233fa0f8c37f03e156e60f38cf4ab6f43a4107558bab1633f2adac0fb1a0d56ce20b8d0cab5356a40ed55b185160762ad7c249014633e2ad6c40706220efaabfc09f19f11bce16181168d5b05d4027828f001a40fc81a904f00220752006c00b001a1ab2340c1d50d021bca842c0a31a0a1024205957f1a01406680c9084ab57562c7c195a98a7e342aad3cd050736342aad2c5470bb9568e1cf854106f5568615f812b0241567e0b582490e31567667782bf0241566e031824f207d564677990ac9af75644029840700ca026c67c94cd1af640fc0b5816d19fa3424abac5b12ae953361228247049633dc67a94cd1a19566604c81e91889565e2068d0cab2b0e7c68555938a82342aac8c3851a0d563e1518cfaab1b105c1b8558b853e33eaac4c28b19ee421c677558783ce3114ac2c5b12b0702746825581893e3f42abec1692af955fe2368d08aafb11b4676522382f605a40b38ced19de02dc24f948502520ba4911557b83d233caabbcc450712341aab9d57719e203c405b957319de33e40b981711a1233f431390c52af316c4686557782ce20d467755758c4e3432ab9c83519de059cab8c09f19e10dce297830f082e0dcaab7ced528e155b616782eb04114f161cb8dbe9ebf0bac039816499974f1466583871ebd4f161bf838319c14ed69da93bfa77e)) (q (ReplayFast.packedGroup 6 0x40648d442f9800a001c67a800f1df1001e0078c45000e33cc26580e5801a3404205840d1a1234342a4839c801b003c20484171a0a003468640078332076c685919b0a7e56cc6804005800a33d4003801199f60a7c1594005800e0a34676800f188a01340f381e519f2342c67980a3013e341467880f902d2039438c86530022001480f40e5851a33b404f8cf102d2003c62280f900c60184ac486c08023003cade8c44800f0a34676800f188a013467e817501ca33e4051809f1a0a33c407c800719ea0a3c0f28d0b002233ca003c0e519f2001c67e8291801e31148088cf3005a0a34676809f19e203e40518d0502ea0134a598cf72b36195cade40e5800e003c62281e903ce0394679819919e903960078c4503ce076467a400799fa003c6228007052233d4376806300ca33dc68181a101ca33fca4b8cf305f2132e68280a303d233e217cc00700c633dc0d080651a06525c679800f0836132c67c959901490396376800b00060a2c1468ced02ea003c62280e519f2028c04f8d0519e20e3407c90ef00b10396376806119de018c67b800b05160a346768175001e31140038685218a33c407c830501ca41a4341812b0dde0be2342cd0b0d0a43c2376c28b051a33b40ba800f188a013438c903f0d4240ec81c86f309961bb467c8cff03d2342c679919b201e3404295848a8de70a346768175001e311402680071a0a43140518cf119f21ebc1828c8719de568482446ed801e001c5ce841b099633e40528cfb05361bb4acc8cf28ddb0664ac844cb801e311404f84ca85230a2c1468ced19fa05d40078c45009a0a440f281e719e6342c67c80a31a0a00463608719207e40dc329904f000a00448d4805903aa33fc1c3852b21ce3402360c0a31a0a0a34676800f188a018c0058cf701ca214c7e28cff0cb246a2148c00f188a4344146c6c119ea0a44388828d0dda027c678800f188a013467d82a119fa05ac129871900c61bcc67b4711a10a1bb2379c6c119ea003c62281e519e61bb4378c22704d10a4600380f0851b341c0078c450dda0a4467a8653013e33c40518d05000e2e741c88105051a46a46798cff20220664154959085231ce432986ed013e33c40518d05001e31140f28d0b19e633ec6838391020a55f48d48481004e33fc22488530a3a33dc66f824d1a02102433682912ae11bb60078c4519f256e4360c0072b1e03c2356c49902451a1629f95788cd352cc808824089970b3c6784373807a41e2007c00f1a150be61b98120801f027468282f919da1a14686800f1a020e7c29e8dbf1eea008c4148d032876342467a86691a0d003e04d8cf9299a0274682809919e20be46768d07081205a407d83850996003caaa46858136561467c44cb81f60e1426542f9ab0602646788007173a0be40b6816b02ce342467e8cef08da34046bd8d032446127c1e4812905ae463a17cd4c9000e2e7417c8d0119f60e7c078805d08d60a7400e8fc285f30be467f8673807e0e9402e42f9861e0dfc20494cd19f6014c04c8cf1000e03c4829828b19fa0dac182871120761a9c378903f030e0be4030812b2b39132e0b491be891710241bf9054873b2e746eb81da86e70afc17c42cf99f60a2c151829f19da1e1467e428d805a55f467881e92afd07fe27b8526823f0c549e240c182da4382006c0a3188a33e40f3957b19e9001e5ce8021000e34040068cef017a02fc0608417082a103c6868d091a06127c37683d08183047c67a80c119e2026404f8ef8818307fc68680c1051a33b416780a702d256d480f41ff800e34041468ced03fe33e40518d0506e633c438d809b18890dceabf81ff823e561c67a411f801a33bc05f80210032007c5ce81d903b656a4a0940c1801a33bc010801f00c6019467b80c11a0503b62c0820e81831604107811f07a10036006828d19da01840038d01059e026c04f80a3188a33c468280f908124082006c28d19da05bc1678061009e0dcc33986f520ee41140608cf5001a0a3c67e828b01da34343138d09073a33dc0608cf5032a0a34676816f059e008426584870912340c1e88569212207fa1cec28d19da03b4686800d018233d41478cfd0c4e34240b782cf00c2013c1b986730dea008426584870912340c2c083d086e70a3467680c119ea00341478cfd01da34340038d01082a189c684400d99f2030467a80071a0200342048d05013a397a076c0c119ea56fc1468ced018233d4076828f19fa001c680841702de0b3c030804f0ce61c54338875520ee40ac1b9852f014e008418182bf0b56045c2b48487013631140518d0507a2423c68140ed800e03b46804373800e340420b828d19da05bc03082cf014e0a2c81a40c182160dcc146801f018207821b9cd0b0a7e1b040038d011a1a03b620b800d851a33b4030816f014e0b3c81a400786e633d41468ced000e0a3c67e8d0b001a14e4003828b0042006400f8b9d01d90dceac9800c81db49ec181400d80420decad3828d19da03b4684800d02d205d46788cfd013e55d467c400d80420a341b98c4521a233b4053904b001a3f1420686591a1a46a467f93c51a150dce010848a81db110c14680e9898611c2006c02106f60df41468ced059e029c006904b203e3f14001947e801b0a348684007800e3414006809d188900360068cf9004203b41bd81e728bd0036ae280078042) (q (ReplayFast.packedGroup 6 0x47fe21f92452aa617726f8c1671be1244627e8910a10b40648424cff805e33fa8f9c2e729c5478e03194f69cf3165473c51d3881e474a8ebc3d52b5907c620481f0a39f12ec9724e7f89fa39fa8dfc13f19e934f62c78d3ca337017ca5e518d886e53b28c0c37f244d45de1749434a28f06848f142fda4660bf207ac0f701e944d613c9340a1df071c0e5819b29393d5e2f085e714813d5602386f699a70854a6b41cd808e009406c90c3039a0d1c4d146ad816205243564ccb8b023f62662c4c70e9a1a82378c6f119960e241c2838119911bc63788cc5071e0e2c6694cc59eaa0e4466246f18de23d5a871c0d701aa48da870c5e10c81434e2f087890c8e1d843c885f90b86171c28591250652030c23050d1a4ee17f2862c5ef21f1424612f85a70b69291e815860489b313645235085802e16647d350738a12157a836c6310c9906ae0eb81aaa0d312dc0734b45821a2d1226cc4d109b1415686985f882bf030c0af504f89ea3b6226cc63309b128fea1c8242946b0ddc9a74a29896a1372497c5991c9d227e2f591ce89b3537425a8a350bca136411b841b2a0618a226cc89f095a12dc1e684b5097224bc51a80c902f6179426c80672515136625a84b901b624bc51a80c909b212b451f8431096e28a42f29569250d412e2f184eb1f7a45ba378c6f11ed5407e0cf851519853ede06681369f270d741b180451f6d06de2869135036d33ee258859507820d142014cd580d23e4c11249118b5a32442c685931f391f662f185e516251bee27e8501041d16e625d845c8a63356469a417f82fe4732139c473015e4f72138c207035506de137828682ff05fc4c386310c0218c406181b7203e10940dc84ed19aa26fc37c85ad04e618aa0dbc9bd01863d3c0db86d70da6192c37c827104e70bbc82b89a884e3220431887e50b3a26a41338ea90b7205ec0c0841b122226e425c84e6836f220431886e3050a267c2e5826b0b8e4c8418092c50fca16744d4826908d2099c63782b11d52074499486fa82ff030c44085d909d2175c4c387d91352099c21289bb221613dc4de89bf0b3e16d43bf87810f0e1b4c0e7875f0e020a14144827122ce4e7475483070b8e09cc0db817f049e33ec298442583724bf42125049a4560aba81bce471bbe03e464c50358a3215827c5c3b91f1615b2741c5e51d0540ae21b8edb08ba01241b0831b062a11cc9178e80a0431674a9b501f8aaa15644dd50198b223e9a80bc2ef0c5d3f5e0d68f7e99a306e42f287890c823efc3b08fe9089633420ffc58f03fd3f160dc8e5e9f43112c8924ef989a610fc762487f84ce21fa72fc5e7279139160de8cd49c5706f43ae86d3277935ee2f393d68e37102438d4d6782d206126a1c0c701962532686c7550a0e3f9c8c64d0b84de47ca684c53f03bd341e1a594e89a0b33241eb8cc691e30124952836290ef21dc47880c9019a2272478c8f1018e28ca681c40509620f441fe4373844e0dca680c3030c5933fe1c79487209a55f201bc101030a405c01b40d38156034a67ec0470086058a67dc065228d33e61028fcb0aee4aea67bce2b200933d6058812299e7162c8cc8240990316448eb4c7f99e631fc64081e51c8931fe0f481e318fd33ce71b8c7d03ce38d2678c2d9093933be01e805c99db164c10282e7048133563ae86d319a345dc2864c878bce3eaa638ca3b1316496451e47858bf2099c836435786ae48823b5c4f50aae1daa379cb9d14722e743c285f114ea17bc5b08c710c5e17d415e86f3055a11a48858c868de72e743c285f114ea2b9c47a85ef16c231c4133862b0c22183c30685c70b8609dc13d86f3156a32c44b8938901860a1493686d70db605ec3b0879b25f610942fe8b5f08fe518458d4cb18302031c9364c87986e2d7a638cb9d15ce0bbc622c5e128a92e763c281fc97371714741443388fe10ca414d3b90b691e163c288290b3a2b9c2f08ad595aa1e2259bc31707a12b5632593d8920311d4237844301e120a6414890109a23ec431c8ad5161e23542f0847d21c92b5617785e1085608dc0bd8ff8920318cc2e284d11f622b6c59b8ac92302186425b890115a92cde7d88adb08fa2322480d0fb06520cd4564915515d1214e20d8236905332ec25b84b50b3a17848898421166e11e49cc47af8c6653723ced1ff05b91e162d785ef0bc216b45b0863905de515457547558042007406c47538192032c49447398e72259c0638a2c8e73032406589268e2324045aa46f384ee50da378cccb071a3352376c4fd09ee1572360c5031e991a166388d668d0710dca80467980d24b72265c21b21760a0a1cec59f0b650d261a4920885f3165c29342cf8b3a520a155c26724050a462c982050b150a3e1e28de0851b0ba42f6867881cb17947d0408d8b325062008c5d90555003e20581790e3100363078d42800f0b6486f9073025212cc7af4005800a003c622800719ea091c12681e519f233dc3788cf2800f001c6788005011a003c622801119fa0924ad78cf91a0a0b3c1484007800a027c67c824919fa091467b824b1a1a091cad58cf4800b0be40038005051a33b40078c450146027cae48d0519e2343420580e501f2342467a862719fa0a3c31c88aa800f00140068d0101160a34676800f188a0a2c0038cf51fae10342038d0d1a060c7417c809f19e203e468593c519fe) (ReplayFast.packedGroup 6 0x2e0aabacca11926078c6595573836644a26d1cda318b607946ce4f118bda12d40734c6d895e3c42635cc6d03c631aa637cc7f18de041407d8ddd03c631b2ab8c55b292955762cf883ea3d30ba48f45555890e0f22aa9c597120555462f7859f20a95536175807f0b32090aaa3c2eb0b2e5032a96c6330c5554ae0dc84eb27c614328f6c5f123d947c665691f11969543e27e94f98b5a154aa7bc1e9194553b62ed844729c7081c1714b4380922d0aa6bc593040a3b4417085d50bb2187ca66c6231c5951be2f192889edb177416d94c499af335c672946f1ed953262ec85db2326153aa5ecb2f21da26ea774d4c50b15335e774955119ad52e688d83069fab156c1a786010c1a183c7ea4757a72a1d5c2da44f38ab613cc80e53558bd64d5493d548f89f60664291548d87ae1dea7a8d1731ea24d32a3fd52b2a5934ce6998131025e3652699c005025a34caa3dc10d1c091376305861509b9517e0348004a89b056c00b8128a87705f412144ff89fe33ba68ec05f00ca34729f2c49b28614f5e17382dca58711cc65b85db1fb5428e2f185e516b5418e20383d70846418c03750a180c6017c0328d40a07b12d423250119f12118a7c6c30f1f193f6e7a6943e9f1b014c20b903c9e8b1774223c447088a00922a3cf450b623c2227fd00f09fe06642a3853f0a8a52e22a3cf8d24ee151a7c6c03d201e066496181ca8a8f403c27f81990a8e52e227fc3a5007a06640e584ff2022066401e956522c6076c2a2941c89ff06640ed8f8d073200f47ed90a30a96428430c85990bae13fc22f83649f1b3e349eb80b504f6066401e93e5201d4f5e01e819927ad4f9688581ca9f1b0e640cc925320363e3484f53d7a2c6072a851d3d7007a428a9ebcfdb073245529e2c4ad0c6a1334a6e50d59a6a55742934d658bde435263bc043039503e607c80ff1ac9319ea7c8c7702d2319a9b2c5930a0a080c2c3534585ce0814816479d8bce4d92172c79d05c94b0e2ab8fdaa4ef568c2a0802303b5388e0308e228183101c06087aca40f0b5caa946bd8bda1af282dc4791371401601d950e9f9f06f48944f07887e11c2733d5470009342e1348f0699ef018c122903e9963416c0f64b4f840a520a579ca1f15522ccc56bc1b9268a31224a8c1b91a151d4e275916e87bb130c73383dc8b6f54042eb8ed8894749341a5856482fb4bec67b82eb02fa25e497d8cf7094605f43a982e7157e18742db894f16b116de5b2810d0c221124a2986d11fda411c2db494f84de4f92264c267196106de7e28b4e82fb128c97d82eb0c2218741738951179606dc3a9821102fa2ad44b88b4d28a61b4c37c88f5091f0604754417d8c2218745e5817d157a251455880cd031a036c45d8181091e2aec80e8aa108f6365a247c4eb084905f6308817d12d2481c43991b308f6257480e84119f8a25da0bec10d02fa104406388ec882349dc476417d821a10c40668fb728a605f436886d91fda1a7439a8dc7091e39bc229841107b200d403784c90e9a19720dbc75312a233dc97d84a305d60b9c30e86110c362a54573894f15ee2bcc0868bcb15ba03340db8af1203a514c06684310da21b647f6869d0e6a371c7378453076a019c194840315ad06de27581b9036d1d4e97d8a0b0c22187417382eb12a24f145e592fb09461d4c9eb4bcb979618026b0c899258628ba3a9c9ff1132099c0c0830b0df21a5c3a94bcb886e3b6c3468fcf0eaa35823a9c18114721d4c802427585e22f2c13a53c5a5f633dc52453a98d064e9a4a8ccf725f64f14524895125f633dc9e282e70fb62afa2dbd47105de2d949d485b692a34bec67b93c512a2187406180cd1db62d629e2c95125f61874308943b289a18042aa87db0186033476d93c4a89b1844300855528764bec1738fc5157550ee97d94370c221fcc52154379416178ca1ac26727474e8ca2a54199f8a2ba28e5d1cb0511254667b92fb05d60b9c3088951128a24a44bc864d12ba21cc02b94190fe625daa0cc1b90cd61b5c35b826703d94fae0dc9128a60b179ca2a4951923e255430085551f8a254267bccf7260a4a3e2f0928e99ef4bec44c92fb05ce27fc9eb92fb09464c142f08a0b1472060467b53d7a5f60bac49453298b5a3242982c2eb25f64ca49828753945e1d4c44c53c9a84600942828e809a87350c463530581864c129e2cfc516a54ef62ab91e09d2b3a5478481e31d794ee62b2924ca69f13d417c532981864bec175861d240e4ca476d88eca6534bec17592070186031c4b493058c3a3b6a97ec34b03fd314607d8c50a5f7184430e92e4a27f44fc37c52e589a2537296ec37b196d4aee7e28ade9f6f04340668fb694cf4aac533528b87365532529c10d27d61b8a499c9e7126603345294cdf8096147466f4897873636fa39cc73911d6033444b528787ae101c3d44feb8dc606047f551b3a366448a93bc6e3030251ea936d26d260a03240638a36a4db23cc43d80cd11412b5e56b832f159516fe13785bea45f17942f38a06a38309bc0dc91c0a44303343ed44a385d60b9c25151ff8bb209ec5334e0d9c2638340f38c78894710fc30e86170c22134ca9b924523fe128c272857d244211da7dbd44d1f6d489e0c08944a447149c1cb85228fcf10fc26987e6a443150c2d75203841e08e27e7cfcf08e5093e129824f1d451f9e3f384e508e1)))) (q (q (ReplayFast.packedGroup 6 0x4a3c22590e4821f2b3456a859d021d06a608880e90fb22a8c5548a8f154e06a42cc899f03ea3a620d4ca8f26360ca40d481f58b3a07d20d4c7890c961dbc95c81ad221a4d3474c91130b6a07bc1da899f0836096469b823a822304445919469163e16b40fe8b1a822310c43ec80e9022206a42c886090dd60b041628b3309fa4ca42d68587076a07bc7d184c30c5e0bbc0fb82c6858b10c43ec82c5159e16b4164941521c90b1621887d9058a0b2419bc7890ec243949d3928f21e6112c43242c99256164431984b70c52130c2148fa3076a3e4c1fd42c58f12192c2ce93d8858314ac9ad8af283ef09bc50f41a9955206a455285ad03eb0f7487241a98bde43e46b8818b896e32ea088c10f0b3a444c592841b096e327a087c1fd164903a6074810f16162c1c95c81b91425043e07487d90316043c587850f0581043e0c5810f035204441dc917f0b3a07f458841a9831603a458b9317086243ec66884d8831703a408781a90fb2062c58941a9954e2a8c54e8a9f02230cd41dc90b524363d42087c7d9021e2b1456a859d0a59043e07487d903522c3c54e882d162e20ac58983b90f424c6c880917f1fda411c196833703ee07d42ce85a1021e4dec24885cd0986405c164410f821e044431d42c1a6362c820d4c7d901d206a40c587890c821d843c9833522e6451459a85c30bf1062e5978b1d08621e849bd8fa5208e1d9c08684c312be2c94319856f09c607cc0c580970f4a26ea0d4caa715462a7c55483b9066a10c47a887630b3a0f72074c1a901d255ec2f493b709fa127485b85dc81d31abc0d480e9058a2c1425c812481d32c540d482c1202a0cd408580e9054b02fc09440e9a8de2c7c07480e4835306a42e982a528621c8c9db85ad26520edc682859329220822391d57b054b0a94357c567064916ae78c929087bb07f46b84325a9d639fc7e98910854b0a944ab42c599762c12152cb15035215741ae82a5058250c41ee42a5835210bc54d833528de43ec599847d11b506a60d48619058a0c9427e93291fa60a92192d57b058b06a430a860f0c320b1427e85ad265218ac7e9950a858b255c0d48b150aba0d7435783b51fa61c8c19a8e250b560cd4162810d06491c8e3ec8b1d086254947d146af8aba0d7416083dd866a0f742d5d46f163d0f7619a8e2512822c240868335064b51bc4b084b9164d06a60d48fd307ba18c41e48325054a1cca2c6ce9924363e8a152c5e90bba16b42a982a50fc90f760d483b50fb20f745818b0108623e8c58284c30f5d14b60fe8b0487bb06a47e983dd0ace53aa1eec1a91ece2c5421883b50fb22a6c19a946f164e18cc3d38fa30e460f72162cb0908dd06a60d483b72af606a41db8957076e0d741628f66876f13f42d6858c858b1f642ae8a9b162a15a421883351dee25047128f5d076e2c2416182c51e96189c2c68f6909d2140c12886af06f63d6429685ab06d92c262688aa0953732ec5924957961a51a458442c1966251a459641a983520b042f486310fca43a42bc959704110b060d482c10c722c12160c1a90582255c2d6937f2651255e4ab8b15066a2a6a2d5d3190b552a6ea378fbf137a06f450e49578c722c92160c1ef05824314160859326523d9c2c993290aba07bc1ae87d9188205f461a42c18b264ca42ae87d917522c0c5868a9b16022c1c4ab8b0908620bac2f784eb21922f041608c22a193039c5824ba98b264ca45d48f67963a2c3c58f850f28dd2ea62c9932902fa15741ae87d9175230d62c99329186a2c5658c9469162930d62c983351852250430f86210b0a13a47de9144975315743ec895f05d62ea43058c35185218ac1ea95029753039c59241a983de0bbc0d48ba90bd253142c993291ece43165818a9b28f6284a7b3c7d9218a2c747b38b0ea18b1f646208f67153a51ec50a4f67866a1e84a379047154a357c50e4c41954651ec50d4ba983520bbc0f787d91ece2ea410481a72192310486250c9a682184c9944c41841214140d3855d1882161430985dc9883189cae58bc1186a12246204ba98fb20bbc7b3817d1751431658e8b0f163e3f3619a946e9ecf2c0c54d810d1f992ea62c9835d1ece17442c285ad0aba30d461483d907aa2ea404b8c389ecf164c3ec80e70c3e1894311858519221bb48628b1d161e3d9c58f50c586ba25045888335164906a60d486130b2653127b3c50f251125067b38f5d091238920d4c35d128208240d481a70c4e16b4ae585e92b31250617781ef0fb2080c86285e90c62187cab68941124243246af50c586ba43142e885850c4e16b4accc55d186a2f046208c2909122c742878b0ea18b0bbc0f795970c66188c64887d9218a1e848238d5f1541431650f93a7218a2872acbc17d0c3d535e17394d6a66b081499a8290ab2b0d6c8c284629d8b02048b0804303fd1b8637082d91a211b862c883c50c4e16220a8cec50dc2175c0a8549b84ce4f8a147c6310c024edc2b0415189620f141478151094d3e4658c8f911661111e223949b0049564e2568cbaab1f19d42ee558b84fe0362ac4c5ad28f9561e41f945b0efd1c168358705107d0b3e0f782ceab0b16b4314558389a64aa2abfc5930c3d15be316862905de167416385cb0add1ff627e85ad0ffa161aabdc561236d55e614f94b2a88b0b640924d0589fa164ca22858c98973414625557783c6) (ReplayFast.packedGroup 6 0x9cc7764ef7869e47ba4aec5e112ba52a276bc4b51a9d396e0ec915a9c8b130c51a4e438b5e07f2542c5f10bde2a122eac5d5299127d62f889f49617175c58588589c4b22ac23e8a6c9bbb450447f4dd5897a353e1bb843704e63b6a6a6c43f27e649fa6a5c0211a6f11049ee4d05808e0092668c47d12d1312e04b8242989309b4aa54c41812608fa247c5ed091d30d62f5859520d1308e25c8cba978344f486b4ba985d6227a5a2c3452a812cce1e4822e954f2a9c8d54b318086011c0b24b2f804a21647a64b2da7760712590c4d3095e45c258ec44328852a6e1a38a9a8ccb134c3324b17816a503a58ac5250a52175c9bc4a678b2e299a589c5171fb52a6e27a835b15352c46a2180d896170354a724b098bd613dca0e4b078c1e0582582d4231d012bce2ec8af2960732fc6de80ff1cb52c0667794470a512bce76b852295ab13e496e4acd9fce4252553c4ff075d2a9619f941a88ef10dc23b4aa38bda10e42ee4a9d821a4dea54dc5ed1f12504a523c0410485286e0be82409427416485349bb847631dc11f496188fa11e4448495fa31a0d848f7454f8bae11ac2a7495d81922e6a093c0b1024d256e07792c292af0c048f4495183ae153a4a7c0af055d25061bb94ea92230b9ca3248d188824b8a437c1ad260d2196218911d0dc5214e17587a580fe12fc0b043dd87ba01fc3d2482ba5260ac23adc5e3221d1abe0be86bc8adf16bc31545378eb61d9c9e9417f8b221af2074c0e902fe15bc31887ab236e0acc2b083010c5614dc999456f81d215bc59284370d5e2caa0bfc17f159a3f1450244e3886e434a247c43725c505fe2b7817f10562574a2d86f9091e138a416d37d0c5520ae5518acd12be23642648a1a8fdf16b431747af9e7235447a091811e611e9625e8f1d08be10f42d547239bba1c8c72180fd1ba91c8e6ee8c7c8c7718ec39183d707aa352a391cf2b07b6353236acc4b23d60f541ed8c4c8c77353c79d83d91e5916ae094816287bb12f478e845f08ca10f421d81290da907de0d685aa82ff03a40bf83dd097a17b42b7801703ee10dc8ec845d10be03541a18675271a17720fbc01701d212f42f684371db607dc22e80d501ae09dc77993c887bb05fc17480e9097a0f749b1935f0232080431d8edb086e035c22e8343004918ee0bf82e9060209dc07484bd0bda3b6c21b902b055a035c22e8ef3272d0f760bf80e9097a17b476d843701aa035c139845d062a4d5c1bd41f7897a10dc76d845d01ae4184139417f8e4605fc50287a5135206f48948a8e82ff1c8c31d863101d212f40fb87a50f5e25441948465018605fc722826507ba1dfc1779139107d1f660f9859f273a4a7c41f47af8ade28623d2c0e90c7618c42f68fa9097a291a3b1d41106c11c8e07484bd1546253c50d46d596860d82165c3c5059518ee074843701d22774061863b15521f6c50f463b81d215bc31d86afa1a6286231dc56f164916ae83291432a990b1617582c48b1b42a411d456f9f6203a2296c4d30981143e214886e839f159c61e410f839e1da2074c0e9021d0fee0de906f20d503a61fd8acb07f603a4897818b118a2b343ec8ac5066a3c844a580c908a610c49e28ac887f70fec2878fc51431143e1fd8b2489c73f1444843fb8fb20fea214c0cd019222421fdc4d10c7207f4177859d1ff2444c0bd8852866f060418542c9866a2342074c7d901d22c9419b8b2a81d3062c0fe80e916623e4416485ad28de2cca074c0e90fb218cc26892c521ca11f487b88a285931f647c8931b16690b060d692b881d303a4087428f8302031c36a41a98a8611da074c0e905821f641fd894b0c121b6ca298a0481d306a4318828f058203a43ec82c907f617a47d489a91f9e28121fdc7d901d206a4a2a82ef2b050f761838e2b0df10b2631885e91f5226ec3d090470ece134c77c8b2f03e615ba147c0e909a603a4ac98b1105921f6407481a92b260a3c9f4931b16510b260749593164907d63c9912c835306a459587d903e906a6ac980e8822311f42d540e981d2043e5898fc5142903a608780e90fb20b0408882c9163a2b2450b89b7037a3a643c493030b3a2c842c881a8859310c416483dd13524f2c50243dd8c121b6c9408c49130d0b2e2c8932885932b344dd8a1b0b1a3a6413787a1076a167482387e505de52f41648d5e822317a43188fa90222285c910895a822317a43188fa907ba0f4c3ec8111021a10c43c487a1168a192c7f690470986371c9a892a90b3a0bbc88985b528e20b2c1228a050fde03047fc41118bd23ea408843dd959a286c4af88d903023eda164c1ef0b221622160caa303ef3f144fd41f5a76a4392088cfc51241043e0878111162506a636587611f0214340f784e90b0d044658c8c371429043e3ec810f163a2c8c0fa8a16821f1f6408881a9021e0b0459a931b03ee287c7d087a70e6a287c218844f11bd0b162cc807f04810b0607487d90222043c1608ad10f12281498189a90b3205f4162859d03fa50549f842c58c9642242da42c183521f640748111021e10c4160860d058a1674315862905de130c7d1859d0c121bac87282c90ad64f0416342c983fa4a5a162c7d915a90b060fa82c121ca07f49d342c183ea1e24325876f0b3a3a6488985b50836096426c898726364d34a358329076a34da0fac7890ec207d443290f283eb)) (q (ReplayFast.packedGroup 6 0x4412983d24d03fe0e9415a8f3723714c069d68fdf05020a5a882d24d0bea15942c784f726013a5645293c5249a3cdc74a85eb26b610fc26991050fde0b549834e95914a505c9e2904f249a09a479b85f5056a155c2d681fd28223a52a0bd3c5114a493479b93dd89ee4e74a7c53c5a7ba4f12a08d0f727494f76452924d0bea0ad479b9394a7a713dc2f59178a78b17d49dc88a4a78343c42c6539d8a7a3f4c40b539b840216329cbc20f0b1920ae41591a492bb11f44ae5395a49a07fc1d2826919194dfe8c784de99af335c1d680e8a6f7028c250808c99e7080c6795379a6f24e6265bc539196d0ff6048809d07f94de6a348710a39f505c8e782b0a6b716b4a4153538122026c11f534d8df20cda9a0c8fd077223a299ac00d02b60b6431541a98bae06a43174cbf997e03a2961cf8f252611c264ece77193a078c6574b7784ce4b0a5a5cb4b16d20ee45bb510589fa16b473f8fc10aa514de29b9104a6372b6457f83b915dd4c668d286ad0c594c5e1a288ac8c7f3ee431f50878ffa421c3f75307a98a1ff26a6d40b09a63532981d0ed22a24422980c5ad238a4ca47e98552a5e329fc87952e388fa22ea668ccd110e5043e1dc810ea5af13f42d691c50a994b0e13189b2a38b16b4a59951923894ade0f792b3876a08ba7c5c4ef021a3e2a087d167021e4e5294fc42b09cd34461e284b11a22129c2eb862119014a5e21383fc8947128c0ff5289866a4a22775d1630ac922be4578eeaa523098c82a527f96b20cd45a352758b3e4422918d18f080548862188fa2a4370d6429351f98bae140c1b08462a3d743742c551e996660c5c11751df8792162a6a6d2bf1a99402e80588ce8b13161c2c485030791473e221846920a618b2805c8c305e222ca472c8e511ad366e7338d9a9bb3170c88e439d873a402c6ec41178d16045a8e2c4fd0b5a3e742c3830326fd29fe2f785f114fd1f9e26987e70c1e34028b9c4af0fcd45c608e94ed0bb924560c08914a25f44bc4bc4aa38cea2a8a8adccf505c5456659a8b0d07722c8a8a2c6470c121be43759158a287435c46742c991a60b2446c4e558742139a729cc831caa394a222c11d096611141e384a8a28313fc79c4b25964a54745b84f7d9efa2caa897c18115ed39561c18e54a23b178c95b510d8a7e161a881c3c31bc143ee18f84729b1f159c6c74f79a3de0c544af4f63878608ba6c7d3b51e85085e10b89de9af33f4495693dc9a5f3f041394d2d89fa2342667cd2f188e0e0c6968005199e04bc6bc48d1a4f223440124ccf9b1e0e0c6c84c5989fa3a0262bcc5703c6316265fccbf199e0e3c1c58ce4999f333c1c88f629c530e347144f65936a273c23d888a99d3117430c8526997f3d947bc838d19d132e665c8cbe91cb10844724f37a9663424a414eaf9d7a03f46ef4c9b993a0e0464d4e7d83fe376c1174cbf9e6e47e465f4c959cfa471464a81e71d1d39f675794f71cf9439602483629da70d743784ca399463b341c18ed29e6b0f6c8384ca9805600a4002456b99ce33642b58ca89e633d04660838d1e6132e679a8cbd070a32e279ac3891e691af62ca86bc9e7333047a083871e710e4e02b8392a1a7076c1574e29870638a21c9c42107251c5e35981ec88ab17943c487610666142c2e490fa87270cbc06483930e2e1152864c4b3113d2c1642c8b0496170d545854fe1a60217e2775c355097616547759387012e0f447f050b5a12648dca095011ab6e0b121e0c665248a0f0408d80248b7b16f487c4d5b87aa0f6c6ad4f45a1ee29f47e289f0950f2a1ca334e5b818647626e5c34f0a4e175c2304c6d8bd6165c9fa4a8ba4160d54a9d8a8783864042540c5571cb5094627a8f448327378c9a68dcb04a2064a538c2f120ad298e04888b18136090a457c35518d922b62ca91df29d122a68b182f8914b4e6445290f7116211fc23e8a6314e22a0425a91ef1dae55241948a8b22f62a1a452d39921ee42d44568e250bc243cc3c485c30ede07f465d95930b3a12dc454856d07722292456d0f7216a4e6445690f30bde22bc7d8843311460d3c78c50c581864a3a456d0f7216a4e6445690f30bde22bc7d8843311463c64194936aa16b43dc9cc847d216a431452b89371c4a06042f0944aa18b4e6423f90f7218a3ec4530834f1e3243cc2f78a7ea18b4e6423f90f71f6229f4530936b21e60ca42f78f1914fd42d69cc90f7216a308c71250b5a73243dc23f84bd216a3ec4aa48a60a16b4e6425e90f708fe3ec453e8a611a9e1a3496b8a7ea153005c5584109818e0a240f48108a14f13d474050a3813e5532844c20f048141be0488f4f2735350e93a8d42a0c3482c76c905b81ae035442c4921906e376c046450f837206d44c244298852143c490502ba5e224a2578c97725662bc2752c47f29f52b5627a8ad4962f2d1475240ad8aae02b222cc459162d405e1739334968b13e45a24d1d80c234727f3c5e1214510ee21d91ce9f9f0b64a864f938bce4d4a5cdc021246116f62de8b9a9f2300d4a4440d38206034a6fac16d1be93da62c9953c9ecf1024a554f5d82da061a7acc58f22052b1e4ef905b1395231e463847d08f22312463c8c708fe2b1a7a8c5950a453d2e00e807d00924e1a796c04906c92386199833111c13cae1bb843727b93c862ee8ef308b2514269bc02106f234da78cc377086e) (q (ReplayFast.packedGroup 6 0xe847a149e9a73227a42de84bf0a1215448ec80e90d1a030c23f8329113247d444349e993d24fc2500c591097e0ba468892df1401344608e8d10888f12cc9f984469f4b4ab40944e459f12563a537c9811ea929ae49590c1040e0092500c3c5272527a62fa888329fa279e44c847d145d26060119268927b4b8c558415f8dc6057ca384933940245da492c1bd1f2916f687b898129fa22942de8933127a314c0d68995282224924cac07719d92496a7e8925132924f6452890f2b1224f2499c9e91302279c2de88a50b22249494780cd126629ac08690f31c0a289c53749e98b7a3be445249e78b7a4a3c47793f10186112c1949209126d260645285bd0bc627a472289e71f4a2604ac491709f4b3a642ce81fd13e1391648e85911df227bc87987a1021a171c4fa9047059a289e0f79508944309ac222c1ad0889280610393a0924b12ec49249fd89fa16b4a8483772a291eb638187ac93131674a3e4151878a0a4480b85d702a116f616381ad146509c613e8270858f16f44c489fd000e0b1c500928f018e23fa500c2c7000e25da4fed0c5225526264c482c7000e290a4c4cfb10b7b001c1638875251e16f24b0c17d05d9257619a8452924707bc95e44e38bc23fda163c2c712ba248c2718a2492bb3ec4491492591de44dc9474923858e30dc4918a2112ba224a222cde920023b22163c96111de0ca422282c7105b0c0413b868d105a3bb43079318905b17b41808277086e1a34307861d1059111661b82c712c223bc19a932b145d0b1e61b82c7000e136422285e126d643cc19483310b8a03a47e48fb125fe28e47228fa4888b17849b590f3066a11142e285ef13fa24945139267153a28b2163cc37058d239e27e9412858f239c2c985e111de0ca419a8989140243cc30485c70dd63ec497f85ad2a1207bc16382ef0c56183c3464a01a1e617bc5008fc91dda4ca43aa83c8931323bc2f086470f224bb45139067145d239e0038c37131230dc2f08fb111cd262651988ef036a0cd44c450c9866a23ba4cdc4871fa525865198c3721ee229400385f513363da487992d713e923be2f092ef0b86443a473c92928fe43244c648e192c24f9a46cc8e711de0cbc46c42c991c20b222deca31113611f42de44458a121112138c50504e12c760108b1ca20715dc95a41ab8a0206aa7e7c50322050b4e1698fce954f155c55343dd85d60f72370c4bb2675054637081508e7304ac39c51f384f247fa8bcccc51eb945c64fa90f2a2d347cc31650c984c63352833c5ad03f93f7e54290f29e6716b4a964dd987920a4258ac59d122128ce6ec90f2944f289c19a8a328fcf171c3bf86d326e1111619880e8863353841b540078fce26d427a82f9088a17ac003925b22e1001e3f384f5136a0be42cb93bd088a17ac58a83190b2e4ef427a82f9275a3f7c8b49329062e3ccca2891970b5a54dc0be843f09a6183c12187ef094a027c003431982fa4eb484480450632163274bc2eb21912c563f384f5136a0be42cb93bd2a0e11142f5827705ce1a4479080450482090c04f9363052e0c0413b910b1f1e003499a853f239d26d63f389b5088a13d464e9333086e45e254dc5eb08723f2489a8a9a936b1f9c4da93bd0c3618643068557249a11142fa8269057a3a5c7859067041a3bc4109939925ca52824dad3990bea4ed44da88c703fa09942ce953293b70ba49af47e78fce2c544ed9373069e519a9b9d37326f1276e9b985e10c8243cc7f485c70bde29149b889da962b4ee422285f50aca4c0458a53b9a6e617d49da9398a75703bc824537398461f9a775d14b26e61674a3b47e78fce11147d893ab1dd63bd29d5cfb126023bb4775c0c3251e33ce97f90f2993b07fc58492c08fcf1f9c22285f5193a05f42cb924d03fe13dc5848cf3161213dc2f584d3087e0a5c13c91631f5e11ba679ccf31dd51f9e3f38c9d9c864de23f3c58f249a07fc27b8ec5193a06343f3930707424e5613480a49cef16149f2862e993b13dc0ff858f0bea1f9c9838269057a564c8f490f11919323e73b8c9d191d416e2eb905b29c94c1e29383a50a454c0621b834728864b061ad8b05868e2c128bcc4f522f233a286ac4bd0032035c2d5435fa12a435218cd3ad06be0c64960820ea2f313d454d820d035545c61a3942322f106ae13c81aa962310dc76d90590eaa2c423f3c5f527710ab69d582ac888b43dc3f38445097a51ac4f8934b251d111645281ff088a1f9c980858f05d613dc679924d0bd6512c2fa9170a603111492685f5056a3cdc9ca91719e6e519273ec353068245da222ce7d03fe493487b87e70bea111498085f5260e4e92222c4b309ee07fc2f582e9023a11145a1938d22e139f62c787e70bd64fec3f385f51cf95226103941aa8d7308c3f35467897a0be482d9466a8cb4f742b2544ba2c60e5ca035307872e491a980c4f703fe17ac98393009cfb13dc9268f3703fe17ac25c82b504d24e546468fdf275a00fc04e80910132009473e84e7063218447b68160a82f0d3c8dc5411819a4a3a49ed469127946e62ab8434a20b108450c4e958b2e090a3f3c5f5114a3a543f382b503fe49342c7834b02fa298c79b8355186a4ed48dc47e7914a3a547b487e7114a07fc9269105072e3a5427b85eb23d2080c8b194078886501a9e2c61d048544164528e951ed21f9c4528e951ed2) (ReplayFast.packedGroup 6 0x13361ca80a31d4e092c04e8c99012e34ec02f80a11c8e2f9475e8105220611b46ef90ad08263ae41f38fad099a10b2856c315243a32340538c552159440e04e8c990142391c75e810501463a9c125804d012e34ec02f8ebf083205b4858866f025604bc24392c31c1d428e7238c99206e03fc7f9d01b1b4933eea4781d8976b18c4181862a942b1a844acc2670311248e5da861e91a717a43189084906f1b1c49185868f4b17d4388850da4ce4ed226fca01002d10a6286850b035a4ad2168c61112c2134c168415d8852234c4ac80c71429046e2779274811b023483282eb0f4a02c403f811b058a529467d81292206430a08dc08d20ca0bac3d280b100fe17ac08d94a5068a33ec26f918f05b642da08dc08d20ca0bac3d280b102ba046c9dd885905f20d1401282010251046eaa682eb011a1e9483280b102ba17ac08e937b2b6d0236046811b02ba17ac27b909482bb057427b925d294a16ac012415d868a44da08dd30505d612fc03f8163011a17ac27b92d3017e3fca046c07f097e0bac2f5808d02ba4c141e880a1106e4aac58b811b27e6058c312809f016657348b24837906e147485153058b2e0d14804408d81420232969d4a521454adea2986d11fda411c6e392b71bc92df602b8b7c96e712cc08e94d6949b29345b94afd835a3e52526ca4d227a4c1457e415f85d6179c3d08ff90c12411c0bd815e953b10bc54e4f5f8c1e183417580732a423d7a490c5e525a5057e36d815e869b1664213834d12414ec62f28608a56707bc9598492920306cc9d844dd8bce44242e59124864318d426e91b725521eac19089011e470a8423a49018c6a13748db832112013b4e76980e899c33b7c79181e719c153e629f900e94e724fc0668a72864336fc7d98021088211c419080f0a9ef28ac0d989c6a9e7127c1e452ef8bc64bba6d5ca0b04ca26326cdcdab1b35536600d94d88b5316a4a798c89070a322aa79c387071239c22d4ce63190a0e4473243bf8b520efaa76d2bd132153a659881c4a9c3098c7ca49f3a95627cc0dc8990a95727cc4f153178bea4c5c0034e318bc24c2a61ace311cdd255e1748c3506024d8c9af895702324f1c8bb82070402005a597c5eb165d4f1e1ac81ff277545de2ca8859278e45da985c609261643ca7fdcffb0dc550aea55856e8e5f4d74130942a850b1b4c3978284a9931554a4a54bd8c62554aa55c57722d14d8613181d328564d72142c2850b9a113a10ec261043949be0c0926e9acb22949b08d64a95326046ec529185561e1a3f3d2910fce3e7a85dc26304393d467a88006843b06cc10e90bb285126c613382631361053e0a782eca94b070c0e08024a94332a402c4e259c4a2a0aa3ed42501e151de2ee8fb9017a525a2ead22b1ede14fc14d85d486ff0f6c187c37f061d41ce28a9256861f1984383903b061e122c19c852b20e551c60578ef31ea951ae0b28161016252ba287c50f141a06cc4d848b18c3a186445854678aaa541aa32c04b008a4222a28c0170419512e2338fc2a6ab3b442ec8290a5a30d3c0ff525f866a4b4290ac59524bd452621b834706b64d520a8c5eb02a213dc102925d1f9e4e347688f8f0bb942662f391fc9ad305f4051824298d30ddc1394c6388d23ee262ac4671f71136e1ed84db0915314620383d52131244e16b90b6882b018c8a440138cf61c2c20a801324290fae1f483ea90ff098c43f43ff82060ffc07e8d6881eb318c4898c5101ea04046344c519226314462a544384ce510613189aa98df31bc64a542da112025411d541183a624629fdc09f02c94fc68c783c8a7cf157472e494f8eaa0364a11894e938b10844e253dfaa36222a9dcc5e72859180e2aa8602a7274dcc7c49026835708040d54e07a726458a51fc2eb147d34ce2d793509a3f34cc7038d331a3e35fa9d5c5eb0bae13e49cf4b17a55600940e18b16a73f508c9d58024a727076c8ff538f8b2e070c1ad92a6a6e7165c27d81c10a4d3e262eb925b1f11467e3aa919ea6d70d9c3bf87211dd54cee2f486311f5149ce13d9272a66b12d494f50c19ab2458a1cec5f70f2e192c1ce47fd86aa22b21dbc5ad2a1e43043fe83b706f25292640c4f7190143f687e8f9ea63317942f38a14a21b13f47ce910c82bb12fc0ae52ff868a0d64a1152ef8bca179c51852e59532087457f52e388d60eaa96fc2e726c54b5e0d68f42a57b273c066891aa56b553419480a3106d4ab60dc92b89ccf06e40da898a9b57001473382191b554a5e0da81b910f949a60868a40a4130434a3851ff84f651028fac7550875462e1e189a2a2e312f406b8b4329c90f0e06b835129c90c9e27e837907860d0c19351378786137a887d0cd06c21182862c1bd2239405e6f483010add400628192dc9fef43a42c64de984ee0c046f44e8ba73e22626c7c42707550cf619e8fcf078608b494b4d11813a1012552c20129e527a695c84d8892b0c0424a49a3954a268a1b1c03f06c51bde1b190e527bd0ade15b938f0b790d3625f807b069916ae10182c4856f22942de85f50a120adc4f48f43035a495c4c086f70b5615444f390031c491bde2b38d8f183a10dc42f86f68b5701fc15b85ab078a3a2c688808c8b573d0c92b807f097e15441759439218616ac04f93449e8701fc1758591097e428c162954d20ca058410180a3016210048c584049a23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41148419077232232340b98ddf0096383c05b947c802b0854122805303f642340c780151cea525c9128cf702e605dc70780b71bbd03b6060805f00a6104c75d840b24ea05b40768df5207e41dc3928313208a108c64c83d307ae0f6c04d8eb91d6a3a9c01f8ec1074a3f8a076c0c108263aec205927506d6326404d8ea7049209147598ea3077e1ca4393903b0cbe03b4a458eb881db104c75d858108323aac73a819b1fb203b410882d90cde01c220cc3d307b651d418b8eb4877f49d42098ebb17ca108c1e983d70a723ae21b5c16d08263aec205927506261ca43a8842307a60f5c1ed8eb91d6a57048cb4313805249d432b85428183014c2098ebb081649d476191031d4e027c723836b1d720c4c1eb842301821ca439384190e1e0efa1b5cec322063a9c04d809f00a60dac8818ea7013e391c0b684131d76102c93a85a709b63ad420c87290ea2108c26383d3299d106693a903b2b190dae64c80291c8e017c2098ebb24ea37d432985428013016c75b8ebf08263aec04a8ea70012487475c83130126391c04a8ea70122326402984131d763afc93a859d08320dac75a4419805e31441ea87290e4e03040f487070e1e091419c853723ad0dae75c83130126391c0b680951d4e014c2098ebb081649d41b58ea3244a33da1b5c045012a0244646822d1fb2072428e8f588013024c723816d012a3a9c02984131d76102c93a80090ca6196c32b870b0e5a33dc1b584230b623a8c18683d328ea3b0a004c0931c8e05b404a8ea700a6104c75d840b24ea2f9420c84230b620f4c76185391d4633dc004903b06d514e68c794748013024c7238091193249d4004854286d749d42098ebb08160daa20cc0931c8e014c2098ebb081649d43948725207610649278df4883302547538be5049609147618ea30b0210648c783ca8833025475382451d46092c76180910e99016e75f805b08323ae418e85391a76024404a8ea7049609147618ea328ea1d3603b8ccb191914e675f805b08323ae42098ebb08161d3433086670cae1cb40278ea7013e026c29c8c988e9b3afc02d84191d720c743a68c99013602647538e47049609147618ea328ea16041e98fd11d56213c2588e751b4a539c0cd8d048e9b106475c8af51d4e027c3a64af5863a092c1228ec31d4651d41e9825b0ef51d3620c8eb90112104c75d840b24ea14e4329865b0e9a1cb4ae3466f825e383a29cce47005249d42a1441988263aec205927508321ca439386570e0e1c3c32f85391d4e025404f809b1a76391c64c80290a8755f475e453988263aec5f28249049609147598ec31d4614e469d83d71d5639d40cd866f1d6a047c025941f193202642a190ad1c8d19be1de8d55090e122409594451c1d150e18a8399004a0dec2a190948a73024464c8ec11d8649d42098ebb023e3ad401783d50622475c19c81e90a6d106693a84131d76108c1eb83d51a763ad404a8ea704962bd202dc4131d763afc205800f1a76024404a809319323a9c02d85b1009e3b0c7608eb9023e314475a405b9932391c2098ebb24ea106402d404fa4ea104c75d842307a6013a02dc04d0e521c9432b8df500060162027cfd308263aec5f285b11d8642f414b400f88263aec75f840b24ea017c0078ddf009e05dc337400f80be104c75d8ebf0816016c7238099013e3264753804d0f7e3ae418e90dd1c46003c70785391d652bd6761811f1d8114e605b8c9900523a9c93a84131d76507c64691152982195432f85390b622bd288ac0b717ca11ac75e8f550206369286ed27508263aec39284230b62507c57ac3db105f3b0c08f8eb48f7f3264014804d1d4e017c2098ebb081649d41eb90630846084410a8725191a3a8c711800f21ba383c16c8eb280b73afc0b6805f08263aec205927500b619be38c866f0e4a121c21183d307ae445202dc17b24ea104c5f2804d1932026c417839f0732016c75e82370f7e0404a6f8af506ea11ac6d28fb9273e406a417c237105d49d62098ebb1d7a0e441c5838519323ad475b8ec10136047c753921d8b623b0a8c4cda5226f15ec75c51159fa63ae26d6c1331b5a485a881c4130b623aea86fc5b11d4d3f8e18b947507960d8475185690a3a423473a4f919d82047c75b4f758c4e3aca669c46d1d6d15ee095812f1c1e02c490f441388262f8c88a44cd99963a8a20cc1051d79104e75e84cd1d6a028c753824b013a326402680971a7600a402f80a11c8e0e3cabe865308263afc20c816d0e31104e051809d012e34ec0508e47099a3ad464c8029071e55f464686590d4e195432f8657020a01347538be50826383c09781671f22334c036806b0306034c7f18eb91d460f4c10883051b4a105c9f290dd1fb23acc0238eb705aa160c2bd81c9063a4a2c7e185208827195432f8653099a3ad40518ea70496027464c804d012e34ec014805f0142391c209959f0e323acc0b48ddf016e14e41ec8eb9093e521480a812b19a60b64751453980de01b410a812b21be3a8a209c0a3013a025c69d80a11c8e323432a865f17ca105c2098eb71d720c748c4958107a6109c4278f751b4a119c73f8539212a3d52266c0a31d4e092c04e8c99009a025c69d802900be02847238be5099a3adc20b8ebd071255f4329959f0e323acc0b6816702d23afc7078ddf191a02dc07882a718c65642856c84f1b49) (ReplayFast.packedGroup 6 0x3acc16d827702f23a8c00a8d3b012202540498c991d4e391c8f183050d4e428c0c440158012003c09592071d6602f409082db1d4600d475f817908263aec20580151d4e027c04d8e4719320134189959a802b0024007812b017a048416d8ea3240e3acc12780351d7e05e412c8215002a326404c8e470266369401d958a802b104c75d80351d7e102c00485d90bb62f9402a804d00524a1c3d48c8d1d720f6ca3b8eb4801f02a4723809f0132022c69d80351d7e0384044800f0f7e3adc00a8eb881c3104c75d80351d7e102c0458d3b0152391c04c8c99013e3a9c26280290e9e197c131806a8153104c75d80351d7e102c004816d01523acc0758ddf098a1bd4354818501f63af2060c3db27a23552054c0351d7e02a47ae83051d4e026c64c94871d7902a601a8ebf02da104c75d840b1989022e2098ebb006a3afc2058009012a024c7538e4702da004c0758eb3060a45e2009c4131d7600d475f80931c8e02547538091193249d46ef90371ace1a94350865700261e2c0768eb70b6220ba027c0090bb2176c5f28211042a045201ac00908263aec0278eb5011600d464c91a90ca6196432d870b0cf61c0c353872d03e23adc2368ebd1bbe061c6f78eb31c1e02a40ba80bd1b4a030472391bf090e127c1de8eb88183432c628812b243e3ae201ac08b009e3ad493a84131d76026c0488099006a3a9c69d8e471d6e11b475e8ddf02d236b42d88da51d8600ec06086610cc640e439d86a71bde12046b38e0f089204ac8ca40c188263aec5f28d55046604ac0978211042a383c75182d301c1022e04580991c8e00d475b846d1d7a03ec6ef4035809e3ad40488d3b006a104c75d83db03e21c34387865f0181022e0278eb50012104c75d8c99048a3adc2048177017203c475e82a724523acc0458d3a82ef013c75a84131d7632641228eb703e21c3432f9037012634ec1ed8176848b11b4757404f88263aec027840d08123e4476141159eda3a8a076cc9924ea530469d80952841013e75e804f0012045464c80ed1d5e040c1538ff2822b104c75d809b022a3a9a076c04f0012326407680eb1bbd03b60768e4705de2f8c0b4818720721a94a2a8188830f061c00440ed801249d40498d3b2982194c33d80ed1bbe061e6f790bf1c1d03b600480eb854e029e05c80f0809f013c7238099013e32647538009283e32340ce90ae809f3acc0278c99007e3af40278c9901363a9c182824902d6022c69d805f001249d4053810101f636946ef846d20363adca118053061a0c62053c05f0f6a404a027c16b011634ec02f800924ea01340148ebd020a013cabe86530cb219ec38c86a7049e0bdc6f890cb01d6383c0958ddf05b61392045d275012202540498c991d4e391c182816b1d7a013c001808a809f041484b957c801349d475e80a7193203b469d809501263a9c7238105009e0024abe8eb30cb20c140b594c2801303b469d84131d7602547538009022b16c43138ec2809f013c75a80ed1a76024c72380a7193200242098ebb17ca00ac0168da51cea045476181871d6e1c6c6ef846928e1061e0278eb501da34ec04a80a7023e508208ac0ed1a76104c75d809521bd022e082804d02d6016eacf8a14809f3af40538c9901da34ec0498e47020a104c75d80951d4e002493a805b0f16196432d86a70e5a16c46288ec31d72013c0458189060a3dd2076c0a719323af400484131d76061c75a80ed1d5e48a466940ed830e3ad408a80ed1c8e027c75380a7193249d42098ebb298241c43298211043208543818e751d4616c47ec8ec30ad216048eb8eb8830f04540768e47013e3a9c0538c9924ea061c83882110432085473a8ea30096072428e8ec0830f00240768e47013e029c64c8ebd17ca3abc0818da5015e11a47798f55191904560768e47013e3a9c2098ebb243a0f4c00484131d760f5c75c93e517ca460a076c0a7193200a475e800924ea104c75d957d020a195432c865b0cbe1a9c3968df11c1e045475a818707a60f5c0764187a4ea104c75d884f00da108c6d28407226d04560538c991d7a00a493a957d0cb61cb432a865f08263aec00483db1aaa31444279188814f002493a84131d76024404c8d3b1c8e045475a83db014e04ac099812f1b4a383c2bd8cf51d72121c20387ad0779029e0488d3b08263aec08a8eb507b6029c75b8ebd0132391c00492751aaa198c33386a70e5a108c045818501f611b46ef4115814e3adc0048be5062a0e64a258ec0814f024469d805f0132391c04d8ea71d7a00242098ebb17ca091475a803f06d60f4c1eb8eb9062e4f949bb919729e6121c707812f02ce061c08a80a72b1d061e2048053205e1a2c84e86a104be061a1b5c4131d76102475e800924ea3d9c394872720761c3c32f90b90183024469d80991c8e213c6d2806d018204ac097848704b733d47074245812234ec20992291d7505de04f8ea704c61dea076d4d11d710306427806d23a6462202dc09119323adc93a802f00b2194c2098ebb0e1607c2004c4131d763afc93a805b1d6e002469d80ed1c8e026404f8c991d4e00a400a8eb90f7e096c83140158132326404f8ea70182104c75d840b24ea00542118727191a197c3bd8211042a133200ac09f1d4e026402f805308263aec205927517ca0f4c1ed8419217a3ad47518317232e09141e58569002a)) (q (ReplayFast.packedGroup 6 0x4d04485436b808e379a18cc8fd16a211ec59143139e3e148a186c27710550bde53989f685a7187416e82e104fe53ba166c4f90a4d097e08692b681d74a5c075425d836a2a2212dc08d0b2a17ac7d3863309bd093e1bb94991e55091606480c713d908b62fa84a3000d088697e8006843b13dc14881c103863f2c1e38024842f042c17791a6842b0104058814501b107c60e9800083bb525486c855b25de50d49778a07141a4a2450741c982aa0cd4a3781afa0da29120d3c5ef1fc214ca004cca50011055651785e715ba51540aa8add0c620626177862b030f16740c2c26727fd05e66778a6282ef0e3c1c88eb082ab2d640bb8b590bc205544e5817916ae061455882e706024d8c9af810b03de43cc9cc87a70b8617142f78749221216743d2862f22322d320c2ca2f030a2d6487993990bde2d540c380ad2769061e5ac817916ae17843c48761250a2d4a0c2c17916ae2d642f081551396167451790f327321e2489485c30bde1dbc0d691090ada07bc0be87a5169a54cc1dc825921562ce20bccb59030a16b40bc418596b206145588a2f030e30dc5a94187830e457c0034187902e0ed4a4181ef09ee17ac0aa89cb011a3204495925d12d22d34a11810d0bba37942178fee830b05546f489ca82f351a45aa415582aa2b720bbd0f714d905ce2f381ae82ab05545ab8265145e3f145a981698bce06cc87e82cf1f2905560aa816882db09940f985e12a661e843048f9521e6138c7a485a10b46411c3b386cf0b86171c835857304420b340198c7482d315a410890a912d223b40c0906b0df2191c2f38a2e82ab0874517412f8b3e099c3ab41158372099ca2d8716815704b408a8a33015504b628782670156143c271830705de18e4a3f4115815609a44d881c7057a3a1ca3f80ed81c232ea075c8890366226a070c4b709720b1a055c269038e2ddc4f982bd1d0d02a672f89e881132bdc5ba89df157e0874524404f81520224027942100b617ac0558fb908d6028c1d840ab811247fc19d805b0156070c9d58a66815702240278269284102a6044804f284247fca368a6704d102262f5808909ea016c0cc8a81283a0ddc8b18aa68113403c02dc05b06764ef43b585eb09ea46dc683800723720d0404485db11a2075c30d8619282e013c05480a30c6d02a631b80970142116415c816524da367c6d881e918b90226a09919280b702a413491b71a0e001c055859d0152013c64b80890c56077c14f805a811346dc3068529291e0af404440aba49a013c07085af01550386054826881573c9c67581e91d4102a68db804f2556541c27a81db057a25b2027c015009d022670381dc809f013c04480a90a4a46e427d81da81530224048804f1a0e001c92691b707460d4c04d8099011648d4054860d0c32139c5bb8e871dce085c6a240a98a464784a4793ab03b9022e0be8e948113013c04d94de80b72ddc785404f809e13fc19d803d0bd6027442c8a6700b634f429085af0c1a18a40e28c550751016e1a7804f007a0d04a079163033606741a5839910b2299c04c809109fe0cec8db85eb057a0a5c59985af1c86016ca268071949a21dc3888dbc809f17ac02783990a2e501a036c01f12b5016e00081551e8d013e27f801523fe34f4010833b236e024404e8d590b2e340c1e5803581222294015ca4d000218ec0e98a68802b46dc15e40138cb646b2007c02b2afa413486540099fa611ba000c0151c8e000469d80911932003c095800901fe428c6d28041129d00260008d3b0122326404a8ea7006a3afc00a8e4708263aec0098ea3001208b4646401382da102c8f186a712b100260008d3b0122326402680951d4e00d475f80151c8e05b42098ebb081600242ec85db17ca069c1048f6d05aa383c759806100b5003e0008d3b012a3a9c0488c99006a3afc00a8e4702da104c75d840b24ea003c35286a70cae478c7518ec100261e2c6f680591d6a39d4013851d045a0722009c009000234ec0488c99012a3a9c2098ebb006a3afc20580151c8e05b400786a723c63a8c0d38013017203fc8518da504ee0104104807301b1003e0008d3b002602547538091006a3afc00a8e4702da00247ae8185060a3acc15390a2800300d475f80151c8e104c75d840b24ea017c02784230e4e1c94395865f0d4e003c7ae806d000200a46fa8c9901363a9c12e8070801f02246d280151c8e003c095812f04b5013e2098ebb07b6013c75a408988263aec01a8ebf002a391c2059275006204cc0608eb5009e4f44036404f801e104c75d83d307ae465c75c4015806a3afc0048093013e34ec75380151b4a0224347808b042208540278ea31c1e05cc0d38209026202ac735408b811219840498d3b01323264014800f08263aec119948d00de3ad475c83d3232d022600a8da5012634ec04c8c9924ea195ca6081031d7900560498d3b01323264014809f0012176c93a84131d762f940598015011206747aa830d2842072c0e285090a3a084475a83db04661c2419c40898132027c6464015813e0264054400f890e003c00a8e0f011234ec09781311c8e369404c809f011602a60238c8c81170024243800f002a383c0448d3b026236940598035247639b2044c0350012121c00a923b1c1e003c09580931c8e04b46d280b32abd0056007812b08263aec01a8ebf0816002405e92070242) (q (ReplayFast.packedGroup 6 0x23419b84bb17950cde0aa85e51c0249847d542c18556290c0bb8a19141610841608a4904ce2864210816d0b761e1c32587011f8e0554a5e84228583282c2f78f3c855705dc50c82ab20962892155c5e31f7a05dc50c91dd06520ccc8f3815482ef05dca348a4882ef19ec27585e31416131c3d582b304ce05dc1558a250582191c9a68928855718c42f4816d1f52133a0e4c631202d05de5058267098e178c0b681c90c8e4f8c51286f908520cdc494416d82ee291415583bd09ee290c4c6816d1492098c92c93e314150ef650583bd143236ac4c68177148a05b4524863127c649642fd43bd86fa0ef46b08454877b05dc0b68a490c620df415591cd0bd21ccca0e83bd25824db222ac4c706fa36ac155815508aa1acc521832903fe09a4677805719691ace0b68a490c621794505898d0c8e4c3c3bf8a39204220fa2fdd01d148505de15585ad02da2924a7f84fd0bf615640bb8a188bf705b48db8a4882ef290c6d58a0b055605b4524898d04d251fc0e387091d1e3a1c0bb85ff03da17ec359861b106d1c266d5826928fe071c74845fb85562634521947f03da1acc3ae85fb0ff628940bf81548cf7033c52142ab94160aac4c684d90e122914277955d0f021d7c9c0867b13e11c2626c898d0556453c521816d149215541348263181643f2155c4d902da29244c6859d0b3e291431894ff0c56290c17795130eca0aac505467b89b205b4524898d0fb219ec0894703856a07c237ac5f90f221e5c363864b059f3e04167883e82db05b467946a99eaa3bf20b6c5f5015605b42c7950903de26342f08dab15fa05b42fa8221136a413c0aa93a7278505b64c684d90d52005c08987f902da282a354d52f131a13d42fa85e10d52191c9cc877f141620fc999859d015a4e9a354c5e11252136408986410c121e4c37586a9021a28e42f081f321e6170c2e38edd26060ed430786648d5307cc8b646a189ea165c2f585f50bfa50743508007294a1a9c2198a188d4f0d048aa46a1a52a4ea2333c1e3034d0b061e9811109b2178c32086090f261d6438082c11492199c8ee8a450d3f16b4a2b87e48ccf0ca419a936d02a90b069cc88ef25da3a2c19a8a4502aa16b434f41118bc62894276811122fe444c1ea875a822328942ce859f148a044433387e50eca0bbc1554111944a292408882c1058d04462cf8a450b3a13b4347869f02aa044444c469f86ee17b499b868a8d1f2864745920522dd1a2e21b918a899f12ec21186f90c8e131c0c6902b0bc6290c7ea8595099e2df450c467b802e263418087e50b3a40ac382466f860209dc9be832b26c5199e318850909da45bc32680e88cc71ddc0de8265044a179c7dd82890266401a32dd5430d8117161959538843b08747b445a791e64c3c47e45a5809a4a1a2d0cb45162d133e04894471a210e4e658866a8693098c0fbc1b319624dc2089c113157e0e4c2d080cf1575044e54a84cf13fe030c1a485a702aa044c0fb8aab0b4a06b400390c91575169671889fe83ef04ac1c98813102a07dc55d9295011a138c55e89a10bde0994835864920aa05ac12b85a5216107de27181f68b4f0d24061920c83ef27fca7e8c5303ee26821a4c0c313fe179c1c98945019a05541a482c7035a4c2a2d1d30d21e5133e94789fe87270e4c2e281551542168c4d082631176015c0f686b30da6133c4ff45a3952a0e4c2d18aa104ce22ec02b81ed0d721adc3c386fd066e251404691d115550e4e4ff83930b4606cc4d0808d152a2a842e281550bca169a1c9c9ff0b8a0554550839308f622ea1c9c5c502aa251406685a31542198c333839311762c0402b8c648727251432d8abf0b4617140aa80cd0cc606cc4d083931b7a17fc0be889f09622ad489187370e0222ec54a92271d510e4e2e2815515422aac1c988ba8ccf168c2cb81b31341198e2e280da8cb717140aa8d7125b627fa32bd31d0f2118de25d8a8a8b8b2a542d189ff0bce2a8434185a7a80a2aaa2d1cabb0b433f144ff457b8da64fba2b9d2bf23f5150e6a1888e8a730af486945379116264406589ce8a67350c48f419787a629345258533032e51ba299c5930bda14cc17593f5149114ce5018a4d126245cc520810d149613ac92a946f293e182488980e90d3e0f6c09c8a4902f618cc99a452983722da2292d1271505097612e899c8a47031c4bc44ff8bce131a273ced9000d137e1e982c6892b0af424a41dd869e0772263c8990316131c0da889a898f0efc45084c7236d136e15984cd83be07c2263c893077e22842ad8891098e0bbc44792910989131e31c8898883318c4990830104ee473a1dfc8990c720bbc622888e83bb155c69e41b583ba228444c818b03690c2e3048f490e02106c185817b2969077644c83bf28b61e449769067113906d60da889d1126436444885e3280a223a0dac5e303ba21f40da91c683bb13ac319889303ba228420c85ef1f32164c8bd81ad066a0b1c481889483bb131c44888931f620772263c88f11261d4c3ae877f098b10847284481896e24ba211d02b1d51106645083bf877e167426c84ed0bc2444c88e8413883606b40708c9e877f07f444c43bd961213dc21b8c9d1d024b043038460876317ac27b8f6924ba07041028f6324f502ee3d585e909a218e41d49053017600846df846e875311d4a51853d24a10e8e06689208733) (ReplayFast.packedGroup 6 0x5074a118025033250ca02dc0cf11360d4c1a085eb00b613eca1282ac80b70d4c1a094230bd6016c7ed42ad819e0d2c1a783530682508c1e78007247a182436d87a70e6a227419485eb09f6177421782e51106114c1564883819e05f42cb93c128650ab61e78883041a0d2c003834f079e033c13482ad057a2252172c01f06a60d04a1183cf110622e417280cf246a50ca45cc17d0b2e4e6a450caa5002d22761a98341284617ac1bb855709ea1c2446844538186114c51b86e31565220e1a9834128460d2c06785eb09ee50947ed8b33034250ca1e7c3530682508c067834f247a0d2c2f582ef110650947ed83cf1666066c101800716ee22721e7c8a1060217ac44183530682508c7ed82ef019e0d3c91e834b079e05f42cb81c10476001c0f787a1208e2bdc7d593f9116f357c08943cf860217ac1a98341110650941a583cf1142508c7ed82ef019e0d3c91e820d116e001c9c58b77053e3eac98d8f04916f0c0417780cf069e48f40d688b711472ddc45148b79c62044245ace31148922862f58883283a0d0417780cf1142529413448a38f123eac36592e51365228612c834f247a0d2c003889d9f562bda441c51700b50ab69da889b055a016e289805a855b4ed444d83530682508c9da85eb247a13c402d8519057a50cc156862d0c5e18442ce90fd2782220a44dc51d057a013a278c5eb06ee13c42ab806d0e12458a44ccbb30c3d22566de8eef0a6d0dfe1bf82329127066463b4891999a3b3c0f38f16911f036c048809928d5220606d90c31f5235623c5c8810f15223627e8d37086e476462c84bb20b2536484a938d0501120e2638ffb09fd112622485f5090604440dc8b4089071b540f2802d111a223c08284832af9223e7248d2707b2392a446cecd1ab63b7a122c88d048a24dc065891c911310dc7768faf08e522063aa837a8f171e2c06d487d992a04043df4877817249e2427c4fd0a7a3f4c2c24179a0de18640bc4837848600f4877482fa4ae430a1fac3f5085914be7b58f7b0a5e3b7a415d3ed1f3d20566518c9b071e0e2476348138bce4b523fdd46f14991fe637181128fb3099c46647b5813a028407a43ff8afe16ba07bc7bf07fe1ed407b8c6a8f7f368c62b81e903ce36623dac3ff23791e9613190da8f1710dc1394787910e24544d7477b8ce63d3c7764777819624823b5c3351f7d1d7e33581128d471a8c8f8459182323f3c80c86750b224e8431185868ebb13ac86244ff89fe1d740ae81130f12192c3af88b72472452a3afc18b02251d763a9811321b222fcab888bd1f62062c45c8fcd116d1d5e175957e8ea7230c2638753186e22f23a9c8c3098e1d4c3ab8007035a168a3abc7930bf217f42f788bf0d064a5445c847902b91d4e87088c28e9b17841e98641000e3fa496c473ba4b245747cf415d898e057439d44db835a38c20aec15d01d253fc46d828b09b50576462815d11020994263874d11ba05a4074415d9146131c3a688dd0b2603a46f488b504de1d4c89288d72a8e3c440ae47538c3a231413384c70bce0c2c46b47518bce321c894860904b206b43758d4904751d360748751118a099c3a6855511b6167c2da877f263a131a3a8d1b70e991d3e0dc84c68e9b131c39dc74d11be03a49cc8e31251e06b406180071dfa02349da873b118d1d3646f84c701d238c494781ad0e4e057239dc8810bce2f0239bcedb0c1e1812396c47921a11cae25c8ba88e5306b4061920b000d1c9e2db80068e4b03ac894400d8c1a5484006471f80522302036c01900d91c666848cfa882b014420a4717869e4e4a1dbc4fd076d0c9e21b83268e1f13f480047098a022542359c4f528cd1abe1a793008d4313dc8fc469f888243ea128c5eb04a11a3e9ee8e7e8cf70df47b243c189620f022fdd373150d13c655391b8899f0334218810d14a613c4ab74455902e02aa21ac5550869113625c85e90d1a10dc8c68ef321d2506a214d4ff01d102eea4a80bb03f9108e76d860f0c010f7e1749390877b2b4c13289c0866f0ba416e42c18bce19040d9928283bb099c18541afa8022a0a088c177148a044431887f3148650dc088c177148a06bc26c8337144a282c0b68a49114a044452184f5000e1a840d6879704ce1adc32581eb0b7616d40e891050b3a11320d7c337141605dc522816d0b2606bc0ee81132a1207bc1608a490bc20b1c3048647035a1bac3c88f8513e21a845198a428583282c0bb8a4529fe1a7c521945b0df107760bb8a452b1205b20d7c1af14920b040ee8155066e28940bb8a45077a155c8648a42877b0b040bb8941148906be1608177035d0b060ee81550bca0cdc5128a0b280a28620eec16d0b260cdc5128a0b02ee291448183bd148607742bb8a190226099c8e887870e0229c44f88631058229221dec16d0b26240c1de83df0c620cdc5128a19066244140b682eb14923a2c3478db70b860964a498f9687bf0cdc51283bd14320cc4882816d0b2605dc52280670846292474593290bfa0ed43c8871f07bd108e0b685930c62240a1dec16d02ee29142d693650d150cde0b6859914160ef4524863104ce1abc19b43bd877a15444f39398877b3a2c9cc42c1a2ae1a82155c26b0bb905de0b681770556290c1608a25077a108ca9d83551f1216e2211ca490bde4e9c87c43bd8556290c1608a25141614ac0b6863104ce)))) (q (q (ReplayFast.packedGroup 6 0x5f421b859900fa0d5c0239088824f05f421b90590c3212f4a328eed0c0e4e5a00ac437002a09e413d8423024e065c6ed91a0832f00542ec827904f6108c093859302fa10dc2f68585004a065c22d83152afe18842374197824e005413d842302e310dc8d041278846164c02480470082049c25d8d690809049e211801504ee035c02480470b2617648c2804122e6049c0be824304b2463401d8027003a08440cb868d0c1e1814300829d05360a6405194631fa6213c2c2837b0b3a0df40b8911115e105c60c6844902e1065e00a82770846011c2c985d9230a035c8b982c7003a09ac1e48593018616142ce8593224a4ca40cb8a2a88473c742a3801504ee10ec27885d924b610dc1ab912b0b2605f47e985850b3a3bb40258351008a047c163824308463df412c9255220d151e21d854700963bb22a3c43b0a8e01147764547886e10ec1ab801504ee13c416385732256164c0be82431dda10dc1a8803f165611cc14e80a3197113c62c9817d120601e486a93271ebd10ee2c984f108763d7c481443b802a09e413d817d09e200942a383150ae614e421d912b058e0634595834d0ac515ce21b94270e6d158e2c9856314c616a22b1c0a31895151e00a8279233914e619f8eec89e3005413c919d002a09e413d92c1039511ae7be8f40802b00548958e810a0613dc2828c59086e277477690cd1db6183c27880ef24e20b1c0128351031a13dc2168733069a1bb423544f1802a10dc7768e810bda1c3c1a983512b1d11c628184f70a0a164c01280470076010450d856308e111ae7be8e72802b3a04282801508d6030c27b8c590b2610dc10885ed14de076cac780490076010482c918d01ae16e450d860f0afe160c2978605014613c483f87e482e337ec71d8d2518fa38fc71a8e4102e2094c2d244f1886e16e4297818d09ee13a4387837d09e114be163818d057a0d340008e3903ca320a235c17d086e17b4ac780d708d500560778e810e1e0df421b850301aa0b947e485b9079247bc28280c309ee13a462c8211002a063404a80a301360e9c0ed8cc309e313c422487231a4a31f471e8f351c8113c68f7818d086e16e45788449084a1c8c26344ab8b2610dc2f68ed1040a02c410a8f55143511c615e90f112d911ae2c987551eaa291c06c433d89fe06d689484c6802b03bc13d801f02fa10dc92b801506a647bc776868d213e030c0c6861903b6090c740809109d231fc5788c6f084a06d200ac0ef04f6008421b85ed002a0cf4346860f29323f0c300433d8032005402e91ef031a495c2f683a7057a0cf423582c7069a394c074446ba4ae05f41574453a2160e9a1e7c66f0c550e9e077827b003e14e2172c2e506a703bca4c839701de007c221909f04f646dc29c434da25e2412172c02105ca439400ad4bb01de09ec2f69499088612ec5888fc1002a0cf6221827b2b4a47fa172c5eb01de09ec06d835515aa3c82157c59900ee090a14bc5eb25fe2c4a11ec1e51d3501c6094940b0241016e0be84c1113d004602d807103fe46e411e80110a4e18342b7401180b601c48dc80cf057a08f42f585d72456004211ec05b00e246e40ff80cf05de0c0411e859726e6083c14b423d857a0abc2a8937904790abe003823c852f05f4a16423d84d22ddc5fc8b7711463eaca17407180e20c0411e801f0bd6006c0cf8023284a04a40cc833b00b63ee417280cf052e414c23590c3055e063419e8d2b0122025c1d5433da6f225e2157c2ad0756024404c815a855b0284153c09702b50a5e11e819904f2033c15e82ae847b016c0388297047a17ac27b83530b1e45548078b0905ca0c0406782bd069a258492583a70c4e1894a41861f298a130419e94a4847b17ac27b835306020a9c11e8fdb08d600f46c782ac874f528c29c434d852e01c4180834d00860ab42138e78869b01c414b8b09165e00942ed82a7074d0ab600e81c304122cca14bc0cf05ca48f4038830105de06b402d85eb055a507414b8453069a0f3c0e182bd009e155c9bc88a2879f17ac1e7434d869a2cb2229c5eb06a710fc269823d08e10a5e2f580cf00b60b940388301055a5074090845306a610fc2698297095608f42b94453819e17ac94a8595084e114c2ee8fdb0a7200f49714453884e176c1538453003a010c6814453a87e0e9e1ba847286a701c418085eb019e016c1728353055a507409082ef074e0f3ea1f8375079a50221d3c18d247a06b40e18043057a34ac4518cd127310d4e17280cf0bd60ab4a0e90c285cb033c02d85eb1dea4db421b80471f7213c430391a101de14e2038c05b00e213d427b82e50d1a183c2b742e580e2033c156c4f7035a0ab4088923d05ca005c718926d23f90b961729129127a4cb2172c2e5225235ec46142ad89ea13ec0e182bd275501c602d8071019e070c0238eed055a13c41a9437382621c7a1a9c1ad28d222d2156c269008e00f45bb82ac8697183c3088cfc85cb28dc8948ab2855b0af47848f031b6232ac225810311e501c606782ad201a165c03886a7201d01c606782ad06ea1104237833b0bd6507402d837528124034533859702fa3d3413b80cf09a604a45cd82bd1dda0b94307862127120634038834b01220e9c9a983731a5625e466885470a5d0d2e1d580971a5625e46688b0310e50b962cb862b113e49249a983ab012e028ca4e42ad8bd6) (ReplayFast.packedGroup 6 0x1f62f68437006a3da47dc807d095e4ba4509866480fb00d4102802b02fa10dc004860f08be11748ad91e92662176418b8290801308142c991690b12189c961800926a901de3d58015056500d600a91cd002a229400a84370bda00d403b8d4d0ffe217c8088fb9078101de01a84bd1f6200ac00a8437057601f405080771efa0f3413d89dd203602646f58cbd01fa3cfa03ec0351f6200ac127842d0352023403e424f806a005415d8fb1005601dc7be83cd1e762dd45b283b9168d06a67d8802b086e17b4216906510a64594aa680d51eaa04a41a182db26fd01f612c80a3006a3ec401580771efa49547a44077802a10dc2cc807f1af2100201acfb10056005415d818d069a00d400a82bb1f6206341a6807700fa00ac127812123ea20d421b85ed003e02c405e8efd0bba141c09284d3060606a2127d1f51f6206341a6938d049e02c48ec424f8bda10dc2ee848f10b24f9a03ecfb1005610dc00d8019003a00d425d807d264a1b8203bcfb1069a063400a82bb25d201dc1278fb1005600d42cc8546849f01dc7d8834d031a005415d802b086e0d5c01a40779f620d340c68015057600ac2f680770bb25354127938d23ea00d2127cfb1002a0aec03b92e9069a06346ff8d8b049e024413c82af018e402c15488ce855f49a450142a9978e3fe213cc2bb10f6029c6b5424f978e34ac49f895521fe252203bd2e91f620d340c68015057600ac127827923ea4f9c25d859906aa01dc9c34279869a063415d83cd04f2395c8ac805d235d093e0158fb1002a0aec0c6834d006a12ec2f68fb1057606341a684371db634bc72e4035885a3df472c402b802a10dc2f6855100560ca41a78351006a37547958ed718d2353c1278a35003e3c74307887701720fb4696864d09d2229492a82bb031a0d343c48e570ec2142c5a54273a102090a01ac01502fa10dc2f68273006a16f445284bd13ba1a2c06a957f26ca188407894ac806b09cc01a802b06521fea139c03500560d3c00a84371fbe292c4848a8904da449406180c713ba25f201ac02b002a10dc867860f1db609cc1cb82fa80573bb40158fc926da154400a87550f1a0aa41e48eed26da181c01a83b30a2a3a0201acf1924a63bb4346860f219e0aec9b686070aa24f4c01a42a9a6da00ac776878d086e011c8d080af0eaa0054346860f219e0aec8f7818d1f9215441e482a904f2027434242a99dda4db4015860727a509e615d818d114a0e641a68e5680571a343078015219e005478c868d0c321544776936d04f2025450d8f831f921d541e48095058e028c015427982fa1a3430c860f002a3c6411d82431f06024464690cf057500ae15a802a833f008c027c5930a0a013a093c5930396067c027c20323bd0106012938d2a09005600a80410096011c7764041886e17b4027867f002b10dc2f68041024e030c00a80d507864db419f80251f6243a44ed843a802b01040938437002a117482c8404802b0104093801502fa10dc2f6861908b620b42b14127809e049c00a817d086e17b476d85391dda3a0430c835106a6123c15440418a7601048958279055e12ec25e818d058e0d3415e8e5c855f10dc22f8041858a01042cc804f086e049c2f6909312be10b499882af04f23d3c2b38cd6858b0abc0208599009e09e42ae8fb101d210b47a78774855f17b421b8127009e01042cc8619063e4cc422e4041809e09e4093801502fa10dc2f682c5055e006c00e804121124ccc283846b2b4a0af4a3642af86c20b140be8a6305ca11ac28081271d0200540278507086e17b47e0817d23de32fc21680a3055d140616281271d020d8428092dc88d70b148dd4361824e0b142f6869e85cb049c21b8473062a0dec21b85ed1d0242d487182e4858b013c09384370bda03bc23580491de60d8401290e9058a1012235c01502fa10dc2f6846b0ac73fdc9cb446ba6da14ec2b1875523de09e42b982c7085a11aa2b9c0ef0dc1158e07782a320a63f24186454789763d2a29dc04f04f2159a027c04f04f20af2297c437069e409c008404f824e3a0427d8437221609e42f6853b0aa23bd41a7902726da412402794b10a2a076c297453b8bda049c21b910b1d0213ec27c8279271e4e7a13dc66507323cea13cc27b04f2049c21b84f3a2161aba13dcfb1024e10dc2f6827904f6416476d84051de646c4a69941b21d20b1499884f30c1a18041cb847320fe4f5c061843a89e705f413d85ed089318c430f443b8222108e3ed8112880b0b9406c427b84f2049c00a817d086e17b430c860f097a12bc22d86050c023a0477982a9226a193413d9465221d0aa6283863f1fed09ee7e0853b196e01b4829830c84f3049c00a817d086e1a349b68eed1f92186430786050c023a04a6c901f233e4e5c13d8d0d0a7609e465b427ba21613cc0ed92dd04f341fc18641278bb209ec093827924b64db406c8eec84f3049c13d827904ee00540be84370bda3bb422e8a6f0c324e5a093c12704f209ec0128315086e0aa4239829d0f550aa6093827904f60aa401292c11f620cfc18a809106860af421685671e7203a2154c437024e09e413d8025062a11cc14e82a9067e065c202898100ba3232202c437024e09e413d8025062a11cc14e82a9002a09dc19f819702fa260404d90890c1a18142b3896c832f09ec960412784f209dc00a812680fb)) (q (ReplayFast.packedGroup 6 0x388414f907b01220eca03dc0f9000609dc04382e90bd201ec0b184bf27e101ee0a085e9000609dc8c780870286005c0688207004a01ec079414181f2000c08c927281f3050c001801701a2081c04380f90ef20214032805f0282347416c91bf1aa634c40a2c30504d2351a0a0c06100ca051404a80911c3e31ec0f48e0a81f3000c13b808711a603ce2f493f081a3276c00140b181960552043c00305d20aa2042c1430fae018c3f685e703665382041c7d7101a018403187ed0366498a005c7b304ca1eda001c1430292000c00593510106466c0308063012a384c41082650fc5020e2c0820c806f0184031919b1c2a024404a829f1c19002e005800302860524058919b0c6217a403080632b0646649b6821f02a637f401b8083251a550c1e840838cb601d41e4403780c601848cd95832332385c3f285e9012231e401b857d012a507470992e110fe03fc6ba403780c6018470a919b010e020c042928d012e3f441e8829d1c3238a495280f90cd9002e0018143029202c48cd800b09a601d41e6400b8292050c00186270162466c31885e90256002c041806100c6134c8cc8e17043e054c2c48dfd097e10740ab8d75006e3872058c5e900c2017c7ce820d0b061604a6293e500ea344c69184670aa6209468d40038292050c2f48003041a16049a887e519e25312001c149029618c40a185e90256002c001808300c2017c0318ba1043e051c24f849d202a04a485b8fa527e2177468780b1097e10742be800502821f9469482ef242e03cc33e90390ee21a94068818321ae38143ea41478c6217a402f806325524d442ce83031d1234fc91982991a1e1774274857d1f4a46d40a38141000a34a407987b309fe1f044b584c68293050c0a4806100ca018c16b8e1b1f3a0824708819b012a382c1abc1e31c3d0b5e0a18149029718c42f4814b029a0d5a0a4c05f00ca018c6a08d1d0412007c03841438bd2019402f806300e60f0c0a1814905ae350468e92a926a204a4489801f017e572c10742d78292050c1e1807305ae466c1b083c122c90d861b0919a878304a401080b1013e41941e442d78292050c1e1929926a105261e1814300e617a4030805f00c64cec0a483cd079200848c7865b0252345468b929905321f920a4c5e900ca017c0318d411a3a04a485b849d003e177403b83c1041e13dc42b414391a60f0c03985e902860f349f8820502920b5c8cd414999da15dc48890bd2951050e039805f029200141e1806500c6350468e82d9040a347417585e900c2019402f80630c624aa43f284c30b3a087c30f81431a6211743de87b9253a1f0222ec06500be355a0a4c45d00e634740a482eb0bd2087c224445d878601cc1e68ced033e15dc66143c385d60aa62f4863105510f06030806307820f0c4088e050fed0f0e03080652046371a1e0c06100c6203c70287f4876731ec70881e51c150e5e40683e10fd90d8680a8fd30bd247ec9f84357843e187a1a9c05f00c61fc21a8c06100be39bc09d80c98192131a1a1d3151b8d0cfe6e387411cdd0bee737880285cb1fa498f86c8858b0f8440142af9daa0f82154c21f236909e613d803502fe09e415b89af133226e42f885f90f2e192c4e28e5084f70adc0aa827927d2142439680e884f317d428488a525e2093e4fe85930155085610881a98bea02aa0bfd4fd022103c628480aa814f0a2489488c301962aca03ec4c70dc613fa027c7f9022100fe2928110806b00ac00a817d0bda00d42c9807d0cb600fc25e80a7009e20d407893fb09e201fc11486a12a122c848ef40f1809e00fc01a85930bda005403e865b086e035c06a8215004a3d541018a1a809f05f401f80350bda005403e865b086e45c497480f101aa00947aa85ab009d03c625e9388814f05f401f84bd006a17b400a807d0cb610dc05380f122e24ba40cf802501aa4e22078c0350b2600fc2f6801500fa196c0be843702fe03c4a72417f81ae035410a8273004903c6053817d007e12f401a85ed002a01f432d802b09e21a843b18e81017a0a04a5282032065029e01f85ed086e5534046885f0cfd00fe01a80a718b200fc00a802b00ee17b403e865b0b5a4d9401280bd25d203c42c98c91111a3f4a078c5932a1216b4a75953f0acd029e03e8035007e005401585ed0cb610dc3c5910f111213dc0538e80808b0aec0c68a631ad634ac27f886d0ca221aa01fc07d00ee00d40158015086e17b400d80190502177462c803f08e20d5a01fc02b00ee00d400a807d0036006414085ed086e177427b925501d21bb47d8842d008a096401f80f1058e012c0bf40f19efa3d2201fc437007a00fc01d80911162118a022c02b1f62005403e80350bda10b403b84370036006414085dd0dda164c0be8045007a4b22022c02b006a17b421b801500fa006c00c82810bba13dc074807701e201140bfc2bb1e6103c601a801500fa006c00c828118b201dc0be902d1f060aeca10407d806a0814ac4802b002a05f421b85ed00fa12ec0bf8ef9132a3f3c7dc932527420deca0d862501e211da03ec035040a164c0be807d120606a476882e10bb253320d4c03500fa1ffc0158fb1085a01dcac485770aba005415d8211035217646ec8291062e3f4c03987ae835301f408c803502fa12f42c98903086e17b4360958f095601e4992800c81e34a4c768827f01e1) (q (ReplayFast.packedGroup 6 0x18e263805f12120ec44458b7702d1017e7e284c6806f552c510879c8017564c48240038006002c01b80790df21e442fc85ef0bbe01941088083060e0bbc799816d000601e43c885f900ca020c2e3805f00c60342041c00b04ca0196032800300f21e442fc85ef0bbe00dc83381111f8a215a032c083006e163c2f5800300f21e4403285f90bde177c27e935b2652080c042855723e64a54189825127e1021600180790f2217e42f785df010a00dc8338830810b00dc00180790f2217e42f785df0b5a07f400180790f2217f42fc85ef0866177a041c00300f21e442fc85ef0bbe00dc83387e280cb01e43c88003225a01e43c88037000617e42f785df20ce202a030c21d19f100de030803700ca018c8804037806e216a030c083000622942fc85fd0bde177c01b808500c209dc00180870022215a043d3bf214e4aba042c5f524ce143454d92ae80c3000c2fa806100c6021404380ec810b0214107801f025102168ea8085000617e42f785df041a1bec0718fd12532154a071c06100ca34747058e1104520d5a042c0852052000c45285f90bde177c032806301c6182c079901501f20de47e88eff214232dc02182a5282503e6036812881e7000c2fa806100c603b615e8e1481c70184032805f00c6021c5df8d151c3608d480683d0810f000c2fc85ef0bbe01940319015025202f4a4c802108863f441bb8bf71f863bfa042c037000622942fc85ef0bbe17f42fa86152052021480a8129024a5264a0e84bd06ee13d4592408580c2019402f80631a2a386c1f883cc806f000c45295930c7232ec25c932b024a0384814803681071e4403cc8430005002e3f680790fae000c02f806329fa208c00587910d8e389a005c00b010609dc00185f50bfa17e42f783010bbe18e485380112829020e03c808280f706b4076407980f21f2c005806100be1fb47a98015103901e6611882080171fb44028003114a0184032805f00c601e43eb800b104613dc0fa86990d921b9c3a28223072e06b400384e7103a39bc6e387cb04b6207a03cc8050006229403c882300f607d4373839702a21d3440d407b800601840318577011a2034043800680f3000c40285f1114a018403285bd0bf21e443728743072e2dcc40f8dc7006a2072005c05f00c60b92001c08500061edc00580c70fd9002e042806100be04ec34d86cb000601ec73487d6800701ec00187d30006021403d806100be1ecc0c080c7026a1a7437f8ea880070214030805f000604e434e86ff20d5000e00181b301c60212001c26100be018c10d800b0fc2000a005c6cb0dfa41aa001c08504c2017c031821b0d9a1a743628fed00f2000c030806502f6044431a95930fee371c09d800b0fe9021603d80030f861f2c04287cd0bca0d4a068c1b3099502160018079010a1f3c2578631043e0b44a78408580061f2c03d80850f8501ee03c807700f6044403d80d101e60554426806100ca017c19f40f38bce0344001806100ca1f3c94d87cc80f73ec403d40e38302131a03dc0790c620344001806100ca018c03d86990d361a547f4876f1fda411c0718dc70922124c3fa84c30b920f849a8880f0b3a062c00485751089038e06880030f9e1fdc41e83e1019a2044898932b101101ee068800300c2017c071807b0f9e1fdc737883c81c7000c030805f0f961fb4737881c80f7000c030805f00f604e41a881810f7501ee3e287cd0f6201ec06587c7055e4cac3e4400b8186002a068c0d12b260442068d59301a2038c030805f01e61b6434e8e6f02aa4d2409d40f3ab2644c4a39934902a9034606880792b26044c40583012b05038e06880790bd2000c3e4863105ce038c10f87c71c9e4d8c24c92c481c709b403c86312b06134ca9b860105de3c1c2ce924701c60da429e85df0be6074c14a864f0a69034600180d10f8a0abc07987cd01961ec2079c00301a203cc3e240d181a2564c08880f3a6920aba068c06100be564c0888155186a0f82043c1ad24c501e603c959310b9021602f806301a2214203cc0030fa2018402f885500f2217409d80c3010a44ac424408580061f44030805f05f601e6413806100ca017c031869b0d2a1b2c7f688511b8e02143f5400b896a52fc81e9243012e3eb4270832b1a39000e001800b10aa209c03c87eb010e03463628fed00c201941a985c10925002eac9800a810f000c03c87eb1e1a209a03cc00b2b26000c079883b01a2019402f8855010e1d1c390876f0282219c2bb8205033e218c07c807907c60cc419a8833134621220a0c00302fa002c6f18c6d10c503e60438fed00be018c5d087a081e70344001817d0016209c03f808d10c603cc42a80870e8a1d1c3ac876f0c96378c4338ced035a41449ec89890bbd03ce08e8fe481a3000c0058819058a1ba43a480872b262152043c00300c201946e38085806a2122005c85d0007308c043884d000618c4005806100ca087c14680d10bce021494d880681a3018403283430fe9021600186310286087c146808502e61f72042c5e700c2019494d407b80c201946e3926b2545002e0a18003002e034403d82d9001616043f2400b81a2000c03d82d901f202140a1806500be03cc0028d53028234c404c809f189a351c83e800a8283019402f814481e7000c03d821f05d217a40a6844880f70344001827700c20194a3c807b1a3a) (ReplayFast.packedGroup 6 0x6d40bf89cd134a133c611891882ff1784304953321ae38c437582131abe2a5a03dc5f90bde17f42e385c30bc205fc31c82ef036a01ec57c90d713c106d62fc85ef0bc2263c86b8a0e80f701ec629417f96da29140bf8fa10eb506469df801113ce3f146ee417f96da05fc4e64183838e0b1a0bbc5ed1f72374c7f88460828b1f9c2d1859d0d9205120b6c11104c61784319816d09c60c1c17791391d3105b62f087a30bf24bb42e38a0f20ce4cac31c84d9229a27e20aec1550c720bbc572923d21ad055e29f862a82a717ac1af4003800642c20a8c0031f19053600186708297000c31e41498366287a0a2c1452905050e8238fed021a4acc6f2414188820dd423741358bd2494208ac8f503022b9a07cc5e9100218e426881fd292a0a841d440d181a2142407c81b7145903e608a813500b60ccc06880f926861ddc47d814111ea1ce4a5b88708283016c1998920826b0454133811500b6044419993e322ea477426c9067147903e607c80f300b60ccc9f18e670a2103e651680f9139104560688a090a12016c0db81b908a22322068c03501a103e61328e2b2b0e1be4a5c40d181a2399c72f40d1898e0344071cfb1022103467d8805b00ae0454573405b826a03e40688141028e016c173808d01c64a541d888a506024d7c878830c81c7052458d405b829204d4071808d00b62c6a071c13502922c6c00381ad01c617e43c886d30ebd038e2f881430aae0c940a6405b80b6183c0a68221035a052c8018143252a155c192405b81c617c40a19481252a016a071c5eb0bf21e44369814d09ee08840d681c101c60a0c7c482aa829b0044452414b8bf21e443698221035a038c144834f018617ea0a4c135173a0522071c5f90f221b4c33580e28293195c2fc414181a204e45af8c370269038e4a180e3155d03460768b2301f204d40688fc516d2050438b8b6482833f145b48141035a2d448948ab90aee1e744ba4141828205249688fc516d105265a880cd12ea05f47a18b3f02922da40dc876a8293164c2f5814882831f6c7b48ab881a303b459180f9026a2dac0a08b6902962bbc1339241279e4a142cf87650e021ae436d8ea920ae05ac068414b81da04d4591852902832dac5778f570282293408d81ef02962ae4173935f025e29ea0a5cf570c121b6c2cb85eb04de44a489281ad0296030c4ba94531b962d420a5c2eb02934fd45b241418b2e155ca4093bd22aa4aac5a881ad04ce1e748948c8712ea2ae41778e7c81f303b47ab814113ae2bbc07c8b6527b654b207cc9d715de167407c877f107d05060a0813b0269051e26d8006828b07bc48041438bde2e740088a78828326b407986f313a2192482a863322a104ee0d98e3082732e74879413581da29047ab86f320b904ce52083bf148228b423e85fd0f2203e67ab864681db03b407c81331412033c51d8267145a17948db8559147a3f345118177096e0c2a099c0f902663f1409a80cf16be1eac159863918464cac1778973051e2ada09ac631019e193447b88f904ce54aa099c0f9019e506207cc133056603e2099cac9142e03b458788d5019604cc31c8b1a8267285c177830120ae44fc54f40f994be03a43188603099a2c7a079c26304ce26b2076c0350c6203b44c589b71faa19344e989d5258e526c4d640ed81da3ec458d40ed8c623f54326826301e63ec407640f398e24f8c50440ed84c603b45af925927c62b9a076cfc516cd038e06682890de643d2068c1eb0cd6064412982ff0d560752053c007278e2c2c273408781960a12042d50711521592041c1ad045901f690a800680f34aec5034063ab262dc202fc3292879003e36d871d098d002e467800b00be2422005c4c70bce018c00586411fd2003c03e80630016165c2f582e720d22412007c08d018618dc936400b80c6165c007890b0016131c2f388e9073219043d086090c8e3fa43b387010efe459c526826720ae474417788df277a51848aa81ad0382029c84c8e7d24d9018e007890b098e222c03190bb09fd018e4458265098e179c0318609228642647ca87010d9e1b6c17781ef20d60894141813300f1018e0d984c6801f018c52684c70bce003c3a980831212471c0d68f6927bd020e26385e70c8e1dfc3048701001e1d4c133905702d216d41778b151115018e03184c70bce23a4323877f00be24240418557098a0572041c00b00c6003c3a984c70bce23a430486cf00be242404186470efe19047f4924d1a7a06b414192e704ce474413588b311be33e438490c0810713f49ce8fd3249a08bc14881ad03de3e04445407990f601961358336801f131c00793eb1211003e005806311d223f426384f70b1e0194479825f036a06b40ff832910ca3f1c9d8930f0e42192c3808eeb11be4ef41a0930724460af452691df04ce415c75490f127fe0bd4007829280cb018c263915f0b1e13dc47484c703fe4b44194815d263a4daa031c4c700c613fc894806510f6018c27f800b11fa131c03c834d1f6e513c72d88f280f3018c27f806510f6002c47e84c70c6601e426782ed27be1af4479407980c613fc319800b11fa019443d84c7099e00d4479406580ca4b5c031833c80cb018c27f84c700ca4f7c89440659116099403184bf09fe002c26385e709ee019489481ad03fe485419485a71e924ed420d8c9e80cb13dc263915f1db1))))) (q (q (q (ReplayFast.packedGroup 6 0x8060958aa901d208b4532814913824b7c18082e726be37a459a8245040207bc13b910b1f122c6406684dc848b17ac2ce859f0c5e293427a85c4829308b4532812b04222cac07485eb029218cc18083cf2589052630d824515a603a42f3826502924a9c3ce8cd516320d545864245835a1e7458c85e715a603a41328cd50d062c32116cad3045a0ef4937800a845b03a4173826d2a962c642cb8f11165505b62f990571ffe3fd205ccfc509b10116138825102aa02b412880b904f617d40cf804502da0ad4116893b099a25ea116c0cd14fa4b345b6416d815a09440b6811300da1e4436980ad04a202e413d819f28a625da0b6c5f51bd202aa05cc19f010616f2056c04500f708b40d68e3102d901160cf82510bea093c2f584f504e216b42c7935b102e02b413d80832a7e0c74022820724f605fc0d69003274a091493e4045849e09c42d6935b010654fc02285eb0412524418187ee808b020c13885ad26ca093c27a807b169e02b40cf827b26b607bc2fa82510b1e054c40b85eb0cb605f4696802504d602e405e8293035a0b1c29383ef0116096402242938bea0a0c80186db274a4802056c5ad015909ee1288110849f094412780e9050a4e62127c5f504e2020c1274271810622920b0c4bf00ea40240b041d984fa538a0cfc08304a2067c09382e9114a17d405585eb04f6280484281d9023209c42c8820705b241e48bb4271897e4f1c91680a1166107664528a010bea02ac0ec82e904e20d2c9e342718bea02ac4528f3709ee17ac845827100fa4c5c93d427b8106067c09385f501560ba4003900d1ab209ec259811d1fba33f4012427b810609440cf81270bea02ac45281d91e6e1a3c97841d98b1e13dc2f582e91a7a49341898af31eb241e417192f90b22465a093c2e9114a15a409585f50422164c2bb8b73040a56240398241201e157c15a95571302495c7788d51000209340ca8d7d198200f409385910081067e041825104f6067c25981d9052643cc4528a85210e4912149c4d3033d07660cf85f50106229427b858f03b20a4c1e282cb23d6128a149c19f0106229427b858f03b2001c8f585eb052632947dc42939ab2071414085dd093612841a58d0083b3229427b808d00f6001c0e084d3088d067e14a8083114a0a4c046819f03b21a3c12892f0852b09440418f44852717d40558083273243cc45282510bea17c453f93a5238a0cea147c8b702210a362c785eb13b6081c1749363023209dc25f89572b2201d48049438850b11e4ab5425b9bd2564c9fb42519846062c1288083114a43cc83389f484a3136c163423589721d5a117c523022108a627a91ab218e1482111d07923bd087ea3f82038ebe04420eacef3246106de30c8cba836b13dc90a81ab835a0b3a0b6c5e10c821e4c03689f50bf104960b684f504ee17ac03d8fda8013002403c8ae50107455c03640798c6201e4570864d001203e40aa4079801204942ce8a0700f226aca348ae50fca0c04ab98a9080f30494503859f15c601e456f852b001237a454881ab15ca01b43c886d3010619aa0d5c125140e00242cf8ae31bd22a44137807915be1674a4181ef245e1f9417790ea834f0ba495040e189ee0382092c12515ca17bc0928ae5034e172c2778ae3001201b43c886d3140e01e456f852b259608b2092c07915be14ac00481ab135607240aa9571024906ae50380091f3e06cc415877f1a861b1c3698901285207bc4ed8a90834f069c82a9441001201b43c886d3140e078c3358a911bd20b9c6b28ae280f3281c004807915ca195c0364079940e002403c859d0fca0c040da4079801214ac39d81b7039226aa004c00915be07545728a5700f206ac570400984060754572807915c2295c3188a0726c226ac0aa9547001107d63188d3303ea3402004d5930c72390c0048302843b134410dc32103f9080e0c5815483ab295c503826d040601e457085f503a9084e174893280f301e45728a570be217e43c786dd0f221b9436988a5140e09b410982ef275e07441db81ef1abe2a44ac493711355084e799815480f353fc03c420384262b9406782028427080c4528221035a295c8018a068407080c5728adf0b7a308c13c4203840641b4570420395be295c8e48a0683eb025c9a241ab8356281a092cc232b262b6c5488a07129a036c6a18125021a35dc0f5c0f9056507568e18adf0a562b942b292ed0f221b4c14181ad1ea249342748ae30b3e199caa841b7940e06d656b8a90835713ac2f9857b0dbe1da47fa911b270106a689285cd1d0506461a382cc82ff486c003416d838206aa070c2e70bd6081414883b125f24fc2036c06d1f62044403680e109b61c9a070c06d002a06a2036c5fd032205b4833863309a2537407081ad02fe05b42fe88e1098e1364036847d257228c20b6c5fd0bf217bc38885f90bde178431c82ef02fe5154507407b83864974003406d86ee01ec2f5859709ea01f403686a72949053644e915482771bbc0a6407b8bc201ec09d863909a207f483382ef0b3a05b40bf911309c6261420d9311061105b631c82ef265605b40bfc1fd0b3a178488984131c6105b62fc85c70bc2136486b90ed13f104ee2fe85f502fe04ec0b6417f958e0044055407b8bfa17e42f785f500f605fc522801102762b1a0bfc5f90bde564c31c81fd265618cc37982ef0b3a) (ReplayFast.packedGroup 6 0x43c0ab8b80821f07a4abb403380522e1c0198bce80cf013401485eb0bd2157c5cb8c0d03ce2fc2026c0290bd617a4026855f21e22e5c6068245005217ac30b8613033205b2026c067009a093a033c067005e15042a48c390b62310a026c067005e01345cb853f173216c45c9404d80ce00bc0268c2d185e14fc2d88c30809b019c017810f0a7e229c03283ad009a0912087c21100ce14ac01785eb0ba217a42a5856706fa043c0a481511856122c386865f046607a45d5889317b905462d88066829317a461d8c270496054460c82b9053e0a8c61081751779043e026810f03d22f5a087c5b103d22f72033c52b005e00a430b8613181a301c5c385410a7e300460783870292019c5d181a7047652cc5fd957905462ff45dc825702ea0544322810f17fd069e014802f181a15046008c07029209245e74067805230346038149179e17ac30b85e90bda184c0338243034d052601485eb0bd20134ab28893038e2ffc0138ba304220dfa087d523180901360259564805f013401781cf17b100be0a4804d005200bc0878029179e055e0f38bcc821f07a4019c1e517c100be026810f006605240ab822d04320e84017837d04a6068481880a104be194c3858c1506de304a12fc0292afa2f140f48bc284a700a430b86130476093e2f585e9015509262f585e902590866014824e82af05240268029049e14ac3b64149806617a42f58b970abe043c2e98b7b213e41fc5c4410f809a17ac2f48567172e2f6c61e810f04e900ce129852b009a08b4019837d02ae2e045ed8bd517b20e840178bd3029200a45e785e903ce01645e680fd17a20ae41518bb682af094c014860b04322e1c5cb81e302ae2e0a10cc22d005208640f48c00843300cc0148219074207a4606421984a608b401981cf00520ebc10c81e917fd08661be852b005207a45fe81e517f62f8429f8c0f04ae105c01481510f3e05d40818bb9176202bc85241cf80522e540f48c08806708b402685eb0bd2019412f81cf00ca013401485eb0bda09d45c38b8b171e09240298381171a0d741f383f707a62e445bc840f006608643d4816b01422dfa13ac065005217ac30b85e90bda184c1c78389184a30041ae83f704862e9c10c867a84bf2e045ea838917b108b6129822d0bd617a4a93422d972e30f41bb810f8c2a185c305861300ca043c1168049241e248a129c04d00521db4129402f805e2e3401c8b8084a72e5c127cc0d048b07a45ed416d9376071a026c5e9057a01340b68c12845b17ac2f68395208105b602580290bd6185c2f68613038e2604653836507ee09ca026c0290bd617a45fd8b89183a159c2af839b0a56305460d804d03ce00020a4c6530e160dba026c6150c2e182c30994f9009a307c44c841702061e7a087c38f185100be017802d17a501360239564805300a4087822d0c26185c2f481490bd617442e980950cd215340b6862725e500a6087822d0c26185c10885e9056a05243058c110c5637cc04f80a30b5a2f2404d8095183205acaac8669174a0134000816d0052094c1bb9287182e2cdc1d5422d8bd20ad42f585ed038e2f440d3c04513e5043e04f81490bd617a405580a3012a026c108810f0a5617a42f6837d06ee0af4a9495611792306460a840923021c6c1b88c1317761c34077865f281e2184aad416d8bd2043e2f58567021d05262f585e90abe17a4087c2bd183903a62f6804480f327cc5d640778972069a032c0e90bce01dc0328079286a2b3a074c065021e01dc50e94c901d1043e0748077164e53fc03240798852019203bc07900ee019407c8aca80f3019413393a30bce038c98c407780ca01e403b822d021e08b403c806501d214ac0ef87a504d2074c097827517be4a044c389bf133e05b427b82ef048a03a403281490bd2452421b88890d26149a122d2a9203611a48a48460845b01944f58a55279a264a03cc065263201e41168a552502264a116c07926320194087822d2502261a116c10f03a61cbc0b682ef0c7226e2087c22d140901e603280e90c6201e4046872b1d2e016c122857714c2093c562810f15a1093e0978b28848b03a4032863100f21cac5308acb04ce09d408940798a560194122824f140a01e4624894a849f4c6403280e90c6214ac133827504be05b412782ef2856044a12fc26704ea04bc4fd84d90c823da435a8fd6849f44f40b64245a6320194074863113d6295452e893504ce2984ac9805b099e29447d582ef2855000e07f8002829305240db81108293186c30c860d01d2163c44f814913522b4412290bb151d09160a4806501d2163c30d860d0c32227c122822d14a9091630d860d0bd21df2116c1731351052603285e72502186c306861901d2227c0328149132603e44dc414982e6186430d806501d2183444f858f137e04bca7f89bc8107400c39491ec80cb020c1388064810703a40328083029105160d981448293019427b814913d6011426d84e6840300d40224149a1ee019650f80e90292258c032859705d617ac9fa8b2a80cb0ef44e081b30292258c56985e70c1244a486b8f950db62aa417781ef00ca0a0a0a4c14901d2080459a8b2b2b262c8c12f8fb116310806595814904de552c58c856901d2449406188af161a179cac99243153a2c8a0a4c5e7155208b4532814913820b9c6f4935f166a07bc100811b1499)) (q (ReplayFast.packedGroup 6 0xd44ec405b80ca08a421690c72281000e034800300b62b9a019c2eb02f1000e00191cd0066016c0884069a39a000a019c00301a2473402d8b5f00d2274400180ed00660234a5e8155167a23d4197877680d34f34001405b80b60df407c8003800609c4034400380d20204001808714b244b43c886d300d200cc504935d135a02342bb8007035a02b2043c0690102000c019819f014e06b404385f120061bd43c2898b03a2074c046868f1479021e009803300d2067c05381ad0b1e27bc2d186c90f020b3c4cb82eb27ea29d2040c01300d2000c040827900664ff40554081800602ac53b8069225a1e6c3808ae9010229c455b40818066049c03440038066000c043808104b62d7a040c033000601a403687910da602342bb8007035a0204056ca090cd62a4a040c26700d201b4019808d0f2e192c0568081144502b60a38068800701a4036879b0e021e5c35b87910da600cc07980ab0b1e13dc05689ad13163aa418382ef0006037c0d6822103fe49340bf84a3262e4bfc109910d2865037e4c5828903da03fc442400380d201b43cd8701135a0c1c754816b0fbe1e5c32586b70f221b4c019812b000e270c0d685bb0b6a0a240f6841f04ae000a056c0ab00d201b43cb864b0f221b1c06f80ad0356001a056c06900da1e6c38080f301be0c1c17780ad0065037e0558069028a2822056c0ab09ee163c03687970c961e4436382cf107e06d40d6859d03fe05fc98b948325fe084c7ce9432810f1424055820100d102068e8805a80ff0ad4685406996ca308c019404d88420192019c04d098e2324019807f0016179c03488eb096a0772034c04d098e00cc05688f700fe002c03488852ae2019431a8871019a0e8c3ed832f010d01a602688c900fe002c05688f7098e179c13280df11c601a47ea940300c901a6026887101be238c03488c900fe002c05688f704ca084406d8739000a02548b092eb1d8a020421a88fb0036007410583c90b5e36ca06fc04d10e200cc05688f70422037c39c84c701d21f6c27f932b056503a6026807f0066200400540df896e0d54a8085b708ca10f4a6c81cc815b013403f80d10015021e27f807911c501fe09c8032809b013402d406f83023fe410b8d80809b021c01a807f00de037c5b4804d15de060405680c707f6275a06fc04d00fe01bc5778181015a031c06f81ad2395037e009807f00de00cc0268aef030202b40638087096a037c59f87db268e2ae409e806913ae165c3198e4e81bf0df43fe406f809a02b406380870de611fc03780df0302417c2fb87910f321b4c344810881bf00cc37984b515d24ac40d682c7209e139c1aa859515d613dc1ce8aec80df11fc01986f3009a02b406385bd00da44ec3c887990d2e1b4c71591db0d1254d40d681bf09be01bc0c0932b152501be083813d026e01bc0b781170cb902b604380ad018644ac01940ad80fe2904379847f141217dc3cc8689009a060499f408780fe04cc026873900fe0df40228aef06322d440c080870d0e4cfa026c07f124e25d423f80ad009a447c4b340ad806601fc4ba86f308fe17dc3c886d3124e44ac8f7918d01861014898893880ff00cc400837d03d500ce5738033022625c408884c911e900ce019807f015a03445af40ad95ce044405692e726ba06b44e88f690d662d8c0978b60815b2b9c13386d70da6192c37c926480ff01fc53a403380fe29d406f8b65006602b408840df80fe22945b2408381060112056c083015901fe009830100fe09dc5738b6512e21f94954859d01d2037c4e840e9822a1c1206fd2df27ae0c340e485450b8901fe0228015057e2744573806d0f361c043cb864b05163e1c41f906b2706103412b816b05fe212c09d407980261202033cb0909ee10dc25d95952791013606380cb12cd00ce14585bd008a00cc25d8fb114864d2c8f64033808a00d40c1402989ee416c27c84fb06b60f7a009c0130c26185c01485eb038e00f4653819b26a500a6019920f01d2004c01485eb0c2e17a43098bd9259227ca019c0130c2a185c2f6888f0c2600a430b8033048603a42f585e900f100ce0488012805f0e2c03240138292019c026802f005217ac30b85e90c2600cc0e3823f02a2004c5c98b8317122e145cb856706fa14ac2f482b90516461c35887150b622e6429e810e8027184c01486170bd6071c4dd801b047e260492b85e90bda079c5f68bf10ace004c4178baf02062fba009c37d17e214ac0098be72352194c385848b06ee2fa2009c5eb0bda337ca91956317d22fac03f908f01be1c540098bae82a3052430980290c2e17ac0268033038e26ec00d823f1302495c033852b005e17a42f68c07170e2fcc5f08bfb181a159c1be815717fe54c4a9195631812301403f8151211e037c38a80131761055e29580290bd20ddc600848b0e26190c15c828b230d054601485eb0bda040c4178bb0829300bc01485eb0292071c0cd907b0422329c025804702a2301c5c38ba317fe2ec41ed838d20e2040c60441518292066c65380470096009c2f581c7042241ec033804d005e17a40a881e717da2e7c5f38baf17e208cc1ed838d061e41c45f481030b6214f461f4151805e052483d819b194e012c01385eb038e084403385e917262de45c685b104660f6c5cb8b99061e14f45c74149809a00ca087cb8f06da122cab340338066) (q (ReplayFast.packedGroup 6 0x94e00394ec84a3001c526424f800e53da125c007149d092600392bc848b001c93f423f800e3df211dc00716ed08de003926c846b001c486422d800e4fe2114c0070909088e0038a988443001c57b421d800e2cea10dc00714d1085e00389c68413001c5154203800e2b62100c007168d07d600388388357001c4b2419d800e25e20ccc0071235062e0038a1082bf001c5014151800e27da0a6c007146d05060038a5a827b001c4e74139800e277a09bc007136504d60038a828263001c5564125800e269a091c0071565047e003899c822f001c4aa4115800e252207cc007132103de003893081a7001c4b7407d800e211a03dc00716ea01ec995807c81a30c04a9686332b2609dc8d2830d1f1e05442b7407b800e136403d897f0bce2a340688b5d1f7651ca068c0071f622dd203ec00716ea001c5618fb1000e564c001863309b201ec4bf84cf16b901ee03e863301a21cac03d40d1800e2bfc4f280d105de13642f390d681a318e403ec00716e901ee00380b9004d01b62ca8345059901a69f9800280cf10e4001405b84ee029a003c201000e09c42fa807b0155001e0038294808b029c148943105ce0a441028138800f09c483382710b1e01a40a6806500da1e443a18b09051613f42958007249a34f418992c1050a01145a285a1052e06ac08a8f5920f2063c0eb842f0a9e000c1da8df91e023b94249824d0d01011602d8117053608a2003c067000e01f4068932700890346033800700fa070c00e801b04e2163c03484fd23be0114999820880fb019c00382710b1e01a40a684fd01a601f4068822281a7001c0d6806d0f221b4c092820280cf09c40348067008901f6806931680cf163c193806680d301a427a807d1502066419d40d18a2a403408a40c1802a02aa05dc5930b1900c61978064804f02ec0058a4b004e25f40638afb03020344013800b149625f40638030817702ec177863916e102ee525802712fa002c54491330da61be457d81810611009e0558b7101a62b0401380bb0006002c525863300f200d45a58b5b01824c2426192c51511034e5b88fb101a503462f38ff9268e0bbc09b813d02163e4c8d389e281772bec525925509661ffc560826f01760344892912905de030c0d68f5f1be5034e7f3913d14962bec25c80d182be2bec86b89e281832d6c7f392208177292ca55912880c7179c3d040318fb62b02013cafb149649545b880631f6218e4319800316b60bbc86b89e3042625f4304954b099e1e74380826b088a2b02012d1cd004a46dc3d584d10c7207f4150811f08e9009601287ab236e009c11682b304d247bc268863903fa02ec177829f0542156c0a08c9508ea4bbc44b8c9f046e12e40bd80db1ff21efc07b8542804b009c0e39571043a009401391b70f56071cab8806504d2147428d86350fe640346ac9593013a0dec35192fb1e22037c068940d1c12048c2989075199e00c440a82a104c65044487403181ea21fa012d1b7004e071c28e95710c6a1fcc8068d5900860244012819d026a025c1194027804e025c2688027085600c431a84e1004e46dc05180c10c321874139949d0ac24edc10792c52399030631a802701461fccab880f903e900c6050802789a208dc049823504421eac8db823b09a24d4429e85af0ad2086c1be811f046e027c704907505de18d451492572b26062c7e9822d0422000c2fa8cbb0c32187425c94ef1a6a310487790cf265607bc829802701a600c478980c11b9a085c24140c1a5de47dc670844b001100c62058031018212248318d1881833d6c0988cc68063091466d813118be313401880c0826335b4242873f2941034e11f8891048a3dcc1228e2f19ba37246ae813101a509168eb840707aa1eb211fcce31eee37dc7b08dcf1ac63dc471980fd07b20dca11dd571043908d611682330442012c8db851d1302062c7d88364806304c4018906318f508ce37883ab00c908b604c809d28b1088611084d12421088611082191975088604b809328b1086630c93c4842f35bc07e8c6083ab564c00140138026075210ac01326cd084e009823483db004c72241eb80262b320eec0131101074e00985c483a3004c3ab41cf802617520e6c0132895071600983ea836b004c63141ab8026239a0d3c0132afd068e0098f20833f004c8c7418380264fd20bfc01320d105e60098ee882eb004c7ed416f802640120b6c013203105ae0098dd682af004cad2415180263dba0a4c013222d051e0099412828b004c91540e78026039a09dc01324f504e600992f88267004ca69412f80263ea2093c01328b9045e0098690822b004ca12410f80264252084c01326ad041e0098fa681ff004c8a340f38026068a076c013063d03a60098fb881bf004c26a40d18026135a056c0130c3d029e00985dc810f4264893825c80c309dc03040838026509c2ee4069808a01a489580a7010e00d41b54069a73201a4032847f077e020c45540a7806a01a445280a7097a021c2fa8065057602b421680d108ca3a947a78f2e81a3163c27b834706b6034400f819b033a2a8c8ef40d186b60712056c03500d22294053808723de0d1c1ad81c500d2021c2c784f70336564c8ef40a780d2021c0468d59201a004c21b86a8810f01a445284f709ce0112040c4b1000501a6022806904f20adc7bc8d4b12bd01a610a8251008a) (ReplayFast.packedGroup 6 0x48f418284b5247a016c30e861900fe045c0438bc10331021e3a882ef030e54b203fc2a9096a48f430e810d0f423814894814303de06b405d806680db1b0c248810d01a5016e25c84bd00b648f48fb822080b701b425c82af097a48f43d08fed00b6055436183d502221ddc005406d8c32004c25f861d0c1e0824098820300da06243a8406d897e082430c80130262093c894405b8c1e130c31682ef097a48f425c86190026187411081130222435c3a881388083119c1194029809a16ea010c58f0027010400182e90306005c00983b50052016c91e806d0b3a0082036c0e504a101a609b875d0315008609c8e990441004e01080030052019c02d82e9030648f400980170ad218243d386db0e92124c08581d905c20b8c0f0826b0bb2023c2c38623020e55540888251010e0c5c9b44021800600a403382e9030648f400b8fa30f4e130c3a48493021601a403f8021003a140c2c2859d02120464806806d047e444a08cc20722c6422c0ff4109800602aa03fc029247a000c03382e903063e8c26187a70e92124c0858069002e01fc16a938d0c5a0d2c3078b4303fe09c2072c817010f009c09c875d022101fe17481830052000c033923d0f4e1d24249810b05be3e8c2618069002e01fc30786290b3a04e411d822080ff02b4311845480d3016c00182e90306005c92485830c5e18a416a860f014e067caaa816100ea11640b14067886209e202dc0030156000c1748183002e542410385ad2652004ca9f805b00fe551473f405b863a005c27e82e9097e04ec1ac922d03fe0284a7440298026000c1748183002e016c0149509265216b4033953f063a5224742955480cf0444001801709fa0ba425e808701863a0421b921304fe0b6c5a18317021100a61748183000604e401482e90306004c12893610269016e17484bd023a019c16581d922e20b14a0d402985d2060c088401380060ba40c189db0026005c1039363023209dc0f680d704ee000c74084e90052484c01383290eb5004e1748183000601a400b923d00b63ff42ce80130f12192c0728011047e16ca072c2e90306000c180805b1ffa005c03480130fde009c001923d0f121d8410080e5066a09e2072c25123ba009a009c2e904ee276c2c0828d00ea004c2008403084e028414b405b85d2060c91e800300d202b49b1811d13b607bc08580170986188402d828d004e039409e8009029a0994492405b86020a54072805b027a053427b93cb004d01a600182e926c60474085860f097a4b1426180e504f1010608e82af0605000e001802700824ab40a8404180060844095807b2b1237a4102807303be157c9a282b500023bc46a8824d032a35f404d8cc0801b0ee42f386410f423fa43b3856d1f36172c0f78283035a1632001c06905d2165c039824305d2165c0348003008216342bb818302a2096404a817503460bbc00641a3990e0882006c08d0b2e18b4317800d0b5e13d49a793bd034505d604a809f05d2000c02082d505b62c1c31640698386070417485970306054403484f503e209dc0ba41f1835a4c8c09a4069838215dc03d815104a2076c24a82b503e205042cf818480830ba42cb80410986060c0a885e70aee01ec04680690402426c0aa406985d2165c0c1857712060d6c1a386251142506a020c07300d215dc04682d105d2165c0c1807b057a0102034c2e90b2e060c04681510bce15dc03d830d0406167c1289155047e47da020c3b926e6165c31d842d014645540ed8f05013a4094000400382a215dc03d808d05d2047415792df113e000c312862105c20b7c0f785db04d617641658073076a4afc9bb81632a7e0be40618251035a0a1c27792ce80070abc08e82e9059e01a400185d706460102186c08d02a2061410140418b2e0104a528b430a4d0b3e08e82af059d0216a52808482ff05fc46c430b9f8a009a184c04d04110c1e1f28138860b062c32386f9060a0444a2b8e08860b13440884303839a09ec00142ff86fa0ce202cc37d00b108a61be822880cb0e1403242fb8706019217bc38700c90bd61c4806485db0e3c032405780ae0192172c47b00c90b661c0806485af0e4403242d3890e1302168c487079904a624381288007129400142cf894e000a165c4a900050b261e28002858f126c00142c5878e000a15bc4970005047608e8002855f12cc00142ab895e000a154c4ad0005073621f800281db03b40e640d19bd20342152c04908090a8e01288d28537178c8e342978dee0d7214ac5d71ced05fe28482c882a30b9c0a8817f02210546088820902a201ecac9800307720a548be8026852b0a542ce81fd02210a562cb82950ece04441738f11247a1e8214ac5970412054403d82e70222564c0738f110006062c91e8f9b28aa07bc17782d282a30b9c2c98151052a48f20a8cde902a2562412886410d6a3da40d6822d1efd0a567888110847748f474c407f8aae10b411f823b00fd00fe01f800702210a4e893821a84bf251c496895304be3982142c111022651fc894428181d20a0213dc4d3000509e60ae813c84eb449c08f4271838e04b415e8e9282ff16640bf425f8dca1b4c335886f1abd001e003951e804f001c0134087800e021a0d7c007035d0576003815c845f001c117425d800e0bda005c007001500fe003803e84b7001c29b4257800e0d32044c0070111)))) (q (q (ReplayFast.packedGroup 6 0x6000807b000604c4111811302be179c0ea83b90f421e243b3864b22ce0944319815f1f8a099c01380290b2e4ef43959461035a04543ce812280070054001815100f600340ea803f000e0b9c9af81ef0602054426e859d04f618ba01fc00d0006075401f400d80f6003402283b90401011602282e726de4b7a022c003007d00862cf8250801b000c0a8807b01a200342cb802723ca011c149400d80060344173807b01ce00840a882e703fa167400640218092086a000c00102a2562412885e70f1218243b086db008a4b1c0134001802a04c40af85e70002190439881230862044c31982130232017c4ae80268003075401080351bd256240ef82b5035e000201ac0271f8a057a010c1d5022613dc07082912b123f2c13e82c50109005e0108003002d00c617a8e628057322c64480651909004e59781ca802300440108017036e004a008c063006a00ac995801502ba02ac0088007015624841948031040222b40d69098809312dc02d4035806a01b40314047843a03340d5403580c6005412e8173049100ae00a8063049209d49958138802b012400a803501550056024801505720124005802b008e44ac77e823f085a36ec0438cbd02063cfa043c09900560124005804722563bf411f842d1b7639640808f3e808f00d402380870d1a147c28b851d15e63a02043c02b00921ff40248087005600547d8842d047e0aec0c682571cb1021e04390610092002c015801505763ec4216823f1bd63cfc07e80fb197a026472c4087802a406a023c02b002a10dc25e845b008e33a427a878a80fb167c03d404780fa011c057845b02e101f622d86190056012456a85270a4200d403e8565002a10dc853810f050101f60158ad5097a1874155861908b6149c3bc8069803e531c7ee402b809201a477b802b015501a60248069018600ac00a811100db179c7dd8289226206cc08f406980923bb41948ef5004e00ac0968fbe809300548e6403b9a42311c16b8d1e802b012401d8fd5002a1554341877b00d247bc9b6919f085a0dec1194069807600540248fd50aaa4c0200ac0490076005421b86010c1a183c57984f30d1900ee034918d001601b401d80d7031a095c03e82bd00ae320a03ec04900d24634008406d80d201241ad8eec80d3012421b806d00d253940cb8453258101a6024806d1dfa44ac034818d04ae002c216823f045e3652036c049086e01b4059910b074e01b6024801500da327480693c880db036400a933d0092030c21d8b0523dd01a62978049802a10dc02486190c1e12d415584bb01821814036947f223a02a42748069014d01b602484b5097a063400a843702ee2bc413489b128fe38da034c5d904ee020c4cd817880930054060807d0c6a1a3440094951db60a9406a8049086e01b4034407d8222005476d8fb1018651fc84c406d8bb2438c18d8675089a01b403e814f1caa158203ed495002a50342b085510b3501b62ec82e905c60b7409f929f05fa4b72034c0a701060c54a11406381c6021a010c0210211016e91e830505520a2c91e805b0c3209b4034802700ce018c03d8203046a00241dc843100da094427a815305a20ad46dc406d89de1dcc8b3406984da016c034806d2a9606aa036c069247a4c8c3c481bd0ec200dc99c807a80d309b4154923d00b6187430c80d3001201f410e87a10cc63ca43c491250ece00dc12981ad037e1c84062807b228a13b41dc9121032607bc1968b6f0481018e99181ad00b648f430486db22621e2432587a10ece1864033807b00c608741dc916704a24ef40268e5080c709b43c48721019a10c40d5915304a24ef4026803126b100de034806724aa009c02d860900c61c0436d81ab043a085ca2980370261018e02d80630c823fb439880e500da037c14d825081cb066492f813c81bf06c40df81ad00b6182436d87890c961d840318fed0ad2183c036825123ba3f34848832d048a034c03e82a92a6a052c35f81fb28f6048c8b492f71d9101b6307861926525614ac483b509860adc03686c3024501a6101805b022e019c92a80270c32037c09b81bd00d219e4513825081bf080c02d811700ce009c01a88130011019e030822100c2019c088407f860a00d491e406780c213dc02d861d0c1e01fc0338113026a4b149b181d326bd019e02d806100ce179c0ce80df264606b40ff92d1065208fc183820081bf0184033860f01be18a4316859d05de20a4132813881bf016c030852c80ff457c0308063208e09bc27b805b0c3207fc0ce954b02aa0aac0c8835b08ae48240a382f10269019e030805b0c3a019c137915f017607bc702819d2a96055408682aa80cf018427b805b006a0b4c0338fcb1ed20a4416294a480cf044c030c4b5055201fc072806101be047403340618c3213dc02d8153022e08d4101822300c23b14a2f813680c313dc0308e2d2b121c640a0870304a1037e072807f096a0aa406f811da47a016c30486db00be011408cc115019a048a022c4f7008a21047b4405fa47a190439886090db613dc892828904d606b402281ff00be048a06fc0e500fe016c25a923d0c121b6c30c84f702a6183c06f862d05de435c02d860f033204f40929473258a047a06fc05b1d8a0aa425a861d0c32130c06f8fa3076a205c2ce8e99042e066409e82492ad20e8a072c4b5010f48f4182407f896a) (ReplayFast.packedGroup 6 0x1d143a58fe90e02013c0108ea91195016e1da802503de514492482c900fa022417784c3091a1d2c375828e800b0054002404599c2323c17a9574804f021c14c80a6800b011403c8049004e00147a7806f010a23c411982b300a314f4044807d053203b2022c027000a01447a78045046500c664480311ce10146013807900de001400a801191e2144c00840398b2a1582016ccc9047a3b2a013c015004e02bc002802d1942017c024882f0566036c9528c9300b6078c03d8cb304d204bc7968025007206e408840399926332401c812b04d2084404a8c4f00d61984383865d009201ec04f806104660bac02885af0b2616349248cd90daa0c4417f4051825e01440248ce700fa18a4a5380cf04aa0a843568cd918ce364a057c005295e02bc03c806f073e5262016c005005a0054a579375016a02cc0ed8157015e11ca016c005004e005401640cf85d604bc0e880ad257e08ac36a856b16910006ab88000819b4e8c00040c588320002060c2a3000102f65da800081634cec00040ab9a660002054c64d000102269a88000810f4aa400040858fe6000203fc733000101f63f2800080f717fc00040798c62000203bc555000101862ac800080b3156c000403d9f660002016cce5000215649ba81da804f00048db8001007a00142ac8061005a009c0ed402d9d5a3b7c02c802d020a027c72640599dbe015422c8ecb002a010404f80db1dc239340958cfe805b000476f855b026639ec01680590cb21cf41144061807a001403b81e50002156c2638015105e3a3404f806080ef079401e91db22d500f60f3803c80df1804000406d85660122030ce9d020a390201ec015007a018400081e91d3e39ec2ac81da80c34dd4002403d800a017c4174005800201dc037806d00c2018c2ac855b009237342ff898124ae403c6d4807918c20e7c1d281271b86370401e870d2346373c03e8dc5000a197435d807a80fb54449f28593005205f41f88836807b0004037806100c6156c2ac900f1b5201e4630803d0396066c6d7818f1302495c09380771b6a091c0368211208a197c0fd8569000a3714a888d32800b0004037806100c615648078da900f231841d28dc100da08446398091000901ee00080771b6a0184031855900de403c6d482470ab601e4630803d0396063c0368211033636bc0fc82bf03f615a404c8d95074a37041cf8dc31302495c0938dcd0e16468c6e7849d2a2235fc6e28167081e105203cc07703ce36d203bc00100de01b4108806100c615642ad8dcd044e08c48078daf000a36a40ca824d013e495c04d8c611952013402c86530caa1aec32f81f900d60afc09581211a3d01be000806100c601b46d082110ab201246e6806f1b6a027c04d809518c2001465481e5009a36a402c814503be195414f81c90cbe4aa4035849d1a3d01be00082591b4201b403080630ab207a40f18c611b5243c4048823880db000403080630ab609a46da81c71b42099c287406785d602540b24063a36e0002030cdd11b9a018c6e182f518c219cc03040658a3a42ca031c0611f5e00540008dd10a8236a42aa806100c6318418a93131c05018e000831521ce155400a836280c337346e082ed18c201740308db51ba237346e082ed18c20b646e192771b5200f40f18da080c337046e682ed0136318202fc0cf0001016e77181e503c6339404d8f24809b04140818d9480931eac0004047802a42ca022c37b002a4a9201fc2e502a900de0328c8e804b00940004035800200940aa402982fa069a013c01526e900860588110802f4e142164011821e503a005c00100ee041c216400784c61e1a000c0150002018a001c0bd014d000600386330002000c03c80108007000c11b800703aa002c00b85e70b7e045411186390302512200bc12300123fac0694003800e18cc0058001025e09e40008633025e000c2f385bf024a2f041114007801605540108017000d0086010800b02aa032c2f381a926123894008819d00de0882010c00b001b0554003c0cb0845000e0b693e08003001c001807b001a0754010802723ca00048e08208804318cc000872b004208243ed8015008d0086319872b03aa000403d83b9004209441688029060a13d42cb878922be1c8429393bd065201349ac40298bce48f4116948118060c240518c32804307541dc80010b3e459c3b783670f1203dc2e08f8a801b044400091290442001c001807b1f8a06b41b3864b0402009c2cb8267005206149de8020800f000c00082bf01120004003800d0fb6005412d400d800e0754319807b000207cc2f38367263a38149dc86090d961dbc37c82ef0db644e47cd857103ea080c1dd82f310a241ac0dd9042800f062c0ea807b04120ee400082bf049603e4319820d000e0b445fa40079df6454486b4003801a0444185800d0222000489481ad0fb6030c0018067000e3d7c0e84007801a000408887db002a001a006c00300fe18cc0018211002a05f401b81a68007000c08880f1004e018465d4003800604e40d991290001000e0009573026e48e40c2400180020044000813102be049400182510366098c2f38e5f004e05a403e90fc8007057c09281b304c6179c00185ad006a520c0f78f948007057c09285e70c121b6c9b885cb04c61e240d986cb044a1dbc03d800307ae15b491c81128007057c09285e72765)) (q (ReplayFast.packedGroup 6 0x94050842d012e01140ad400d8036002427f8725098d002600a80250222009401080090132027c00880070f7e06b400d80252252044a004c00100760034014809b002e009400a85e70022002406585cf1b11002600494430199003601d8001001a004a00bc01100c619cc9098017013602441758a3f0066017c41b400d8002004403186732426006c012800c8027004400380f5000a013c0ad887d00920a84043829d008603bc0da80128053012401a8011000e03d401782a1000a021c0278c7f08da00a4119804b005500d6008809d01ea0014153402f9ce2013464440058092006c15080b70cee021a000c02502220094020801b0002031c211400180920004150804100c600940c6801101ea027400d801500a600d408980cb10ca46cc002841100b200ba020c04900020a8400d8079098e13fc00a803500a6133c020405384f63ed40134041898e179c43682670199007630c861d0b190006024807d00020ffc00a801b010e01e42b78579249200940c68011000e018c13d8961005202b4053808305a60a7487383fd01ea01042634001809201f4043801b004a0634008800700c601e4029800100b2005401d827b0052029c041829d1b7e007402e80f5008300d427f84cf10e5000600085af00f900a623492188003006c04380530986009403c801504f6258401d80010b2600a405d858b05a60fb41f481ad26a60ed402080a704d6015a000c001004a0634008800704d2071c43487871b1236140f18d8280af0a0c36880351fda1b0a029c07900a601fc27b856e80a701e42b7805f00fa15f40438015004a006c00385d9056213942b4808f007611b4274818d0022015c029842515e1014e6c88d731b0a361c6c68053081e1e5202bcfc510e9006e003806300f209dc18092c5018a01f415885d702920ffc97a89db2a2d00460038079002a036c00880a900360c0406289db07fe01f200dc01b0022017c02b401b80360054008805f105e01e405480db004a030c2c982eb03a2056412081ef00b60ffc03e82ef02223fec089405b802a036c058801b00f2074415792a52aaa164c2c2859d002a036c00d807903a2004402f882f02b2086412c92ef0f05006e00a801100be20bc03c80a9254a036c9ba80070a0e07ac06292e1041e016c05882eb04720f2c12080710035016e003801100be01e4054801526ea4a9428380c500af00941424011802a4a9406d8025000e018c03c80111e9e007c11980a3085a00e409781dd10fe008e01f8c94803f0124031805106f5006e04f809529e9001e0248063053e01f429f80790ade532c0d0801f29f2021c012801504f603fc9ba81290016017c003818d12c2000405d878710d235cc6c38d831b1a0b0c4c140078092018c14f807d2996021c13d801f01fe04a400a937502d6001c15682330092005414f806300fa532c07f808704f6002c02f802501e610bc29f80790ade06940d080230036130c1b28de1025e0ed424687451fd2087a013c04904f60734013404f813e02540ad404b809603a40e585170682051a00bc0910c32186ca354007809202640488007053e175c043849d02b64dd4952816e800f012414f81cf00f9000606d8211002e001c027805b04d20994000806500c200d2000c2110002015c62d94470122017467781ff1b36006c1054065838e245c6ce4061830238049ea405b802e0b04088404f898e005c1604007802e001c16084c6800f002400b821101b600ec01281b305121b6439a800700ae00fc22785cd0691001e0c6805f038e09a46c180071b3900ee0128110802f00ec13080170199011609480c1298d00f605c89068077350c29980c90011000e05f80028017002c00d805c80170054005403980b6018403a8cb48017018c027856100c6008c027837b003e006c42c803d0466002c293803900dd002e012803b009e00f4011837b0466005c00f801b08362164216800b2a0629aa00bc5e50069002e01e8023009e0dec11980630a3600ec03c800b085a011400b93730036573c05582c70429011630e8069010100f603c806b009e00ec02280630a3a019401e829f01fd01ae00f804f00760114031851d00ca006c42c80c480cb077c1598c8c808b018c01d8023009e0dec051809504660054aa7851d0a3209a4173932e8077018c011804f06f6011400f801b00da00542b0885900f201240a380dd039a04a403d823300ca40d49d6806b12c202b41fc80a500760964134923f143615bc0f782ef0542097c07a94db023621e203dc01f0046006c027806d0ac221640a381cd0252005402480dd00f200941bd80450146025c216815b0072258405681c504e60fcc29381ad0336369c03d856f05421ed203dc269098e13fc43f805b0726018403ac2fb1e3501ae04680752729013e031801f003648dc03681d700d6012402785530c4e3c8a037c025085901ae03681d70036008ca11801f246e0ac40538469010d018616c82ed195d016e6568f0f05ea3c52015c02b05ae0bdc7324045814202640248063008a01dc0278233002a553a027c023003601446df80bd01124e34076404580c601240128093014202640bd8023003e006c1bd85610466216428e851900da051c0c6842f002a013a01bc045006e3252027c01b0046508c0128079275a02344ab8401076a016c9c5829f0ade021c16484c3091a) (q (ReplayFast.packedGroup 4 0x56c002812900a5002e04d8079000202a400180250132005401f8cef0122001c004950f0036002c1078d390472004443487871b2d000e00380010012543c03c80a90036000c0068091013633bc0059202801b009400084c7001201e4054806300ee003404f80a30026003c0158030802701e4000800d0146009404f80030152018c03b801b0022001c1ee80b1009e019c0bf88e506ba0abc016925702510036024800d003613fc00084c700f202a40318077000e0144a8780390fb2470401e400f9f8a2bc2006c003004a000403c80a9000e00240068037085a0fd41fb943a801b018c000807700f202a40234009809201e400080a900a2018a001c049003613fc2638079000202a40318077000e09a443f81c701d60e4c747805505ea01446474001803600940008009098e13fc1378003001a015404c801710fe07dc44340038036002427f84c7000200440318269013e013c033810b055e04a40019073003a07bc702400d8012131c00d84ff001a06b43358009001d00360128009098e006c27f85e7001a017c7dd866b0e9e23fa006c001001a01e403f807301150036004806310fe003402c8b1d0026000400d801100f201fc01c81ff003e02ac166827b0c32186c09493888027001c000801100c6003402c8513004e004c7d780368027) (ReplayFast.packedGroup 2 0x1241598079004a018c008801b000201dc054800900060014003800b01ea063405083dd01623b4a005c0490002018c150829d00fa021c2348148800f018c0008077000e071c1348005000601e40548025002a008a002c00100f202a400d80110122026402e80190016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34556 : (runProg 6 (evenMask 217) (s34556,get4 s34556 0) p34556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h48 h52 h54 h56 h61 h64 h72 h76 h84 h90 h96 h107 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4299 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1054,(R Z5335 u90 90),Z1054,Z1054⟩,⟨Z1974,Z6506,Z1974,Z1974⟩,⟨(R (R Z3118 u108 108) u123 123),Z7299,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4772 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1282 u90 90),(R Z5490 u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2264 u43 43) u48 48),Z6782,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨Z3427,Z7501,Z3427,Z3427⟩⟩,⟨⟨Z559,(R (R Z4884 u48 48) u76 76),Z559,Z559⟩,⟨(R u127 Z1592 127),Z5653,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R (R Z7683 u52 52) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z770,(R Z5193 u90 90),Z770,Z770⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨Z2761,(R Z7064 u108 108),Z2761,Z2761⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4443 u48 48) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5363 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),Z6582,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3245 127),(R Z7356 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4797 u76 76) u90 90),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨Z1373,(R Z5525 u48 48),Z1373,Z1373⟩,⟨Z2339,Z6813,Z2339,Z2339⟩,⟨Z3469,(R Z7566 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4940 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),Z5683,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,(R Z6928 u108 108),Z2607,Z2607⟩,⟨Z3675,(R Z7721 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z5228 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,Z6053,Z1856,Z1856⟩,⟨(R u56 Z2828 56),Z7090,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4563 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5395 u90 90),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6702 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,Z7406,Z3323,Z3323⟩⟩,⟨⟨Z436,(R Z4822 u76 76),Z436,Z436⟩,⟨Z1459,Z5575,Z1459,Z1459⟩,⟨Z2396,(R (R Z6846 u28 28) u52 52),Z2396,Z2396⟩,⟨Z3522,(R (R Z7595 u28 28) u52 52),Z3522,Z3522⟩⟩,⟨⟨Z681,Z4967,Z681,Z681⟩,⟨Z1741,(R Z5732 u48 48),Z1741,Z1741⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,⟨Z3733,(R (R Z7761 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨Z897,Z5256,Z897,Z897⟩,⟨Z1902,(R Z6286 u52 52),Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z7147,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4679,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5447 u48 48),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2186 u108 108),Z6743,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,Z7462,Z3375,Z3375⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4849 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1497 u125 125),(R Z5612 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2503 u108 108),(R Z6874 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3579,Z7624,Z3579,Z3579⟩⟩,⟨⟨Z702,Z4997,Z702,Z702⟩,⟨Z1761,(R Z5818 u48 48),Z1761,Z1761⟩,⟨(R (R Z2715 u84 84) u120 120),Z7026,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3780,Z7809,Z3780,Z3780⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5298,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6406,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7221,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5344 u90 90) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),(R Z6518 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7303 u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4778 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5497,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6788,Z2310,Z2310⟩,⟨Z3437,Z7515,Z3437,Z3437⟩⟩,⟨⟨(R Z572 u28 28),(R Z4892 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5658,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6898,Z2560,Z2560⟩,⟨Z3641,(R (R Z7693 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R (R Z783 u8 8) u48 48),(R Z5198 u90 90),(R (R Z783 u8 8) u48 48),(R (R Z783 u8 8) u48 48)⟩,⟨Z1827,(R Z5990 u28 28),Z1827,Z1827⟩,⟨(R Z2769 u125 125),Z7071,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4469,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5369 u90 90),Z1105,Z1105⟩,⟨(R u72 Z2071 72),(R Z6622 u52 52),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7378,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4805 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5530,Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6824,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3475,Z7581,Z3475,Z3475⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4945 u48 48) u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1712,(R Z5689 u48 48),Z1712,Z1712⟩,⟨Z2612,Z6934,Z2612,Z2612⟩,⟨Z3691,(R Z7735 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R Z5235 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u108 108),(R Z6094 u52 52),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2838,Z7102,Z2838,Z2838⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4583,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5401 u48 48) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6716,Z2136,Z2136⟩,⟨Z3333,Z7415,Z3333,Z3333⟩⟩,⟨⟨Z453,(R (R Z4830 u76 76) u96 96),Z453,Z453⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5590 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2426 u43 43) u48 48) u63 63),Z6858,(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R (R Z2426 u43 43) u48 48) u63 63)⟩,⟨Z3530,Z7606,Z3530,Z3530⟩⟩,⟨⟨Z685,Z4977,Z685,Z685⟩,⟨Z1749,Z5739,Z1749,Z1749⟩,⟨Z2658,(R Z6988 u108 108),Z2658,Z2658⟩,⟨Z3739,Z7770,Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),Z5269,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6310 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),Z7160,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4067⟩⟩,⟨⟨⟨Z267,(R Z4734 u76 76),Z267,Z267⟩,⟨(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),Z5462,(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u87 87) u96 96) u120 120)⟩,⟨(R u107 Z2228 107),Z6749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3382,(R Z7475 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z517 u43 43),(R Z4857 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1536 126),(R Z5626 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R (R Z6879 u52 52) u108 108),Z2507,Z2507⟩,⟨Z3595,Z7637,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),(R Z5014 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z5826,Z1765,Z1765⟩,⟨Z2719,Z7040,Z2719,Z2719⟩,⟨Z3786,(R Z7817 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z5314 u90 90) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1952,Z6422,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7251 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4391,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5350 u90 90) u96 96),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6534 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),Z7326,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4787 u76 76) u90 90),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1359,(R Z5511 u96 96),Z1359,Z1359⟩,⟨(R (R Z2319 u46 46) u61 61),Z6800,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,(R Z7520 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z618,Z4925,Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z5665 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6911,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3647,Z7706,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R Z5206 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6006,Z1836,Z1836⟩,⟨(R u126 Z2806 126),Z7075,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4487 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5376 u90 90),Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6650,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7386 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4809 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1393 u123 123),(R Z5544 u48 48),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2382 126),Z6833,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3506,(R Z7586 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨Z1724,Z5696,Z1724,Z1724⟩,⟨(R Z2634 u52 52),Z6940,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,(R (R Z7746 u28 28) u52 52),Z3710,Z3710⟩⟩,⟨⟨Z873,(R Z5241 u96 96),Z873,Z873⟩,⟨(R Z1869 u108 108),Z6126,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2888 56),(R Z7118 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5419,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z6731,Z2160,Z2160⟩,⟨Z3341,Z7438,Z3341,Z3341⟩⟩,⟨⟨Z461,(R Z4838 u76 76),Z461,Z461⟩,⟨Z1476,(R Z5594 u96 96),Z1476,Z1476⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6863,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3563,Z7612,Z3563,Z3563⟩⟩,⟨⟨Z691,(R Z4985 u96 96),Z691,Z691⟩,⟨Z1753,Z5766,Z1753,Z1753⟩,⟨(R Z2664 u123 123),(R (R Z6999 u28 28) u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3753,(R Z7783 u108 108),Z3753,Z3753⟩⟩,⟨⟨Z917,(R Z5285 u48 48),Z917,Z917⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6362 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2951 121),(R Z7165 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4115⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4743 u76 76),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u57 Z1244 57),Z5469,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6754 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3388,(R Z7479 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4863 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1554,(R (R Z5632 u48 48) u96 96),Z1554,Z1554⟩,⟨(R u57 Z2524 57),Z6886,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,(R (R Z7650 u28 28) u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R Z5841 u48 48),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7049 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3803,Z7834,Z3803,Z3803⟩⟩,⟨⟨Z1028,(R (R Z5320 u48 48) u90 90),Z1028,Z1028⟩,⟨Z1959,(R Z6442 u52 52),Z1959,Z1959⟩,⟨(R u57 Z3022 57),Z7266,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5356 u48 48) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z6550 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3207 126),Z7336,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R (R Z4792 u48 48) u76 76) u90 90),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1368,(R Z5519 u96 96),Z1368,Z1368⟩,⟨Z2325,(R Z6808 u28 28),Z2325,Z2325⟩,⟨Z3454,Z7533,Z3454,Z3454⟩⟩,⟨⟨Z631,Z4932,Z631,Z631⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6924,Z2598,Z2598⟩,⟨Z3661,Z7712,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R Z5215 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6026,Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z7082,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,(R (R Z5390 u48 48) u90 90),Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R Z6682 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7401 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4816 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5564,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6841 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3515,(R Z7591 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4958,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1735,(R Z5710 u48 48),Z1735,Z1735⟩,⟨Z2642,(R Z6955 u108 108),Z2642,Z2642⟩,⟨Z3725,(R (R Z7752 u28 28) u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u20 Z879 20),(R Z5251 u48 48),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1879,Z6190,Z1879,Z1879⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7131 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4655 u48 48),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,(R Z5435 u96 96),Z1182,Z1182⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,⟨Z3355,(R Z7448 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4843 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R Z5606 u96 96),Z1487,Z1487⟩,⟨Z2495,Z6869,Z2495,Z2495⟩,⟨Z3569,Z7620,Z3569,Z3569⟩⟩,⟨⟨Z696,Z4992,Z696,Z696⟩,⟨Z1757,(R Z5772 u48 48),Z1757,Z1757⟩,⟨Z2700,Z7022,Z2700,Z2700⟩,⟨Z3763,(R Z7801 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5292 u48 48),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1931,(R Z6386 u108 108),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7196,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4205⟩⟩,⟨⟨⟨Z290,(R Z4747 u76 76),Z290,Z290⟩,⟨(R u121 Z1276 121),Z5483,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6767,Z2256,Z2256⟩,⟨Z3415,Z7495,Z3415,Z3415⟩⟩,⟨⟨Z551,(R Z4878 u76 76),Z551,Z551⟩,⟨Z1574,(R Z5638 u96 96),Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7667,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z5040 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5954,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2749,Z7060,Z2749,Z2749⟩,⟨Z3823,(R (R Z7844 u52 52) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z1044,(R (R Z5327 u90 90) u96 96),Z1044,Z1044⟩,⟨Z1968,(R Z6493 u28 28),Z1968,Z1968⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7288 u52 52) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4285 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4307 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1056,(R Z5338 u90 90),Z1056,Z1056⟩,⟨Z1975,Z6509,Z1975,Z1975⟩,⟨(R Z3119 u123 123),Z7300,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4774 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5492 u48 48),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2266 u43 43),(R Z6783 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3428,Z7506,Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R Z4885 u48 48) u76 76),Z561,Z561⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5655,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7689 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z779 u8 8),(R Z5194 u90 90),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨Z2764,Z7068,Z2764,Z2764⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4447 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5365 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2052 u8 8) u48 48),(R Z6594 u52 52),(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,⟨(R u127 Z3246 127),Z7364,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4801 u76 76),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨(R Z2342 u125 125),(R Z6814 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3470,(R Z7568 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4941 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6931,Z2608,Z2608⟩,⟨Z3677,(R Z7723 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z6058,Z1857,Z1857⟩,⟨(R u56 Z2829 56),Z7096,(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4571,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z5397 u48 48) u90 90),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6710 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,(R Z7407 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4824 u76 76),Z440,Z440⟩,⟨Z1461,Z5582,Z1461,Z1461⟩,⟨Z2401,Z6850,Z2401,Z2401⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z682,Z4971,Z682,Z682⟩,⟨Z1743,(R Z5733 u48 48),Z1743,Z1743⟩,⟨Z2651,(R Z6978 u108 108),Z2651,Z2651⟩,⟨Z3735,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z909,Z5260,Z909,Z909⟩,⟨Z1903,Z6294,Z1903,Z1903⟩,⟨(R u57 Z2939 57),Z7153,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5450,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2187,(R Z6744 u108 108),Z2187,Z2187⟩,⟨Z3376,Z7469,Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4851 u76 76),Z493,Z493⟩,⟨(R Z1498 u125 125),(R Z5613 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2504,Z6875,Z2504,Z2504⟩,⟨Z3589,(R Z7625 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z703,Z5000,Z703,Z703⟩,⟨Z1762,(R Z5819 u48 48),Z1762,Z1762⟩,⟨(R Z2716 u84 84),Z7028,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3782,(R Z7810 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u20 Z971 20),Z5301,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6409 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7232,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4343 u48 48),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5345 u48 48) u90 90) u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),(R Z6525 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z7314,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4782 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨Z2313,(R Z6789 u108 108),Z2313,Z2313⟩,⟨Z3441,Z7516,Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4899 u76 76),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5659,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6899 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3642,(R (R Z7695 u28 28) u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u72 Z799 72),(R Z5200 u90 90),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1829,Z5994,Z1829,Z1829⟩,⟨(R Z2770 u125 125),(R Z7072 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4473,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,(R Z5371 u90 90),Z1106,Z1106⟩,⟨(R u72 Z2074 72),Z6626,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7383,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4806 u48 48) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u123 123),(R Z5535 u48 48),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z7582,Z3501,Z3501⟩⟩,⟨⟨Z652,(R Z4946 u90 90),Z652,Z652⟩,⟨Z1714,(R Z5691 u48 48),Z1714,Z1714⟩,⟨Z2613,(R Z6936 u28 28),Z2613,Z2613⟩,⟨Z3692,(R Z7742 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z859,(R Z5237 u96 96),Z859,Z859⟩,⟨(R Z1866 u108 108),Z6098,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2851 u63 63),Z7107,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4621 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5406 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6723,Z2151,Z2151⟩,⟨Z3335,Z7417,Z3335,Z3335⟩⟩,⟨⟨Z456,(R (R (R Z4831 u48 48) u76 76) u96 96),Z456,Z456⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5591 u48 48) u96 96),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6859 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3531,Z7607,Z3531,Z3531⟩⟩,⟨⟨Z686,(R Z4979 u96 96),Z686,Z686⟩,⟨Z1750,Z5741,Z1750,Z1750⟩,⟨(R Z2660 u123 123),(R Z6993 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3741,(R Z7774 u52 52),Z3741,Z3741⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5270 u48 48),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6326,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2946 57),(R Z7161 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4736 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨(R u107 Z2230 107),Z6750,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3384,Z7476,Z3384,Z3384⟩⟩,⟨⟨(R Z518 u43 43),(R Z4860 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5627 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z6883 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7639 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z5833,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,(R Z7043 u28 28),Z2735,Z2735⟩,⟨Z3787,(R Z7823 u108 108),Z3787,Z3787⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5315 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1953,Z6426,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4393 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5352 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6538 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z7332,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z4788 u76 76) u90 90),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1363 u28 28),(R Z5513 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6801,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,(R Z7525 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u1 Z1672 1),Z5666,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z6919,Z2589,Z2589⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z5210,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1844 u52 52),Z6010,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2807 126),Z7076,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4507,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R Z5377 u90 90),Z1115,Z1115⟩,⟨(R u57 Z2100 57),Z6653,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7389,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4811 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z5549,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2384 126),Z6834,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3509,(R Z7588 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z663,Z4952,Z663,Z663⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z6941,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,(R Z7748 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z875 20),(R Z5245 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1870 u108 108),(R Z6130 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7122,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5421,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z6732,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,(R Z7445 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z462,(R Z4839 u76 76),Z462,Z462⟩,⟨Z1481,(R Z5596 u96 96),Z1481,Z1481⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6864,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3564,(R Z7614 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z692,(R Z4986 u96 96),Z692,Z692⟩,⟨Z1754,(R Z5768 u48 48),Z1754,Z1754⟩,⟨(R Z2665 u123 123),Z7003,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3754,(R Z7785 u52 52),Z3754,Z3754⟩⟩,⟨⟨(R u20 Z926 20),Z5286,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z7182,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z4744 u48 48) u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u57 Z1245 57),Z5471,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6758,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7481 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z547,(R Z4866 u76 76),Z547,Z547⟩,⟨Z1555,(R (R Z5633 u48 48) u96 96),Z1555,Z1555⟩,⟨(R u57 Z2525 57),Z6887,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,Z7654,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),(R Z5845 u48 48),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7053,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3805,(R Z7837 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z1032,(R Z5321 u90 90),Z1032,Z1032⟩,⟨Z1961,Z6450,Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R Z7279 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4427 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1097 u30 30),(R Z5357 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R (R Z6554 u28 28) u108 108),Z2030,Z2030⟩,⟨(R u126 Z3208 126),Z7337,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4793 u76 76) u90 90),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2332,Z6810,Z2332,Z2332⟩,⟨Z3455,Z7541,Z3455,Z3455⟩⟩,⟨⟨Z632,Z4935,Z632,Z632⟩,⟨(R u65 Z1695 65),(R Z5680 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6925,Z2599,Z2599⟩,⟨Z3663,(R Z7714 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z6029,Z1850,Z1850⟩,⟨(R Z2821 u120 120),Z7083,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R Z5391 u90 90),Z1124,Z1124⟩,⟨(R u121 Z2117 121),Z6686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7402,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4819 u48 48) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5566 u48 48),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2391 126),(R Z6842 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R Z7592 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4960,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1736,Z5715,Z1736,Z1736⟩,⟨Z2643,(R Z6961 u28 28),Z2643,Z2643⟩,⟨Z3727,(R Z7754 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z881,Z5252,Z881,Z881⟩,⟨Z1885,(R Z6194 u28 28),Z1885,Z1885⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7132 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4659 u48 48),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u20 Z1183 20),(R Z5441 u96 96),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2180,Z6737,Z2180,Z2180⟩,⟨Z3359,(R (R Z7449 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4844 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1490,(R Z5609 u96 96),Z1490,Z1490⟩,⟨Z2500,(R Z6870 u108 108),Z2500,Z2500⟩,⟨Z3570,(R Z7621 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z699,Z4994,Z699,Z699⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2706,(R Z7023 u108 108),Z2706,Z2706⟩,⟨Z3775,(R Z7804 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5293 u48 48),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1937,(R Z6394 u52 52),Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R Z7198 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4211⟩⟩,⟨⟨⟨Z291,(R Z4749 u76 76),Z291,Z291⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2257,Z6773,Z2257,Z2257⟩,⟨Z3422,Z7496,Z3422,Z3422⟩⟩,⟨⟨Z553,(R Z4879 u76 76),Z553,Z553⟩,⟨(R Z1577 u63 63),(R Z5641 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7673,Z3616,Z3616⟩⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R (R Z1814 u67 67) u103 103),Z5958,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2755,Z7061,Z2755,Z2755⟩,⟨Z3824,(R Z7845 u108 108),Z3824,Z3824⟩⟩,⟨⟨Z1046,(R Z5328 u90 90),Z1046,Z1046⟩,⟨Z1971,(R Z6494 u28 28),Z1971,Z1971⟩,⟨(R (R Z3094 u28 28) u64 64),Z7293,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4287 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4319 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1058,(R (R Z5340 u90 90) u96 96),Z1058,Z1058⟩,⟨Z1976,Z6510,Z1976,Z1976⟩,⟨(R (R Z3120 u108 108) u123 123),Z7301,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4776 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5494,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2267 u43 43) u48 48),Z6786,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3430,(R Z7508 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z564,(R (R Z4887 u48 48) u76 76),Z564,Z564⟩,⟨Z1614,(R Z5656 u48 48),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,(R Z7691 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z780 u8 8) u48 48),(R (R Z5195 u90 90) u96 96),(R (R Z780 u8 8) u48 48),(R (R Z780 u8 8) u48 48)⟩,⟨Z1823,Z5982,Z1823,Z1823⟩,⟨(R Z2766 u125 125),Z7069,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4455 u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5366 u48 48) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2067,Z6602,Z2067,Z2067⟩,⟨(R u127 Z3247 127),(R Z7375 u52 52),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4802 u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1378,Z5527,Z1378,Z1378⟩,⟨(R Z2344 u125 125),(R Z6816 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3471,Z7572,Z3471,Z3471⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4942 u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1704 65),(R Z5687 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6932,Z2610,Z2610⟩,⟨Z3689,(R Z7725 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),Z5230,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,(R Z6062 u28 28),Z1860,Z1860⟩,⟨(R u56 Z2831 56),(R Z7097 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5398 u48 48) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z7412,Z3328,Z3328⟩⟩,⟨⟨Z446,(R (R Z4826 u76 76) u96 96),Z446,Z446⟩,⟨Z1464,(R Z5587 u96 96),Z1464,Z1464⟩,⟨(R (R Z2423 u43 43) u48 48),Z6856,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,⟨Z3527,Z7599,Z3527,Z3527⟩⟩,⟨⟨Z683,(R Z4972 u48 48),Z683,Z683⟩,⟨Z1744,(R Z5734 u48 48),Z1744,Z1744⟩,⟨Z2652,(R Z6982 u28 28),Z2652,Z2652⟩,⟨Z3737,(R (R Z7765 u28 28) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5261 u48 48),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1905,Z6306,Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z7158,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4695,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),Z5452,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2188 u108 108),(R Z6746 u52 52),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3378,(R Z7470 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z514,(R (R Z4852 u48 48) u76 76),Z514,Z514⟩,⟨(R Z1499 u125 125),(R Z5615 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2505 u108 108),(R Z6876 u52 52),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3591,(R (R Z7628 u52 52) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z704,Z5010,Z704,Z704⟩,⟨Z1763,(R Z5821 u48 48),Z1763,Z1763⟩,⟨(R (R Z2717 u84 84) u120 120),Z7037,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3783,(R (R Z7813 u52 52) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u20 Z973 20),Z5308,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6410 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7242,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4371 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5346 u90 90) u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),(R Z6526 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7320,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4784 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩,⟨⟨Z609,(R Z4921 u90 90),Z609,Z609⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R (R Z2582 u52 52) u54 54),Z6900,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z5201 u48 48) u90 90),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,⟨(R Z2771 u125 125),Z7073,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4475,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5374 u90 90),Z1108,Z1108⟩,⟨(R (R Z2077 u103 103) u120 120),Z6634,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7384 u108 108),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4807 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u123 123),Z5540,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2377 126),Z6831,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z7583,Z3503,Z3503⟩⟩,⟨⟨Z653,(R Z4947 u90 90),Z653,Z653⟩,⟨Z1718,Z5693,Z1718,Z1718⟩,⟨Z2630,Z6938,Z2630,Z2630⟩,⟨Z3696,(R Z7743 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z864,(R Z5239 u96 96),Z864,Z864⟩,⟨Z1867,Z6114,Z1867,Z1867⟩,⟨(R u127 Z2862 127),Z7112,(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4623 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5410 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6725,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z7418,Z3337,Z3337⟩⟩,⟨⟨Z459,(R (R Z4832 u76 76) u96 96),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5592 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6860,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3533,(R Z7608 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z687,(R Z4981 u96 96),Z687,Z687⟩,⟨Z1751,(R Z5761 u48 48),Z1751,Z1751⟩,⟨(R Z2661 u123 123),(R Z6995 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3750,Z7776,Z3750,Z3750⟩⟩,⟨⟨(R Z915 u90 90),Z5272,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6350,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7163 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4083⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4738 u76 76) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u57 Z1239 57),(R Z5466 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2233 107),Z6751,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3385,(R Z7477 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4861 u48 48) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5628 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,(R Z7646 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z714 7),Z5016,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5838 u48 48),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z7047,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3792,(R Z7825 u52 52),Z3792,Z3792⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5317 u90 90),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1955,Z6430,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4395 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5353 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6542 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R Z7333 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R Z4789 u76 76) u90 90),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R Z1364 u28 28),(R (R Z5514 u48 48) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),(R Z6802 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,(R (R Z7527 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z621,(R Z4930 u48 48),Z621,Z621⟩,⟨(R u65 Z1689 65),Z5667,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6920,Z2590,Z2590⟩,⟨Z3651,(R Z7708 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z5212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R Z6014 u108 108),Z1845,Z1845⟩,⟨(R u126 Z2815 126),Z7077,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z5378 u90 90),Z1119,Z1119⟩,⟨(R u57 Z2102 57),(R Z6666 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),Z7398,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4814 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5559 u48 48),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2386 126),(R Z6835 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3510,(R Z7589 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z673 u30 30),Z4954,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1729,Z5703,Z1729,Z1729⟩,⟨(R Z2638 u52 52),(R Z6942 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3713,(R Z7749 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z877 20),Z5248,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,(R Z6162 u52 52),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7123,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z3997 u76 76) u96 96)⟩⟩,⟨⟨⟨Z141,Z4643,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5431 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z6733,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,(R Z7446 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4841 u76 76),Z473,Z473⟩,⟨Z1484,(R Z5600 u96 96),Z1484,Z1484⟩,⟨Z2482,(R Z6865 u108 108),Z2482,Z2482⟩,⟨Z3566,Z7618,Z3566,Z3566⟩⟩,⟨⟨Z693,(R Z4989 u96 96),Z693,Z693⟩,⟨Z1755,(R Z5769 u48 48),Z1755,Z1755⟩,⟨Z2694,Z7010,Z2694,Z2694⟩,⟨Z3756,Z7798,Z3756,Z3756⟩⟩,⟨⟨Z943,Z5287,Z943,Z943⟩,⟨Z1925,Z6374,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z7188,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4199⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4745 u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u57 Z1248 57),(R Z5481 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6760 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3412,(R Z7491 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z548,(R (R Z4876 u48 48) u76 76),Z548,Z548⟩,⟨Z1556,(R (R Z5634 u48 48) u96 96),Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6888,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7661,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R Z5848 u48 48),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2745 u61 61),Z7056,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3806,(R (R Z7838 u52 52) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z1038,(R Z5322 u90 90),Z1038,Z1038⟩,⟨Z1962,Z6469,Z1962,Z1962⟩,⟨Z3071,(R Z7281 u52 52),Z3071,Z3071⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4431 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5358 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2031,(R (R Z6562 u28 28) u52 52),Z2031,Z2031⟩,⟨(R u126 Z3209 126),(R Z7339 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4794 u76 76) u90 90),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨Z1370,Z5522,Z1370,Z1370⟩,⟨Z2334,Z6811,Z2334,Z2334⟩,⟨Z3456,(R Z7557 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z635,(R Z4937 u90 90),Z635,Z635⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6926,Z2602,Z2602⟩,⟨Z3671,Z7718,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),Z5220,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z6030,Z1851,Z1851⟩,⟨Z2825,Z7084,Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4559,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R Z5392 u90 90),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R (R Z6694 u52 52) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7403,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R Z4820 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5567 u48 48),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2393 126),(R Z6843 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R (R Z7593 u28 28) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4961,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1739,(R Z5725 u48 48),Z1739,Z1739⟩,⟨Z2645,Z6965,Z2645,Z2645⟩,⟨Z3729,(R (R Z7755 u28 28) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z882,Z5253,Z882,Z882⟩,⟨Z1893,Z6214,Z1893,Z1893⟩,⟨(R u57 Z2933 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4667 u48 48),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1184,Z5444,Z1184,Z1184⟩,⟨(R Z2183 u108 108),(R Z6738 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R (R Z7451 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4845 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R (R Z5610 u48 48) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2501 u108 108),Z6871,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3572,Z7622,Z3572,Z3572⟩⟩,⟨⟨Z700,(R Z4995 u48 48),Z700,Z700⟩,⟨Z1759,Z5784,Z1759,Z1759⟩,⟨(R Z2713 u120 120),Z7024,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3776,(R Z7806 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5294 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6398,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7211 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4215⟩⟩,⟨⟨⟨Z292,(R (R Z4768 u76 76) u90 90),Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z5488 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z6779,Z2258,Z2258⟩,⟨Z3424,(R Z7497 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z555,(R Z4881 u76 76),Z555,Z555⟩,⟨(R Z1578 u63 63),(R Z5645 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2544 121),Z6892,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3617,(R Z7674 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z761,Z5045,Z761,Z761⟩,⟨Z1818,Z5969,Z1818,Z1818⟩,⟨Z2757,Z7062,Z2757,Z2757⟩,Z3826⟩,⟨⟨Z1047,(R Z5330 u90 90),Z1047,Z1047⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7295,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,(R (R Z5342 u90 90) u96 96),Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z6514,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7302,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4777 u48 48) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1312 u28 28),Z5495,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2295,Z6787,Z2295,Z2295⟩,⟨Z3433,(R Z7512 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z569 u28 28),(R Z4890 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5657,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z6897 u108 108),Z2556,Z2556⟩,⟨Z3635,(R Z7692 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z782 u8 8) u48 48),(R Z5196 u90 90),(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R Z2767 u125 125),Z7070,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3832⟩⟩,⟨⟨⟨Z35,(R Z4463 u96 96),Z35,Z35⟩,⟨Z1103,(R Z5368 u90 90),Z1103,Z1103⟩,⟨(R u72 Z2069 72),Z6610,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u127 Z3257 127),Z7377,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z387,(R Z4803 u76 76),Z387,Z387⟩,⟨Z1379,Z5528,Z1379,Z1379⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,(R Z7578 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z650 u69 69),(R Z4944 u90 90),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,(R Z5688 u48 48),Z1706,Z1706⟩,⟨Z2611,Z6933,Z2611,Z2611⟩,⟨Z3690,(R Z7732 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,Z6074,Z1863,Z1863⟩,⟨(R u56 Z2832 56),Z7101,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4581,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R Z5399 u48 48) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,(R Z7413 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z452,(R (R Z4828 u76 76) u96 96),Z452,Z452⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6857,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3528,Z7605,Z3528,Z3528⟩⟩,⟨⟨Z684,Z4974,Z684,Z684⟩,⟨Z1746,(R Z5736 u48 48),Z1746,Z1746⟩,⟨Z2655,Z6986,Z2655,Z2655⟩,⟨Z3738,(R (R Z7768 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5266,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,(R Z6309 u28 28),Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R Z7159 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4063⟩⟩,⟨⟨⟨Z247,Z4715,Z247,Z247⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5457 u48 48),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u107 Z2226 107),Z6748,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3380,Z7474,Z3380,Z3380⟩⟩,⟨⟨(R Z515 u43 43),(R Z4853 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5625 u48 48) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2506 u108 108),Z6877,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3593,(R Z7633 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,Z5823,Z1764,Z1764⟩,⟨(R (R Z2718 u84 84) u120 120),Z7038,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3784,(R Z7815 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u20 Z976 20),(R Z5313 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7244 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4383,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5347 u90 90) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z6530,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z4786 u76 76) u90 90) u96 96),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1358,(R Z5509 u96 96),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6799,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R Z7518 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z615,Z4922,Z615,Z615⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),Z6905,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3645,Z7705,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z5203 u90 90),Z811,Z811⟩,⟨Z1833,Z6002,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z7074,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4485 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1113,(R (R Z5375 u48 48) u90 90),Z1113,Z1113⟩,⟨Z2083,(R Z6646 u52 52),Z2083,Z2083⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7385,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4808 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u123 123),Z5543,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2380 126),Z6832,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,(R Z7584 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z654,(R Z4948 u90 90),Z654,Z654⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z3708,(R (R Z7744 u28 28) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z869,(R (R Z5240 u48 48) u96 96),Z869,Z869⟩,⟨(R Z1868 u108 108),Z6118,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z7113,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4627,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5413 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),Z6726,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3339,Z7428,Z3339,Z3339⟩⟩,⟨⟨Z460,(R (R Z4836 u76 76) u96 96),Z460,Z460⟩,⟨Z1475,(R Z5593 u96 96),Z1475,Z1475⟩,⟨(R u127 Z2430 127),(R Z6861 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3534,Z7609,Z3534,Z3534⟩⟩,⟨⟨Z690,(R (R Z4984 u48 48) u96 96),Z690,Z690⟩,⟨Z1752,Z5762,Z1752,Z1752⟩,⟨(R Z2663 u123 123),(R Z6996 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3752,Z7782,Z3752,Z3752⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5275,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u69 69),Z6358,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7164,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4091⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4739 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u57 Z1242 57),Z5468,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6753,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3386,Z7478,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z535 107),(R Z4862 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,(R Z5630 u96 96),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R (R Z7648 u28 28) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R Z5839 u48 48),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7048,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3801,(R (R Z7828 u52 52) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z1023,(R Z5319 u90 90),Z1023,Z1023⟩,⟨Z1957,(R Z6434 u108 108),Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7259,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4265 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5355 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z6546 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z7335,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4791 u76 76) u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R Z1365 u28 28),(R Z5516 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z6804 u52 52),Z2323,Z2323⟩,⟨Z3452,(R (R Z7529 u28 28) u52 52),Z3452,Z3452⟩⟩,⟨⟨Z625,Z4931,Z625,Z625⟩,⟨(R u65 Z1692 65),Z5668,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6922 u28 28),Z2596,Z2596⟩,⟨Z3653,Z7709,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z825 1),Z5214,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1847,(R Z6022 u52 52),Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R Z7078 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4539,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R Z5380 u90 90),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6681 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,Z7400,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4815 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5560,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u126 Z2388 126),(R Z6837 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3512,(R Z7590 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4956,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1731,Z5709,Z1731,Z1731⟩,⟨Z2640,Z6953,Z2640,Z2640⟩,⟨Z3715,(R (R Z7750 u28 28) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u20 Z878 20),Z5250,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1873,Z6178,Z1873,Z1873⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7127,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4651 u48 48),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z5433 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,Z6734,Z2167,Z2167⟩,⟨Z3353,(R Z7447 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z484,(R (R Z4842 u48 48) u76 76),Z484,Z484⟩,⟨Z1485,(R (R Z5601 u48 48) u96 96),Z1485,Z1485⟩,⟨Z2488,(R Z6867 u52 52),Z2488,Z2488⟩,⟨Z3568,(R Z7619 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z695,Z4991,Z695,Z695⟩,⟨Z1756,(R Z5770 u48 48),Z1756,Z1756⟩,⟨Z2695,Z7016,Z2695,Z2695⟩,⟨Z3757,(R Z7799 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z958,Z5290,Z958,Z958⟩,⟨Z1928,Z6382,Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4203 u96 96)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4746 u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u121 Z1274 121),Z5482,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6764,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3413,Z7494,Z3413,Z3413⟩⟩,⟨⟨Z550,(R Z4877 u76 76),Z550,Z550⟩,⟨Z1558,(R (R Z5636 u48 48) u96 96),Z1558,Z1558⟩,⟨(R u121 Z2538 121),Z6889,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7665 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z5036 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),Z5858,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2748,(R Z7058 u28 28),Z2748,Z2748⟩,⟨Z3808,(R Z7843 u108 108),Z3808,Z3808⟩⟩,⟨⟨Z1041,(R Z5325 u90 90),Z1041,Z1041⟩,⟨Z1963,Z6470,Z1963,Z1963⟩,⟨(R (R Z3092 u52 52) u64 64),Z7284,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4439 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1099 u54 54),(R Z5361 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u56 Z2033 56),(R Z6566 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7347,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4795 u76 76) u90 90),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨Z1372,Z5524,Z1372,Z1372⟩,⟨Z2336,Z6812,Z2336,Z2336⟩,⟨Z3458,(R Z7559 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z644,(R (R Z4939 u90 90) u96 96),Z644,Z644⟩,⟨(R u65 Z1700 65),Z5682,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6927,Z2605,Z2605⟩,⟨Z3672,(R Z7719 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),Z5223,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,Z6050,Z1854,Z1854⟩,⟨(R u56 Z2826 56),(R Z7085 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4561 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z5393 u90 90),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6698 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,Z7405,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R Z4821 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5570 u48 48),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z679,Z4964,Z679,Z679⟩,⟨Z1740,Z5730,Z1740,Z1740⟩,⟨Z2646,(R Z6972 u28 28),Z2646,Z2646⟩,⟨Z3732,(R (R Z7759 u28 28) u108 108),Z3732,Z3732⟩⟩,⟨⟨Z884,Z5254,Z884,Z884⟩,⟨Z1894,Z6246,Z1894,Z1894⟩,⟨(R u57 Z2935 57),Z7146,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4021 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1191 56),Z5446,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2185 u108 108),Z6742,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,Z7455,Z3373,Z3373⟩⟩,⟨⟨(R Z491 u90 90),(R Z4847 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1496 u125 125),(R Z5611 u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2502 u108 108),Z6873,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3574,(R Z7623 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z701,Z4996,Z701,Z701⟩,⟨Z1760,(R Z5817 u48 48),Z1760,Z1760⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7025 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3778,(R Z7808 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5296 u48 48),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1947 u54 54),Z6405,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2965,(R Z7217 u28 28),Z2965,Z2965⟩,Z4221⟩⟩,⟨⟨⟨Z293,(R (R Z4771 u76 76) u96 96),Z293,Z293⟩,⟨(R u121 Z1280 121),(R Z5489 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6780,Z2262,Z2262⟩,⟨Z3425,(R Z7499 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z557,(R (R Z4883 u48 48) u76 76),Z557,Z557⟩,⟨(R Z1579 u63 63),(R Z5648 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,(R Z7676 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z764,Z5052,Z764,Z764⟩,⟨Z1819,Z5970,Z1819,Z1819⟩,⟨Z2758,Z7063,Z2758,Z2758⟩,Z3827⟩,⟨⟨Z1049,(R (R Z5333 u48 48) u90 90),Z1049,Z1049⟩,⟨Z1973,Z6502,Z1973,Z1973⟩,⟨Z3115,(R Z7297 u28 28),Z3115,Z3115⟩,(R Z4295 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34556 ok34556)
