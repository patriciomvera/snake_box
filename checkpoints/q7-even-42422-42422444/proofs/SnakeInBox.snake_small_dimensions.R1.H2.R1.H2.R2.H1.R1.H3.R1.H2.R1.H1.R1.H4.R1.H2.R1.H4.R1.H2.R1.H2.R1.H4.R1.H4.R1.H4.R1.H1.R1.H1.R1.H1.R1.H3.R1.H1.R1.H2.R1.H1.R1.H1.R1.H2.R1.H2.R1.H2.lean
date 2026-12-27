import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s21626 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896161312436369653788) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 1026943868799320160) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332377) (lf 6493920523659648335884) (lf 53332287332377) (lf 53332287332377)) (lf 3490133)) (node (node (lf 81000834017446539126980612) (lf 1008911876090232884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638576050203) (lf 1130493676490096662) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 7969849206241004863510) (lf 130307497435301) (lf 130307497435301)) (lf 9328607284)) (node (node (lf 13745439023113) (lf 864791191127326774) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 1130534360165761072) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175177905) (lf 1026943869403299936)) (node (node (lf 12013887651) (lf 1026926274868215872) (lf 12013887651) (lf 12013887651)) (node (lf 1966304) (lf 999881586956746760) (lf 1966304) (lf 1966304)) (lf 3178765) (lf 7114014744))) (node (node (node (lf 1335435) (lf 1035922479140732972) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 138000520839176) (lf 16040452267) (lf 16040452267)) (node (lf 136354006221012) (lf 7453250294686092181516) (lf 136354006221012) (lf 136354006221012)) (lf 3440993)) (node (node (lf 1433735) (lf 1026932871938015284) (lf 1433735) (lf 1433735)) (node (lf 96111964126363120197550110) (lf 138001058578458) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846534) (lf 7969759141945038684196) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035927978913873974)) (node (node (lf 86871821664394) (lf 1116992771602710582) (lf 86871821664394) (lf 86871821664394)) (node (lf 4899528773) (lf 1103490773510832196) (lf 4899528773) (lf 4899528773)) (lf 2056371) (lf 9329164394)) (node (node (lf 1368103) (lf 117656200593480) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 909817289648668680) (lf 117112149942421) (lf 117112149942421)) (lf 3277079) (lf 1026937269984591896))) (node (node (node (lf 13221601413) (lf 1080958476085575724) (lf 13221601413) (lf 13221601413)) (node (lf 131953275027628) (lf 1103466580496564236) (lf 131953275027628) (lf 131953275027628)) (node (lf 69825498701911) (lf 7969741118750436147220) (lf 69825498701911) (lf 69825498701911)) (lf 3187075)) (node (node (lf 14161207443) (lf 123151745499188) (lf 14161207443) (lf 14161207443)) (node (lf 12953526449) (lf 1130534359360454692) (lf 12953526449) (lf 12953526449)) (node (lf 991333) (lf 909828290939273254) (lf 991333) (lf 991333)) (lf 131950724382778)) (node (node (lf 6375596055) (lf 7114129466) (lf 6375596055) (lf 6375596055)) (node (lf 13691871370) (lf 666609712007053320) (lf 13691871370) (lf 13691871370)) (lf 16712130775) (lf 94561490010136)) (node (node (lf 3288637449) (lf 131949851967560) (lf 3288637449) (lf 3288637449)) (node (lf 103367511432038939215151174) (lf 909820588183601160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260715) (lf 774704901304713244))) (node (node (node (lf 1138699) (lf 954863182198259764) (lf 1138699) (lf 1138699)) (node (lf 101717107859607) (lf 1103512759985618956) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321433) (lf 6493992586751244533782) (lf 15101321433) (lf 15101321433)) (lf 116557292929048)) (node (node (lf 1237015) (lf 126450951569460) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 1130507971483648042) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 909831590682116158) (lf 69826572574827) (lf 69826572574827)) (lf 117657073041494)) (node (node (lf 12886196380) (lf 126450683035706) (lf 12886196380) (lf 12886196380)) (node (lf 14832738445) (lf 882786895388639240) (lf 14832738445) (lf 14832738445)) (lf 137455329968348) (lf 7113965592)) (node (node (lf 26941055131685) (lf 1117010363385856086) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076770979996205891734) (lf 891820483057057800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162439) (lf 85769020932124)))) (node (node (node (node (lf 548899) (lf 8855392004271011168284) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 134699569741832) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 7453151215494289850380) (lf 66526963769417) (lf 66526963769417)) (lf 3178841)) (node (node (lf 774704907278172292) (lf 1116998268757737524) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 483357) (lf 134702523662358) (lf 483357) (lf 483357)) (node (lf 9003074083391570215076) (lf 6493992588950267789338) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116557292929076)) (node (node (lf 1261056275853246472) (lf 1080963973643829302) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 56630687899719) (lf 138001998348358) (lf 56630687899719) (lf 56630687899719)) (lf 679987) (lf 123154631475296)) (node (node (lf 3557072931) (lf 105561572851776) (lf 3557072931) (lf 3557072931)) (node (lf 14430150867) (lf 792718200033984520) (lf 14430150867) (lf 14430150867)) (lf 3293453) (lf 105560230330392))) (node (node (node (lf 1597603) (lf 94566456131628) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 134703328296968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558297154224275530) (lf 7305586274501646270484) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506533)) (node (node (lf 3288473613) (lf 1026937269984591924) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372719) (lf 1130514567479771162) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720617126) (lf 7453277329477995986980) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116992772475125814)) (node (node (lf 10537361549) (lf 1008911876090232890) (lf 10537361549) (lf 10537361549)) (node (lf 4899528713) (lf 1130534361507938372) (lf 4899528713) (lf 4899528713)) (lf 9224480056518695862450) (lf 774704900767711256)) (node (node (lf 127005875364007) (lf 1117015860944044104) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330671253) (lf 792724797103849480) (lf 121510330671253) (lf 121510330671253)) (lf 3162395) (lf 117653784674328))) (node (node (node (lf 73735) (lf 954857684640268332) (lf 73735) (lf 73735)) (node (lf 3959873587) (lf 1103475376589717516) (lf 3959873587) (lf 3959873587)) (node (lf 105785658223678075989245982) (lf 972878684514615316) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3383707)) (node (node (lf 46731190542357) (lf 8456454196) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 138001058676774) (lf 5033730115) (lf 5033730115)) (node (lf 925769) (lf 7305793449980110340134) (lf 925769) (lf 925769)) (lf 1026926277485690944)) (node (node (lf 1564831) (lf 112156226453562) (lf 1564831) (lf 1564831)) (node (lf 42336231399437) (lf 765688905285599240) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871) (lf 1116987273641295896)) (node (node (lf 1400875) (lf 963882476483821644) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 882802288551657480) (lf 119311441748119) (lf 119311441748119)) (lf 3473717) (lf 7895981168451274506268))) (node (node (node (lf 614411) (lf 105557411708980) (lf 614411) (lf 614411)) (node (lf 9076653869361651925158) (lf 1130493676355878932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 6494001593950499291158) (lf 1843421) (lf 1843421)) (lf 126452897726488)) (node (node (lf 84022336846697872777953286) (lf 136347495776308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 1130522265135022122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826438324271) (lf 972886383511928902) (lf 69826438324271) (lf 69826438324271)) (lf 1035945568885194763)) (node (node (lf 15033958556) (lf 1026943867054456890) (lf 15033958556) (lf 15033958556)) (node (lf 8707854107422429315212) (lf 999880487445102600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195139) (lf 100059450884120)) (node (node (lf 97318390292645) (lf 1026938371241181270) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 1071964470836232200) (lf 53332287348821) (lf 53332287348821)) (lf 3293511) (lf 864776894657544220)))) (node (node (node (node (lf 1204357) (lf 819749693805723692) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 134700240912392) (lf 7449468967) (lf 7449468967)) (node (lf 103971162662587912732344344) (lf 6051207673089068548108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440987)) (node (node (lf 253969) (lf 123151745351732) (lf 253969) (lf 253969)) (node (lf 434221) (lf 1130512368188047382) (lf 434221) (lf 434221)) (node (lf 7449927719) (lf 6272640672762163413028) (lf 7449927719) (lf 7449927719)) (lf 126450682724363)) (node (node (lf 50031738740763) (lf 8265060179407863906358) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768226848774) (lf 138003608961118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007251) (lf 1080990363735162982)) (node (node (lf 125905692565667) (lf 116554273030216) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 909811792090447880) (lf 14430134419) (lf 14430134419)) (lf 3260687) (lf 125351037042712))) (node (node (node (lf 2483101701) (lf 819749698637578284) (lf 2483101701) (lf 2483101701)) (node (lf 7583703085) (lf 138002265882632) (lf 7583703085) (lf 7583703085)) (node (lf 15101304989) (lf 6493992585651732906004) (lf 15101304989) (lf 15101304989)) (lf 3342703)) (node (node (lf 1812111379) (lf 1117009263874179124) (lf 1812111379) (lf 1812111379)) (node (lf 105565935485086) (lf 1130494776941264932) (lf 105565935485086) (lf 105565935485086)) (node (lf 7584145481) (lf 8191327236412815376420) (lf 7584145481) (lf 7584145481)) (lf 9060433978)) (node (node (lf 14832345229) (lf 1116998268757737530) (lf 14832345229) (lf 14832345229)) (node (lf 5973286921) (lf 1103512763877933126) (lf 5973286921) (lf 5973286921)) (lf 8523817079) (lf 85766739034136)) (node (node (lf 1035927981531652230) (lf 1117018059967332424) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9003002017000365523092) (lf 891803990382395400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293467) (lf 117656200593432))) (node (node (node (lf 1237127) (lf 8412670155297269645356) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 138001058463756) (lf 1499191) (lf 1499191)) (node (lf 123160269340830) (lf 7969876226739257507860) (lf 123160269340830) (lf 123160269340830)) (lf 3539327)) (node (node (lf 83418980732527781374738436) (lf 1080987063388209204) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161584323) (lf 1130512369261789222) (lf 14161584323) (lf 14161584323)) (node (lf 16175177957) (lf 8191327237512327004198) (lf 16175177957) (lf 16175177957)) (lf 123154362794056)) (node (node (lf 14966579355) (lf 1008922871206674490) (lf 14966579355) (lf 14966579355)) (node (lf 15906480331) (lf 909804095508938760) (lf 15906480331) (lf 15906480331)) (lf 136905708437720) (lf 4832264216)) (node (node (lf 90067113590792198824411146) (lf 963886874530332756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311441649815) (lf 108863999754248) (lf 119311441649815) (lf 119311441649815)) (lf 3522871) (lf 85765799706652))) (node (node (node (lf 1663115) (lf 123151745237044) (lf 1663115) (lf 1663115)) (node (lf 136902151184567) (lf 134702523645972) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 85771235524636)) (node (node (lf 84023517546408279781031942) (lf 963870381587251254) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377182403) (lf 1130507971886301232) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108085478) (lf 8191246189211708604484) (lf 16108085478) (lf 16108085478)) (lf 123154631229530)) (node (node (lf 2886000675) (lf 1117015860944044090) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 765694402843820040) (lf 6375989319) (lf 6375989319)) (lf 3350935) (lf 4832313368)) (node (node (lf 130304007577741) (lf 1026943867054456922) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 1071965570347876360) (lf 53332287348809) (lf 53332287348809)) (lf 3244363) (lf 1008892084880883740)))) (node (node (node (node (lf 1204359) (lf 954857684640104492) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 137999715434504) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930391) (lf 6125012663782550487052) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 131948912115764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244535) (lf 1130493676758532122) (lf 35738356244535) (lf 35738356244535)) (node (lf 127008828350631) (lf 7305658340891777351716) (lf 127008828350631) (lf 127008828350631)) (lf 136348770959412)) (node (node (lf 85232590957989897410068490) (lf 100064014581814) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457193447558) (lf 1130514569895690302) (lf 126457193447558) (lf 126457193447558)) (lf 2023635) (lf 126452293746699)) (node (node (lf 1026915284114751620) (lf 1117009263874179144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522515988) (lf 792723697592205320) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195157) (lf 112156226453528))) (node (node (node (lf 4630683653) (lf 94564040261676) (lf 4630683653) (lf 4630683653)) (node (lf 132503030849709) (lf 138004682096648) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008927826794610844) (lf 7969732111551181389844) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408249)) (node (node (lf 12013707411) (lf 1035945568885194804) (lf 12013707411) (lf 12013707411)) (node (lf 4362592305) (lf 138001058660388) (lf 4362592305) (lf 4362592305)) (node (lf 843849) (lf 7969786164642314584102) (lf 843849) (lf 843849)) (lf 126450682773515)) (node (node (lf 2080595991) (lf 6040387642) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 1130534361910591562) (lf 58829979607107) (lf 58829979607107)) (lf 8523800631) (lf 1026906483658555416)) (node (node (lf 319525) (lf 1117019159478976584) (lf 319525) (lf 319525)) (node (lf 52232775720983) (lf 1071947978161569800) (lf 52232775720983) (lf 52232775720983)) (lf 3260711) (lf 1117015860944044056))) (node (node (node (lf 40133852274697) (lf 9150611975841031946284) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107957927) (lf 1103492968776024076) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818520) (lf 7010456384819777716246) (lf 193520556818520) (lf 193520556818520)) (lf 100064618266648)) (node (node (lf 116558702747794) (lf 125351439925300) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 1103512761730449446) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 7969876242132420296752) (lf 15906676909) (lf 15906676909)) (lf 1117004867103031372)) (node (node (lf 12953313437) (lf 117654858416186) (lf 12953313437) (lf 12953313437)) (node (lf 130305886871693) (lf 747678904554258440) (lf 130305886871693) (lf 130305886871693)) (lf 2056429) (lf 6040223768)) (node (node (lf 95669055742090) (lf 9150593983432754987092) (lf 95669055742090) (lf 95669055742090)) (node (lf 122609976533143) (lf 909831583300042760) (lf 122609976533143) (lf 122609976533143)) (lf 3350935) (lf 85767947190300))) (node (node (node (lf 42333143932933) (lf 131948912001076) (lf 42333143932933) (lf 42333143932933)) (node (lf 136352328261814) (lf 1130514567077117972) (lf 136352328261814) (lf 136352328261814)) (node (lf 1035953273856082082) (lf 882806692101259286) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 94567328546860)) (node (node (lf 963857191810515078) (lf 1116992771199549494) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182341) (lf 1130514568956166192) (lf 125908377182341) (lf 125908377182341)) (lf 1974385) (lf 136348770959450)) (node (node (lf 15235063971) (lf 126452293746746) (lf 15235063971) (lf 15235063971)) (node (lf 16107962572) (lf 882787994900283400) (lf 16107962572) (lf 16107962572)) (lf 3211529) (lf 6040272920)) (node (node (lf 1062946280693907596) (lf 1080990361923141722) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106505241) (lf 5682263784414951669772) (lf 48934106505241) (lf 48934106505241)) (lf 3457357) (lf 864776895194464284))))) (node (node (node (node (node (lf 286725) (lf 954848888949997596) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 1117015861346893920) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 828743704692031500) (lf 66526426865737) (lf 66526426865737)) (lf 3539285)) (node (node (lf 95118293049477) (lf 1026926274868150324) (lf 95118293049477) (lf 95118293049477)) (node (lf 532539) (lf 1130494776001740822) (lf 532539) (lf 532539)) (node (lf 1099008066820260036) (lf 8191210135125922136086) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 105562444922932)) (node (node (lf 48929945346069) (lf 9150449851752004452406) (lf 48929945346069) (lf 48929945346069)) (node (lf 8412670172895966150788) (lf 134702926594110) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507124990128) (lf 1035951068658057312)) (node (node (lf 15235113123) (lf 105561572573248) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 738675003700232200) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 131948912001048))) (node (node (node (lf 1597579) (lf 94565113954348) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 16443179016) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007638) (lf 6051207677487115059220) (lf 136354476007638) (lf 136354476007638)) (lf 3490145)) (node (node (lf 1433759) (lf 112157300195380) (lf 1433759) (lf 1433759)) (node (lf 96114251527134608856825886) (lf 1130507970409906202) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1108016365720846502) (lf 828759099465662500) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035927979182309430)) (node (node (lf 1286173) (lf 105557948629050) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1130512371275055172) (lf 40136939708425) (lf 40136939708425)) (lf 1859795) (lf 1117024658312331376)) (node (node (lf 6912663591) (lf 123151745499208) (lf 6912663591) (lf 6912663591)) (node (lf 121510599237829) (lf 972867685371379720) (lf 121510599237829) (lf 121510599237829)) (lf 3293463) (lf 1035944469373550616))) (node (node (node (lf 11074183301) (lf 1116987273641410604) (lf 11074183301) (lf 11074183301)) (node (lf 1080969475564880044) (lf 1130488178260787212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825364451415) (lf 8191102047635353419796) (lf 69825364451415) (lf 69825364451415)) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 125351037190196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624272048) (lf 1130496976098770982) (lf 106115624272048) (lf 106115624272048)) (node (lf 827465) (lf 972878685722574886) (lf 827465) (lf 827465)) (lf 136348770959418)) (node (node (lf 6375858207) (lf 131948912115770) (lf 6375858207) (lf 6375858207)) (node (lf 112163810721930) (lf 675616911396012040) (lf 112163810721930) (lf 112163810721930)) (lf 16712130743) (lf 94562832187416)) (node (node (lf 401445) (lf 136347898544200) (lf 401445) (lf 401445)) (node (lf 103367511432038939215151126) (lf 999892582073188360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309867) (lf 774704901707366428))) (node (node (node (lf 106507) (lf 1026920777309929524) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 1130534357749841932) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321433) (lf 828752501456273430) (lf 15101321433) (lf 15101321433)) (lf 117656804573208)) (node (node (lf 30238247673875) (lf 1080990361923141684) (lf 30238247673875) (lf 30238247673875)) (node (lf 55530505183301) (lf 1130511270018580522) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574823) (lf 999903583229689918) (lf 69826572574823) (lf 69826572574823)) (lf 1008923973335646294)) (node (node (lf 15033680028) (lf 7114276922) (lf 15033680028) (lf 15033680028)) (node (lf 15906480269) (lf 891794094777597960) (lf 15906480269) (lf 15906480269)) (lf 69826438225983) (lf 131948911951896)) (node (node (lf 26941055131661) (lf 117656200626262) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798002144061472918) (lf 909834881834975240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211591) (lf 1080949679992504348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 137998104625160) (lf 4228243499) (lf 4228243499)) (node (lf 53332287234073) (lf 7969660049559096819724) (lf 53332287234073) (lf 53332287234073)) (lf 3277145)) (node (node (lf 918820095354028164) (lf 116553870278708) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 532533) (lf 138001058545686) (lf 532533) (lf 532533)) (node (lf 1099008066820014244) (lf 7969732114849716273178) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 117656804573236)) (node (node (lf 1269787) (lf 100064014434358) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 134703731900490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023669) (lf 1117018061242564708)) (node (node (lf 3557138469) (lf 1116998269160849472) (lf 3557138469) (lf 3557138469)) (node (lf 14295916739) (lf 855768595756695560) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 116553870278680))) (node (node (node (lf 7158066364012550996100) (lf 819749694074175532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 138001863180296) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 7969669061156398088212) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391851)) (node (node (lf 3288473609) (lf 1035944469373550644) (lf 3288473609) (lf 3288473609)) (node (lf 106115691372703) (lf 1130522264061280282) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105562444922938)) (node (node (lf 86322065875085) (lf 1026926274868150330) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286981) (lf 1130514570432561222) (lf 5973286981) (lf 5973286981)) (lf 2040053) (lf 85765396856856)) (node (node (lf 819750800901554310) (lf 123153758814280) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002018649834406084) (lf 101166210138120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195163) (lf 1008923970718318616))) (node (node (node (lf 188423) (lf 1026915279751938092) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 1130496974353940492) (lf 12282388643) (lf 12282388643)) (node (lf 15034212566) (lf 999900282278887444) (lf 15034212566) (lf 15034212566)) (lf 3408255)) (node (node (lf 46732801155093) (lf 1026943867054456884) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 1130507971215212582) (lf 5033746499) (lf 5033746499)) (node (lf 991305) (lf 7453376409769309945894) (lf 991305) (lf 991305)) (lf 1035933476740448320)) (node (node (lf 1826975) (lf 1026932871938015290) (lf 1826975) (lf 1826975)) (node (lf 182524098199620) (lf 792710503452475400) (lf 182524098199620) (lf 182524098199620)) (lf 2039929) (lf 100059182432280)) (node (node (lf 58827831877675) (lf 8486466156383682871372) (lf 58827831877675) (lf 58827831877675)) (node (lf 122610110881991) (lf 891809487940616200) (lf 122610110881991) (lf 122610110881991)) (lf 3506485) (lf 8412490002516081475612))) (node (node (node (lf 1155211) (lf 4832313396) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 1130494775867523092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 828753600967917590) (lf 1843417) (lf 1843417)) (lf 9060565016)) (node (node (lf 84023517438318590189256710) (lf 8456585268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97926681115941660810297348) (lf 1130525563669954602) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110621361578709332299202606) (lf 999907981276201030) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1117010364392734806)) (node (node (lf 1335331) (lf 1035951066443415610) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 693636807732150280) (lf 5302214727) (lf 5302214727)) (lf 3252619) (lf 954863182198259736)) (node (node (lf 97318390292621) (lf 1035945570495938646) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 909835981346619400) (lf 48934106603593) (lf 48934106603593)) (lf 3342663) (lf 85766739279900)))) (node (node (node (node (lf 1335429) (lf 94561892728876) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 137998775795720) (lf 7449600047) (lf 7449600047)) (node (lf 103972048106303450790821912) (lf 6272568601973985820684) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3473755)) (node (node (lf 385041) (lf 125351037042740) (lf 385041) (lf 385041)) (node (lf 434205) (lf 1130514567211335702) (lf 434205) (lf 434205)) (node (lf 6912794663) (lf 6494001601647080685604) (lf 6912794663) (lf 6912794663)) (lf 9060565044)) (node (node (lf 85231410240267290920763402) (lf 918834387998048310) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821735768159698950) (lf 138004682702958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007219) (lf 1117019160485757030)) (node (node (lf 125905692565637) (lf 1008922871206674504) (lf 125905692565637) (lf 125905692565637)) (node (lf 1744981) (lf 999883785980035080) (lf 1744981) (lf 1744981)) (lf 3293455) (lf 131948912115736))) (node (node (node (lf 4630585349) (lf 94562832302124) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 134704670638088) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804045) (lf 828752501322055700) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 1812127763) (lf 117653784674356) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 1130496975964553252) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 925799) (lf 828755801064947750) (lf 925799) (lf 925799)) (lf 9328869434)) (node (node (lf 121506572181645) (lf 105561572507706) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 1130534361642156102) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 954848888546885656)) (node (node (lf 8486322024707295297670) (lf 125352782102600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834291348) (lf 909818389160312840) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326235) (lf 123151745499160))) (node (node (node (lf 1368199) (lf 9150539918246993887276) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 1103486371706159116) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967029918) (lf 7969885233938512265236) (lf 14967029918) (lf 14967029918)) (lf 85770966892568)) (node (node (lf 117108525670547) (lf 1117015860944044084) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 1130514568285077542) (lf 15235326147) (lf 15235326147)) (node (lf 16175177933) (lf 7453277332776530870314) (lf 16175177933) (lf 16175177933)) (lf 126453166161992)) (node (node (lf 12819095703) (lf 116555346772026) (lf 12819095703) (lf 12819095703)) (node (lf 13758980237) (lf 999876089398525960) (lf 13758980237) (lf 13758980237)) (lf 136905708437688) (lf 112155286732824)) (node (node (lf 90068884478223274941366282) (lf 8265105231896812109908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804250415255) (lf 111063023042568) (lf 135804250415255) (lf 135804250415255)) (lf 3211583) (lf 864776894657495068))) (node (node (node (lf 1155085) (lf 125351036928052) (lf 1155085) (lf 1155085)) (node (lf 12886417590) (lf 1130507970007253012) (lf 12886417590) (lf 12886417590)) (node (lf 15369789603) (lf 7305703369191469744150) (lf 15369789603) (lf 15369789603)) (lf 85771235573788)) (node (node (lf 118209782145171) (lf 100061598400566) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377247941) (lf 1130511270421233712) (lf 125908377247941) (lf 125908377247941)) (node (lf 16108085422) (lf 8781560015069509140550) (lf 16108085422) (lf 16108085422)) (lf 126452897726554)) (node (node (lf 11208532131) (lf 123153758814266) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 792716001010696200) (lf 7449731143) (lf 7449731143)) (lf 3449251) (lf 112155286781976)) (node (node (lf 130303739076749) (lf 1117015860944044122) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 999910174259494920) (lf 66526963769431) (lf 66526963769431)) (lf 3260747) (lf 85769020981276)))) (node (node (node (node (lf 1335431) (lf 963864884029063212) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 137999849668616) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930389) (lf 6493992581253686394892) (lf 136904298930389) (lf 136904298930389)) (lf 3342687)) (node (node (lf 1302667) (lf 136347495497780) (lf 1302667) (lf 1302667)) (node (lf 69823350956091) (lf 1130494776270176282) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726941383) (lf 7969741127546529169444) (lf 135805726941383) (lf 135805726941383)) (lf 9329164340)) (node (node (lf 711654513434574986) (lf 1035927978309894198) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 126458200121478) (lf 1130522266477199422) (lf 126458200121478) (lf 126458200121478)) (lf 2023603) (lf 126453166358630)) (node (node (lf 125355399856260) (lf 117653784674376) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531270608053633044) (lf 101166075904008) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162391) (lf 963886874261880856))) (node (node (node (lf 4630814725) (lf 1008900880973905964) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607919) (lf 1103463281961631756) (lf 132504104607919) (lf 132504104607919)) (node (lf 1826911) (lf 8191093040436098662420) (lf 1826911) (lf 1826911)) (lf 3424633)) (node (node (lf 14161191059) (lf 117654858416180) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 1130507971080994852) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584129097) (lf 855785095410728998) (lf 7584129097) (lf 7584129097)) (lf 126453166161978)) (node (node (lf 4228112411) (lf 123151745351738) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 1130525566756962392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798679) (lf 1035913683047514136)) (node (node (lf 3288653833) (lf 126452293746760) (lf 3288653833) (lf 3288653833)) (node (lf 48934106488855) (lf 792726996127137800) (lf 48934106488855) (lf 48934106488855)) (lf 3309863) (lf 123153758814232))) (node (node (node (lf 4899086345) (lf 1026915281496997932) (lf 4899086345) (lf 4899086345)) (node (lf 101717107957911) (lf 1130514566540247052) (lf 101717107957911) (lf 101717107957911)) (node (lf 23623114840) (lf 8191048005539336503318) (lf 23623114840) (lf 23623114840)) (lf 9060171800)) (node (node (lf 116558232961156) (lf 1080989262411497524) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 1130534359494672422) (lf 14161633475) (lf 14161633475)) (node (lf 15906480301) (lf 7969885249331675054128) (lf 15906480301) (lf 15906480301)) (lf 963886877550231636)) (node (node (lf 15100797085) (lf 117656200593466) (lf 15100797085) (lf 15100797085)) (node (lf 14832738501) (lf 792714901499052040) (lf 14832738501) (lf 14832738501)) (lf 2056413) (lf 123151745187864)) (node (node (lf 94569476931722) (lf 9150611997831264501844) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798002144061571270) (lf 972881979022753800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567) (lf 1008892084880834588))) (node (node (node (lf 42334217805837) (lf 136347495383092) (lf 42334217805837) (lf 42334217805837)) (node (lf 16644571321) (lf 1130525562193559572) (lf 16644571321) (lf 16644571321)) (node (lf 1876069) (lf 909828289865531414) (lf 1876069) (lf 1876069)) (lf 94567328596012)) (node (node (lf 963870385950048390) (lf 100064014319670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026937276964839618) (lf 1103500667773452336) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7584210993) (lf 8456454151)) (node (node (lf 11476983971) (lf 8456585274) (lf 11476983971) (lf 11476983971)) (node (lf 1835212) (lf 891795194289242120) (lf 1835212) (lf 1835212)) (lf 3227913) (lf 123151745237016)) (node (node (lf 1062944631225090188) (lf 126452293746778) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 6051198665889813790732) (lf 66526426882073) (lf 66526426882073)) (lf 3375445) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 286739) (lf 8412670146501176623132) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 9150621013826612281444) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 7010429357724455305228) (lf 48933972287513) (lf 48933972287513)) (lf 3359063)) (node (node (lf 112711552835717) (lf 105560230330420) (lf 112711552835717) (lf 112711552835717)) (node (lf 483381) (lf 1130496975025029142) (lf 483381) (lf 483381)) (node (lf 1099008066820260004) (lf 8191327228716233981974) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9060286516)) (node (node (lf 48929945346057) (lf 100061598515254) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276964839556) (lf 138001461477438) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 811091) (lf 1117015861950873696)) (node (node (lf 8338730055520019054755) (lf 963875880487796800) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 747682203089190920) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 136347495383064))) (node (node (node (lf 1335443) (lf 1080958476085526572) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 16845832200) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 6124994653782087483412) (lf 136354476007636) (lf 136354476007636)) (lf 3514795)) (node (node (lf 95668115947654) (lf 116554273030196) (lf 95668115947654) (lf 95668115947654)) (node (lf 96114251527134608588390430) (lf 1130511268944838682) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1071983720075411622) (lf 7010555471708161441828) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064887128118)) (node (node (lf 15944730714125) (lf 963875879145439290) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286983) (lf 1130514570298343492) (lf 5973286983) (lf 5973286983)) (lf 1859763) (lf 131950724497520)) (node (node (lf 88859811120685952352403462) (lf 7114276936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510599237781) (lf 999889283538255880) (lf 121510599237781) (lf 121510599237781)) (lf 3326231) (lf 1080980466318344216))) (node (node (node (lf 13221666949) (lf 94566456180780) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685166) (lf 1130493675819008012) (lf 131954281685166) (lf 131954281685166)) (node (lf 105784551419033653416149022) (lf 6494019607249497178132) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3416479)) (node (node (lf 1220629) (lf 7114276916) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1130500274633703462) (lf 1597507) (lf 1597507)) (node (lf 8121098313) (lf 999900283486847014) (lf 8121098313) (lf 8121098313)) (lf 9060728890)) (node (node (lf 1302683) (lf 136347495497786) (lf 1302683) (lf 1302683)) (node (lf 13624688778) (lf 693631310173929480) (lf 13624688778) (lf 13624688778)) (lf 16577781975) (lf 954857684640038936)) (node (node (lf 303113) (lf 9150539935839179931724) (lf 303113) (lf 303113)) (node (lf 122610110882003) (lf 101166881308680) (lf 122610110882003) (lf 122610110882003)) (lf 3309873) (lf 7084324429206577840156))) (node (node (node (lf 221195) (lf 100062672109620) (lf 221195) (lf 221195)) (node (lf 105015642841255) (lf 1130485979774369812) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843423) (lf 7969732112650693017622) (lf 1843423) (lf 1843423)) (lf 9328869400)) (node (node (lf 30238650343447) (lf 1117019159478976564) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042054213) (lf 1130512369530224682) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324327) (lf 1071961177267748926) (lf 69826438324327) (lf 69826438324327)) (lf 1008923973604081750)) (node (node (lf 123158188507292) (lf 136347495645242) (lf 123158188507292) (lf 123158188507292)) (node (lf 121509793800333) (lf 909808493555515400) (lf 121509793800333) (lf 121509793800333)) (lf 1720444884563640414) (lf 136347495333912)) (node (node (lf 24741897609229) (lf 8412724221582542372950) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798001593970114710) (lf 972885277557686280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227975) (lf 1116978477548339228)))) (node (node (node (node (lf 1106053) (lf 963856088204754972) (lf 1106053) (lf 1106053)) (node (lf 7449468971) (lf 134700106678280) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769369) (lf 8191020978444014092300) (lf 66526963769369) (lf 66526963769369)) (lf 3359067)) (node (node (lf 918828891447050372) (lf 117653516124212) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532525) (lf 1130507970141470742) (lf 532525) (lf 532525)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 9328869428)) (node (node (lf 50029725442067) (lf 7822338321638029361206) (lf 50029725442067) (lf 50029725442067)) (node (lf 98531217785703672605851654) (lf 138002266783818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056437) (lf 125353654730852)) (node (node (lf 6778363941) (lf 1117004865827602504) (lf 6778363941) (lf 6778363941)) (node (lf 14295916691) (lf 882790193923571720) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 117653516124184))) (node (node (node (lf 872488965) (lf 7822239236948668891180) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 134703462531080) (lf 4362477613) (lf 4362477613)) (node (lf 15101305045) (lf 6125057704176870785044) (lf 15101305045) (lf 15101305045)) (lf 3285391)) (node (node (lf 1204243) (lf 116555346772020) (lf 1204243) (lf 1204243)) (node (lf 105565935550638) (lf 1130525562596212762) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121016421) (lf 7969849213937586257956) (lf 8121016421) (lf 8121016421)) (lf 9060286522)) (node (node (lf 10537312397) (lf 105560230330426) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 1103500669249847366) (lf 48933166948361) (lf 48933166948361)) (lf 2007269) (lf 819740897712504856)) (node (node (lf 1035923583015338118) (lf 1035953265466703944) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9003002018649834406036) (lf 855775192826560520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244315) (lf 1035945568885194776))) (node (node (node (lf 319495) (lf 1035922479140896812) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 1130500272888872972) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340830) (lf 7969849205141493235732) (lf 123160269340830) (lf 123160269340830)) (lf 3441023)) (node (node (lf 46732801187861) (lf 1035951066443415604) (lf 46732801187861) (lf 46732801187861)) (node (lf 13356277955) (lf 1130511269750145062) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7969885243834116915238) (lf 61030076604459) (lf 61030076604459)) (lf 1116998270033264704)) (node (node (lf 10671579287) (lf 1080976068271767610) (lf 10671579287) (lf 10671579287)) (node (lf 13758980293) (lf 855760899175186440) (lf 13758980293) (lf 13758980293)) (lf 206716307161176) (lf 3892740120)) (node (node (lf 58827831894059) (lf 1008918473160212556) (lf 58827831894059) (lf 58827831894059)) (node (lf 122610110881943) (lf 972874282441244680) (lf 122610110881943) (lf 122610110881943)) (lf 3522869) (lf 8855211860285916020764))) (node (node (node (lf 1269899) (lf 116553870164020) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 1130496974890811412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7969741119849947774998) (lf 7181492323) (lf 7181492323)) (lf 9060728856)) (node (node (lf 84023517546404981246148614) (lf 131949851967540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111747289283) (lf 1130534359763107882) (lf 117111747289283) (lf 117111747289283)) (node (lf 110621361574202983892762670) (lf 999917876880851032) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1117010364661170262)) (node (node (lf 2617548835) (lf 123152416636986) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 738672804676943880) (lf 6375989323) (lf 6375989323)) (lf 3293443) (lf 1008906378532012056)) (node (node (lf 95119232770189) (lf 117656200757334) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 972886377069330440) (lf 66526426882133) (lf 66526426882133)) (lf 3162443) (lf 954848888547131420)))) (node (node (node (node (lf 1597573) (lf 864785690750517292) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 137999044263944) (lf 11879702699) (lf 11879702699)) (node (lf 123709622509781) (lf 6493929530858903093260) (lf 123709622509781) (lf 123709622509781)) (lf 3244383)) (node (node (lf 647185) (lf 126450682888244) (lf 647185) (lf 647185)) (node (lf 368669) (lf 1130525562327777302) (lf 368669) (lf 368669)) (node (lf 61029808136231) (lf 828753601907441700) (lf 61029808136231) (lf 61029808136231)) (lf 9329000500)) (node (node (lf 85232590831888008332066826) (lf 8855392018564662329398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023044291) (lf 1130511271360757822) (lf 127008023044291) (lf 127008023044291)) (lf 2056439) (lf 1117019160754192486)) (node (node (lf 94569074278532) (lf 1026937269984591944) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933972254741) (lf 747687700647411720) (lf 48933972254741) (lf 48933972254741)) (lf 3326223) (lf 136347495497752))) (node (node (node (lf 1409392645) (lf 918828887084318764) (lf 1409392645) (lf 1409392645)) (node (lf 4362477585) (lf 138003205521416) (lf 4362477585) (lf 4362477585)) (node (lf 14832803997) (lf 7231862348601457147924) (lf 14832803997) (lf 14832803997)) (lf 3252619)) (node (node (lf 10134659219) (lf 1008923970718318644) (lf 10134659219) (lf 10134659219)) (node (lf 105015575691422) (lf 1130500274499485732) (lf 105015575691422) (lf 105015575691422)) (node (lf 8121016393) (lf 828759099599880230) (lf 8121016393) (lf 8121016393)) (lf 125353654517818)) (node (node (lf 990878240020267148) (lf 116553870278714) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50032947060803) (lf 1130522267282505802) (lf 50032947060803) (lf 50032947060803)) (lf 8523800679) (lf 963856087935844376)) (node (node (lf 3288653861) (lf 126450951569480) (lf 3288653861) (lf 3288653861)) (node (lf 1761367) (lf 972868784883023880) (lf 1761367) (lf 1761367)) (lf 3211559) (lf 125351037190168))) (node (node (node (lf 1630343) (lf 8486466138791496826924) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578662) (lf 1130507969470382092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 8191246162823429537812) (lf 1843297) (lf 1843297)) (lf 9060122648)) (node (node (lf 117108525670533) (lf 123153758814260) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624729795) (lf 1130522264866586662) (lf 13624729795) (lf 13624729795)) (node (lf 16175177901) (lf 855785095679164458) (lf 16175177901) (lf 16175177901)) (lf 131950724382792)) (node (node (lf 14966579351) (lf 117653784674362) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 675621309442588680) (lf 112713566560397) (lf 112713566560397)) (lf 1121531563521802424) (lf 116553870114840)) (node (node (lf 90068884532267570048622602) (lf 8486466160781729382484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 122609976631495) (lf 118759604551688) (lf 122609976631495) (lf 122609976631495)) (lf 3277119) (lf 85766739230748))) (node (node (node (lf 24740957921293) (lf 126450682773556) (lf 24740957921293) (lf 24740957921293)) (node (lf 136352328261814) (lf 1103489670777962516) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 7969786155846221561878) (lf 15504007363) (lf 15504007363)) (lf 954848891969896476)) (node (node (lf 118209782210711) (lf 1008906378532044854) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111747289221) (lf 1103490772168654896) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235950) (lf 8191327255104513048646) (lf 131957436235950) (lf 131957436235950)) (lf 126453166162010)) (node (node (lf 11476967587) (lf 126450951569466) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 101165136265224) (lf 7449862223) (lf 7449862223)) (lf 3514795) (lf 116553870163992)) (node (node (lf 792728653582860428) (lf 125352782102618) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348761) (lf 999917870841004040) (lf 53332287348761) (lf 53332287348761)) (lf 3293515) (lf 1080949679992553500)))) (node (node (node (node (lf 1597575) (lf 1008900880973856812) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 138000118136840) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454570708) (lf 7969732107153134878732) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3375457)) (node (node (lf 1433739) (lf 8456306740) (lf 1433739) (lf 1433739)) (node (lf 69823350956087) (lf 1130496975293464602) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 6494019616045590200356) (lf 131407143297191) (lf 131407143297191)) (lf 100064886734902)) (node (node (lf 86871888846986) (lf 100064014712886) (lf 86871888846986) (lf 86871888846986)) (node (lf 1035945575395639430) (lf 1130525565012131902) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2056419) (lf 131950724382826)) (node (node (lf 1026915284114751620) (lf 1008923970718318664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522401300) (lf 855774093314916360) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211543) (lf 116554273030168))) (node (node (node (lf 10000375941) (lf 1026915279751823404) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 1130484879725854732) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 6494001592850987663380) (lf 53332690034775) (lf 53332690034775)) (lf 3449251)) (node (node (lf 10403111059) (lf 1080981565829988404) (lf 10403111059) (lf 10403111059)) (node (lf 12953575609) (lf 1130514568150859812) (lf 12953575609) (lf 12953575609)) (node (lf 925797) (lf 882806693175001126) (lf 925797) (lf 925797)) (lf 9060565050)) (node (node (lf 6375596059) (lf 125351037042746) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575) (lf 1080949679992307736)) (node (node (lf 401447) (lf 8456585288) (lf 401447) (lf 401447)) (node (lf 52232641372183) (lf 855777391849848840) (lf 52232641372183) (lf 52232641372183)) (lf 3326247) (lf 1117018059967332376))) (node (node (node (lf 4899151881) (lf 100059450884148) (lf 4899151881) (lf 4899151881)) (node (lf 105015777091751) (lf 1103503963892465676) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321437) (lf 6125057705276382412822) (lf 15101321437) (lf 15101321437)) (lf 105562176487448)) (node (node (lf 954848892909928580) (lf 1117018059967332404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1130500274902138922) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 8191246178216592326704) (lf 1957999) (lf 1957999)) (lf 1008922873824018516)) (node (node (lf 15101075615) (lf 123151745499194) (lf 15101075615) (lf 15101075615)) (node (lf 15906480325) (lf 101165002031112) (lf 15906480325) (lf 15906480325)) (lf 2007277) (lf 125351036878872)) (node (node (lf 95668988559498) (lf 1026938369496268886) (lf 95668988559498) (lf 95668988559498)) (node (lf 8191327264458147414166) (lf 999903577189629960) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178821) (lf 1026906483658752028))) (node (node (node (lf 80999653353768227677749252) (lf 105557948629044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228341787) (lf 1130534358286712852) (lf 4228341787) (lf 4228341787)) (node (lf 1603336999258325028) (lf 972878684648833046) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94567328989228)) (node (node (lf 963870386419851398) (lf 864791188845625398) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 954875284410613892) (lf 1130522265537675312) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175194349) (lf 9060728922)) (node (node (lf 12013854883) (lf 131949851967546) (lf 12013854883) (lf 12013854883)) (node (lf 1966284) (lf 909809593067159560) (lf 1966284) (lf 1966284)) (lf 3260681) (lf 125351036928024)) (node (node (lf 1062946280693858444) (lf 8456585306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 6124985642184786214924) (lf 53332287332425) (lf 53332287332425)) (lf 3391829) (lf 954848888547246108))))) (node (node (node (node (node (lf 548883) (lf 8486457122796149047324) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 9150666049822886068324) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865689) (lf 7305577262904345001996) (lf 66526426865689) (lf 66526426865689)) (lf 3424599)) (node (node (lf 112711552966797) (lf 1080969471201902644) (lf 112711552966797) (lf 112711552966797)) (node (lf 483373) (lf 1130500273559961622) (lf 483373) (lf 483373)) (node (lf 1099004218327990436) (lf 6272631660065350516762) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112159514787892)) (node (node (lf 48929945329673) (lf 1008906378532159542) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 134703329247300) (lf 1630279) (lf 1630279)) (lf 811059) (lf 1117015862219309152)) (node (node (lf 1351717) (lf 105561572720704) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 765696601867108360) (lf 6107619411) (lf 6107619411)) (lf 3260685) (lf 8456192024))) (node (node (node (lf 1597587) (lf 1116987273641361452) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 138001460477960) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 7010438369321756573716) (lf 52232909840411) (lf 52232909840411)) (lf 3457381)) (node (node (lf 1140957193) (lf 1008922871206674484) (lf 1140957193) (lf 1140957193)) (node (lf 96114251522628260181950494) (lf 1130512368456482842) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108012517094375590) (lf 7305703376888051138596) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080963975456096310)) (node (node (lf 10537361557) (lf 105559156588602) (lf 10537361557) (lf 10537361557)) (node (lf 48933166964745) (lf 1130525565414785092) (lf 48933166964745) (lf 48933166964745)) (lf 1728691) (lf 136348771008632)) (node (node (lf 127005875298467) (lf 8456454216) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307415701) (lf 765703198936973320) (lf 119311307415701) (lf 119311307415701)) (lf 3424537) (lf 1117009263874179096))) (node (node (node (lf 13221798021) (lf 8412580083304722071596) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 1130494775330652172) (lf 3691421747) (lf 3691421747)) (node (lf 105785658228184424664121374) (lf 7969786154746709934100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3359103)) (node (node (lf 29139004497941) (lf 136347495645236) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 134702523793446) (lf 4765294659) (lf 4765294659)) (node (lf 991345) (lf 1071957877524906022) (lf 991345) (lf 991345)) (lf 9329164346)) (node (node (lf 1302679) (lf 8456306746) (lf 1302679) (lf 1302679)) (node (lf 1679437) (lf 738667307118723080) (lf 1679437) (lf 1679437)) (lf 16577781943) (lf 1026915279751708696)) (node (node (lf 401417) (lf 954875279644983372) (lf 401417) (lf 401417)) (node (lf 119311441748167) (lf 855780690384781320) (lf 119311441748167) (lf 119311441748167)) (lf 3391797) (lf 7822194192156302082076))) (node (node (node (lf 352267) (lf 1080963973643681844) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 1130488178797658132) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305049) (lf 8191093041535610290198) (lf 15101305049) (lf 15101305049)) (lf 123154362794008)) (node (node (lf 47832447000599) (lf 131948912394292) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042086981) (lf 1130514568553513002) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324303) (lf 891820490707484740) (lf 69826438324303) (lf 69826438324303)) (lf 1035945571099918422)) (node (node (lf 15033958558) (lf 8456454202) (lf 15033958558) (lf 15033958558)) (node (lf 130305886822541) (lf 972858889278226440) (lf 130305886822541) (lf 130305886822541)) (lf 1720444884563509310) (lf 8456142872)) (node (node (lf 26941055082509) (lf 9150593984532266614870) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 999906875724562440) (lf 1777753) (lf 1777753)) (lf 3260743) (lf 7822239228152575868956)))) (node (node (node (node (lf 1138821) (lf 8486466129995403804700) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 137998641561608) (lf 4228243495) (lf 4228243495)) (node (lf 66526426767385) (lf 8781316788803793485836) (lf 66526426767385) (lf 66526426767385)) (lf 3391835)) (node (node (lf 918828892453707914) (lf 6040387636) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 532509) (lf 1130511268676403222) (lf 532509) (lf 532509)) (node (lf 7449927751) (lf 8191210137324945391642) (lf 7449927751) (lf 7449927751)) (lf 125353654517812)) (node (node (lf 50031738724379) (lf 918834385582129206) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821732469624815622) (lf 134704671424600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007267) (lf 126453166194790)) (node (node (lf 6778429477) (lf 963886874261880904) (lf 6778429477) (lf 6778429477)) (node (lf 14430134467) (lf 891797393312530440) (lf 14430134467) (lf 14430134467)) (lf 3244303) (lf 123151745351704))) (node (node (node (lf 1409359877) (lf 8412535047308448284716) (lf 1409359877) (lf 1409359877)) (node (lf 3288702993) (lf 138001997414408) (lf 3288702993) (lf 3288702993)) (node (lf 15101305037) (lf 6272631656766815633428) (lf 15101305037) (lf 15101305037)) (lf 3309935)) (node (node (lf 1543675923) (lf 1080980466318344244) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550622) (lf 1130534358689366042) (lf 105565935550622) (lf 105565935550622)) (node (lf 843877) (lf 7969885242734605287460) (lf 843877) (lf 843877)) (lf 9328721978)) (node (node (lf 14832345237) (lf 1080969471201902650) (lf 14832345237) (lf 14832345237)) (node (lf 4899512329) (lf 1130525565549002822) (lf 4899512329) (lf 4899512329)) (lf 2007253) (lf 85765799510040)) (node (node (lf 1035927981061849222) (lf 1080989262411497544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9002984002601856041108) (lf 882796790993436680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277083) (lf 1117010363385823256))) (node (node (node (lf 581639) (lf 1080958476085690412) (lf 581639) (lf 581639)) (node (lf 1387137825643986964) (lf 134702523580428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034212510) (lf 7305793440084505690132) (lf 15034212510) (lf 15034212510)) (lf 3506559)) (node (node (lf 83417800140907063963435012) (lf 123152416636980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13624713411) (lf 1103490771497566246) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 8781559997477323096102) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117656804573256)) (node (node (lf 12819095707) (lf 963886874261880890) (lf 12819095707) (lf 12819095707)) (node (lf 14832738507) (lf 891789696731021320) (lf 14832738507) (lf 14832738507)) (lf 136905775325369) (lf 105557411659800)) (node (node (lf 58827831861283) (lf 9150611993433217990732) (lf 58827831861283) (lf 58827831861283)) (node (lf 135804250415303) (lf 107764488110088) (lf 135804250415303) (lf 135804250415303)) (lf 3424567) (lf 819740897712701468))) (node (node (node (lf 1400971) (lf 6040272948) (lf 1400971) (lf 1400971)) (node (lf 9076653868811560468630) (lf 1130500273425743892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 8191102048734865047574) (lf 15504023779) (lf 15504023779)) (lf 85770967089180)) (node (node (lf 84023517546408279848181766) (lf 100060390441014) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 125907840311491) (lf 138001058758704) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058031) (lf 7969885260326791331908) (lf 132507192058031) (lf 132507192058031)) (lf 117657073336406)) (node (node (lf 2885984291) (lf 1080987063388209210) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 747680004065902600) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 105557411708952)) (node (node (lf 97318390243469) (lf 1117010363788755030) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603545) (lf 999907975236206600) (lf 48934106603545) (lf 48934106603545)) (lf 3195211) (lf 85767947239452)))) (node (node (node (node (lf 1138823) (lf 94562832252972) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 134701180551176) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043093) (lf 6051225687487578062860) (lf 136903762043093) (lf 136903762043093)) (lf 3277151)) (node (node (lf 647199) (lf 7114129460) (lf 647199) (lf 647199)) (node (lf 1564735) (lf 1130534358420930582) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 7010510435711887654948) (lf 131407143526599) (lf 131407143526599)) (lf 131950724382772)) (node (node (lf 85232590957989897477251082) (lf 1026920777310224438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117661100425350) (lf 1130512370872401982) (lf 117661100425350) (lf 117661100425350)) (lf 2023651) (lf 126452897923174)) (node (node (lf 125355869642914) (lf 1080980466318344264) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531272257522516036) (lf 765702099425329160) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178773) (lf 8456306712))) (node (node (node (lf 4630618117) (lf 954857684640153644) (lf 4630618117) (lf 4630618117)) (node (lf 91882494649641645491191824) (lf 138003608223752) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832738461) (lf 7305649324896429572116) (lf 14832738461) (lf 14832738461)) (lf 3375481)) (node (node (lf 10403094675) (lf 1026938369496236084) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 134702523777060) (lf 1581121) (lf 1581121)) (node (lf 991335) (lf 7305703377987562766374) (lf 991335) (lf 991335)) (lf 126452897726522)) (node (node (lf 1302559) (lf 117653516124218) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 1130525565817438282) (lf 58829979623499) (lf 58829979623499)) (lf 8523800663) (lf 85767946993688)) (node (node (lf 2617548809) (lf 1080990361923141704) (lf 2617548809) (lf 2617548809)) (node (lf 52232775721031) (lf 999890383049900040) (lf 52232775721031) (lf 52232775721031)) (lf 3227943) (lf 8456454168))) (node (node (node (lf 1677860873) (lf 1035922479141044268) (lf 1677860873) (lf 1677860873)) (node (lf 11437512784544503578646) (lf 1130512367516958732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818520) (lf 8191327227616722354196) (lf 193520556818520) (lf 193520556818520)) (lf 9328558104)) (node (node (lf 85771907383428) (lf 1035953265466703924) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161600707) (lf 1130525563401519142) (lf 14161600707) (lf 14161600707)) (node (lf 15906676941) (lf 7305793455477668479024) (lf 15906676941) (lf 15906676941)) (lf 136348770959432)) (node (node (lf 14966841503) (lf 1035945568885194810) (lf 14966841503) (lf 14966841503)) (node (lf 121509793849485) (lf 738671705165299720) (lf 121509793849485) (lf 121509793849485)) (lf 136905573990584) (lf 117653515960344)) (node (node (lf 90068884532267569981440010) (lf 9150548947436481200212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 122609976631447) (lf 122058139484168) (lf 122609976631447) (lf 122609976631447)) (lf 3309887) (lf 963856087936040988))) (node (node (node (lf 42333143965709) (lf 7114014772) (lf 42333143965709) (lf 42333143965709)) (node (lf 16644513974) (lf 1103490770289606676) (lf 16644513974) (lf 16644513974)) (node (lf 15504007331) (lf 8191147084731138834454) (lf 15504007331) (lf 15504007331)) (lf 1116978478823964700)) (node (node (lf 819742003734659206) (lf 100062672142390) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907840311429) (lf 1130512369932877872) (lf 125907840311429) (lf 125907840311429)) (lf 16040902830) (lf 9329000538)) (node (node (lf 12013838499) (lf 1117019159478976570) (lf 12013838499) (lf 12013838499)) (node (lf 16175079629) (lf 855766396733407240) (lf 16175079629) (lf 16175079629)) (lf 3178761) (lf 117653516009496)) (node (node (lf 1062946280693907620) (lf 126450951569498) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882121) (lf 5534689831825006821388) (lf 66526426882121) (lf 66526426882121)) (lf 3342667) (lf 1116978477548388380)))) (node (node (node (node (lf 1204363) (lf 1026915279751774252) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 134701985955848) (lf 12819226795) (lf 12819226795)) (node (lf 123159866687700) (lf 828753600296828940) (lf 123159866687700) (lf 123159866687700)) (lf 3408225)) (node (node (lf 1302663) (lf 112156226453556) (lf 1302663) (lf 1302663)) (node (lf 69823216705591) (lf 1130500273828397082) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 7010528450110397169700) (lf 135805189808295) (lf 135805189808295)) (lf 963870384875814966)) (node (node (lf 85772310036618) (lf 1080963974583681078) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933166964805) (lf 1130534361105285182) (lf 48933166964805) (lf 48933166964805)) (lf 2056403) (lf 136348770959466)) (node (node (lf 125355869642884) (lf 1117010363385823304) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307530437) (lf 891802890870751240) (lf 119311307530437) (lf 119311307530437)) (lf 3227927) (lf 1008922871206674456))) (node (node (node (lf 11074117765) (lf 94565114003500) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 1130485979237498892) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825498701915) (lf 828753600833699860) (lf 69825498701915) (lf 69825498701915)) (lf 3506553)) (node (node (lf 12013723795) (lf 117656200593460) (lf 12013723795) (lf 12013723795)) (node (lf 12953575601) (lf 1130525563267301412) (lf 12953575601) (lf 12953575601)) (node (lf 8121000009) (lf 891813892429758502) (lf 8121000009) (lf 8121000009)) (lf 9329000506)) (node (node (lf 4228112407) (lf 126450682888250) (lf 4228112407) (lf 4228112407)) (node (lf 112163810721930) (lf 1130534363252768862) (lf 112163810721930) (lf 112163810721930)) (lf 16712130791) (lf 1116978477548142616)) (node (node (lf 319497) (lf 1117024657037197384) (lf 319497) (lf 319497)) (node (lf 65426780905495) (lf 891806189405683720) (lf 65426780905495) (lf 65426780905495)) (lf 3195179) (lf 8456585240))) (node (node (node (lf 79791760533807327459983364) (lf 100060390408244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091735) (lf 1130525561656688652) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321437) (lf 6272631657866327261206) (lf 15101321437) (lf 15101321437)) (lf 9060286488)) (node (node (lf 116558702747780) (lf 125352782102580) (lf 116558702747780) (lf 116558702747780)) (node (lf 1613893) (lf 138001058709546) (lf 1613893) (lf 1613893)) (node (lf 62129856929895) (lf 8191327243009885143088) (lf 62129856929895) (lf 62129856929895)) (lf 1117009265149542484)) (node (node (lf 15101075613) (lf 125351037190202) (lf 15101075613) (lf 15101075613)) (node (lf 13758931085) (lf 855765297221763080) (lf 13758931085) (lf 13758931085)) (lf 1941725) (lf 126450682724376)) (node (node (lf 1417261) (lf 117654858448982) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1071961172301299720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195205) (lf 1035913683047710748))) (node (node (node (lf 81000833945388945089052676) (lf 105559156588596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959775259) (lf 1130488178931875862) (lf 3959775259) (lf 3959775259)) (node (lf 125909316706469) (lf 999900282413105174) (lf 125909316706469) (lf 125909316706469)) (lf 100064886702132)) (node (node (lf 7896026205551422750854) (lf 864791190053584950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1026932878448541828) (lf 1130525564072607792) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194289) (lf 9329164378)) (node (node (lf 15235080355) (lf 136347898544186) (lf 15235080355) (lf 15235080355)) (node (lf 16107962572) (lf 972859988789870600) (lf 16107962572) (lf 16107962572)) (lf 3326217) (lf 126450682773528)) (node (node (lf 1433647) (lf 136347898544218) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 6272559594774731063308) (lf 66526963769429) (lf 66526963769429)) (lf 3424597) (lf 1035913683047874588))))))
set_option maxRecDepth 524288 in
private def p21626 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24b4221843f12b225b43c08a8b02be254c55cc0c90fe52a2e2ad850d0a3e379a53dc21b14c920fe35f883f028a047241fc127107d299627f84f2907f19146aa855b0a1a147c41f83ad14ca09dc5454a6592c625ec20b841b12b2112c6ed483f92a635543228a6510ee032c3c04575870a101c2ba464591ee095412986bd120224b43228aa115360b046f48a9f044a06ac50a817303822a62322c6bf0c8a02dc093811e8c8b191435f896312f6051408e815f12da10fc2278a7a8c8b21dc47b878101ce25642ad850d0a3e031408080cb12a60eb420b82771449095612a8ab915462c1413982c110ee15645788645028a360455d81fd031620fa55cc2ad1be6053c15a82230432355c6f88ac915de06d455c4df3857a2a82328c2bb0559095612a860f850a219212ac2830c1e09543288b051be32a840a482bf1ad6360401280111af20652328c2bd04aa2a8c32282c115e119160368559045605140908d81004a00440ca81f9144e07740dd821d1595081e1038ac484ab0a0c12a860f850a22122e8c6450c1d09561428def0a7209242e88255037a06e455c8abb05762ad22e8c8c50a7217442ed86510ace0a2421f87e102be233a6f7c28511d537b65518d5515192a2e5458deb9aaa2a822fec6450bf937961a28b1892030adc4808de512f537a6557897b0ac634145564de7882a0eb2496c9011259262654d8aa30a42145453f826f04a6240447b491d85762a82480c90105320a7c4c44901923a0a6c4804de5853a23da6f1c5370882159a6efc06d1bbd37860a782b49bbf076c0ec802501460aba6aac14d1aa904ae03680b70256047a2ccc5990c8615e26eeca9d099a2aa2685cd0b1429363e6ee856e94a3012c5758ae514a205046c74ddd837a08ac10382271add37261b8836d1b91376e2218a949bb3054c12f82b49baf07045584dd5816e35aa3e1c2850f85356e02881531ab52ace41f8285104529165598a451495374e229844f1ba311841f04dcf95ce34945724dcd82e212540d24dc78c6a16da6e1c10101d136f605580a9141536860da81bb14312ace0f381e3156515ee31a857a9ab328c46928a2e840f35640cf8da11b862a0c10381411b8d3686030806500ce2a6c561814f1b41081e0cf8a831b7a2c4c6e5820702920af415682511b8a0ed4229816715ae0ee42358ad49b970dbc1b98dc995a634945684dc79a0a2b5a6e2c04b013217140784dc38156286a6dec0ad016636f26e0c3b5077a114c56b4dbf88d6059a6decd6b1535295e0388d2506820d4c52b4dbb8772277a522c1e1148936e62908515029235bc13682b49b6f2b4c24a8b2a9b6b357c5234db395362aa424a8d25154d36c601f80888b6b16d46d7c6430b7d36b62c586410b0136ae1b78373165515c62f580990ae216522b5c56b1b53163c04c4da78c6a17926d2c04d009e2b426afc06b1abd368e16583bd06253686157821f1b3f00940ee4d9d843e07726cdc3d908a536661b783731b2f2be46928af69b2713341658427067919f66928b2e833f364c6bc819f1b2e19f456f4a51815a02cc6b58a9c8cfb36645898d931b2e35e411181490cfa294211bc237013119f602981e3014a01c433e84cd161936665778d97844635ba2e2c59f0c6a163a2b7c1c7144908de2c982370ade17126cac06500ce2a726c9c22300d6014c6c8c1490149354e035812d1aa5166e320859a9b1f0ef40784d8d8446014c12e81aa9b1718b42d74d8982f607726c3c2bb04ba0ab26c2cd4d0149360e09c80e89b0304a46b84d7f83762c026bec2bf1af135ee32185aa9af315646bbc1f903fa01bc10f8d729aeb07f46b9c17503b9178632085e09a97190c2c642bf8292086415f82b09627352c5894d7180da04726a6c5210a2a0144029826d1a99352e6a58d6f82920af41584d6d83762b6a6b5c14f055d35a605a80f69acf168431685b89acb166c32085769ac7190c2cc4d6184ba0ad20cfc06f033d357e1a983409abb15bc2dd464b9a4a0f92315c64b0c8a18aa6adc25f01ed067e10f81d8832f065c009819e9ab3097c6abc2bd0559355603680bd0241354e01e80889aa30dc41b68d4f9666349459c4d4d813e028415a4d4b8446086456d8b01037628e26a4c3a701b5351e00a802903290abe0368120855b0abc05182ac9a8b089c27b417d82fa05fc2944575873218042a685750c7d171e32285c69a8714ec18483c09a83150c29582710aa934fe29585509a7b14c42a64d3b82f200aa69cc5390acd192622b85fd0c8a187a306c385073117fe31e85fe8b9f01741fc8b7e8ae7192430642578ae6173c12b4d37878234d62fd86058c921812699c23b014934c629e83f501ce0f0a697c51d0a1e33fa31dc4570c7618f43104d2d87d634ae1c183969a53004401382fc817302e406b4d2785aa0cfa692c07105aa0d12691c0b501ad348606b80250335347e2f38d1d8c5a16820bcc17702f214a268dc0550631346602a83169a2f01c41a24d158a82112a689c14b089934460a381629a1f3414685455789b615821f1c52b0aad0cfe038833e87bb0f8c28c83dc9a1b11a42b04d0b9462109c51b4d098296058c22fc45f0ac1340603882cf1a01341e02a82cd063134160a58d0388ca113a680c34d067d33fe21b856099fb08840ec4cfb885e1582323c6490c8d33e61c5838d005533de0bd821d0365) (ReplayFast.packedGroup 6 0x2b9a150c933151e38bc0a2864b14d236547138137009237a404c858d0c8616fc1408e3303a2077c1504e339266192c18380a3013e05ac28e8515094206b2150c933151e38bc14081450c9629a46ca8e27026e01246f480990b2218b42ea83070672028c04f851d0a2a12840d8823f04a20adc1504e318a3e10ec28a830707ca259c4ad8427077a2a4a717c64b14d20514716c11d1c5737745574df1899a0cf26f7c137028e052c5428aeb077a158c21384489bd3082c6f84a8f9c4e24cc0a2864b14d2365409b80a3013e026c024833306820d141a68a8f15da2b8c1098de701312a3e0148e27126605143258a691b2a04dc051809f0092082c04c8de91bce2ca455285630502051c21d83070a2a147c1f28def151d379e2c786350bca0b1401480490646379c1864de9828a192c5348d951c4e04dc024820b0132163c31a85e50146027c0a58de71bd138a612881aa9c4f24cc1b9837102962cfa499c9330671380e1a28ae69b1b052c0a48b1c9b0f361c5884339838e0ce40a48af08673192c0e380a3067236645808dfb15ee0dc40a58afe8673192c53481c715ba082c0a28a9f0502365409b80a3009202642c686430b5616fc6c68af71a4a2be46fd8b01099a075c0ea8005052a044a004c20b0502001c00481190672075a6c6c1450c9629a46ca81c715ba082c09b80490132163c31a85e501360ca4701830d058a0b2c6c64e03814612342478e029c4b00a40d54e23877a158c4ad4de98136012459b8d25068a2cbc16282cf1bd138866928b369c3f13346f24dab9b562ccc1b58b389c3b2c740aa8a8c9c37357c58c4e199bfe08145704e1786da0dc458c8d25162d385670a821104262b2a70acadb041e2c7a709cd5f14c519f633e8b369bd337a45934e11884e2be254cca9b03762a7a533ca67036e2a626fbc4a30635376e13e89669b6312546f44987899a258a325c1470c96261a558c0ab09fe2a1a13fc4cd04fe258a4c3c1bf150524ce0518a6491e31334570464b837e03840a280a30136148428a851f153636e40a5826f15962b5c3258925084e2b4c692834515a20f9401483bd03ba2b0c14088f1053a256a492cddb05320a744b3464b82962b5c6e480a301c236e456585210a2a09bc0a28a9b00ca04dc04d80491bee2b6c27984f90c962b0c0ee81d90052077c1a28ad3084e23fc11e8ac50156081411b48ff91fe261c14f89268c97052c56b80a301c236e456581451536145428f8281156224cc493842708862b4c32589249563028c0708db91596082c6fb8adb09e613e40a58ad71b9205645588ac505822b22558c1451536019409b809b009202ac11b81df03c607845238db1156137de0a58ad7014603846dc8acb0a42145413781451536147c2b18df715860a0447d8967084e1e1c56980e71a4a0f944ad4df782962b5c05180e11b722b2c2b181451536026c0ee802902ea0d145588ad3084e261c56482c11bed383e0df81c71589383602180d69c170a041504e098796381e230844a9c0b2bb45338ac09c0713dc5804e019abe2b9a6ffc20b04022bc26fec0a306d60dbc5978b3f1bf7127427b4df9899a2cda6fbc1c1158937d6016802f148e04ac5354df3809200cc197805e9be3084c5764def877a256a6f4c3230619379e24681ac9aa30dd46a84ddb92320a6c4794dad8c5a17526b9caf104a62a1a6a5c00b0132352c2b445c38c32170a55acab515ba01bc6b94a6782ea299a6c6c34515f1175e09d80650bad36260cd8d5782ea07e255dc215158517ae2ec85ea83d701ac0f581d8957304b469145d78542044c2eb86190b612ace14287ea955736b404c4a8b807e07b40ba819495032b741408af094d301bc35e4a6780de07a40ed49ed82e636324c4c54b04ed161605a805102a603da2bdc57b0b09261614081d0913b2274142894692db0e1c21e842a92b310f45004953828a0abc00c8d5500da148428a82bf0c8a09ba1cbc385072d247603381d0823b0954276811d1aaa01b429085150ab205141578d81003235f413786bd03f2191610b80a4823b13b46aa891d12a62a040368145023a049c53481010c89254e276825512a606546aa85210a2a00940b98d6b04dd254e0368011028a04823c4c78910ed247648e818b125b0a1c43b491d89da01b40c381451b020abc0128ab30ab207f40fd8901842a07723c4c283110913b650a84ed0a1b071c54f44ed942a13b448e84ed04aa148428a850d058209aa276c4ed0a1b1efc12a8261154113b628682bf0f12015c55180491312085c11f81df1b7e29fc09f85150a3e026c0a58d89155a2a746ca820b09da2a9c1f283bd130a256414d89ec89db014c12a82511a4a2aa41b680990b1a163c2c986430c6a18642df85ef0b3e18bc0e9816b001200140d6833d01e2123424e844309da2aba3c4c789154516262e186190b1115460f7823e8a1b143428a855104f62a823f9c2850fe520fe03581ef1b611efe0df8a9a8f131efc3c0829b0f111af60bd821d03b919163c082850ec115b62e1800b0c3215b2307c21703550956322860f0c8a095414f8dee8c8b1af4322883f14fe240405a814701ed2406322883f14fe0954480892d0ab6143428f8a6715762ab40aa8a8b12da112c1e683ad1556254c200878095171af455c8953151603f255cc15f15721e0255dc83f14ce258c4bd82551202)) (q (ReplayFast.packedGroup 6 0x5c4106813d00ca0a042b18b2383a20a341514abd80de1af40ee8ad302ea06dc55e4b1183762c3415d8af8862f0c5c588821b044a2bfc58dc1bb15ad2c4618b84f309fe071c57f464b85762c4218bc64b044a086c0ff809d084e04f418b80651b7634941a08d5f069a0d141628a4d1c220ddc58d8329065e2c8a708c4f1091a2b34701cad103762bda566c04906e215ac5664a4d8156029c5264acd809217941868323159a06ec5794e0195ba06ec5614dbb844a086c6c9caf9164b06ec5694b1b928e10fc49d4abf857e2be2555c06f1523077400d8a5b80de029251fc30b0c2b0ed407c4317862e28fc05082270c2a2c7251fca3f163a35bc5884a3f85021854575801b002e077218bc10f0222019402483170c9607fc10d8227044237f45708e1715e2029c01681e3155601f2325c0590c9625760388955868a0074052464b89e613fc21381c715f10c5e2138281062e006c00b801d01420774701461580b20a0430a8aea862f016414083171c4e18560378221014916b60378221067307740148344862f0a04213810f0222019402c8049060e0dc41508ae7156201c41a080a7005a02941a3807f03fe2aaa150c51d0a2a01bc35e82210127129c27b40598146051415080ab014e016454f8a431abe299471740598542029c055864b014605240a5809314ae0ce4499831700b22c7459b8b3f0502261a02cc31706720a84053809314ae052430a896312ce01642b18d9280b30ce430a89670146192c15080ab012624cc0a38a9700b225541dc8441167a11ac4ae4059826e05143258a691b2a0ce40a38149062e028c15080ab012624cc72285ad0c6a167c54b80b300920ed407580591271185618b80a30c960a84055809312660ce40538a57029605240a385150a3e0a045468b1f1632133430a83df1b762c6a30ac1490146192c15080ab012624cc18b8281163e029c52b8b19099a295419c846b134a0dec1af832f16290c5e051864b054202ac04989330672052c0a48a69013e2b845728aeb15da158c30a89a7062e0b341978ae28c2b028c32582a10156024c4998a6915da0524570814b15d6158c0a38a8501660ce404a813700920ed42248615134e18d402c859f01d524ce2798dfb09fe2bda19cc2a1014e024c52b814b0292051c055864b14d2028c28a851f1c6a389c51f8281067238ec4998b370ac6296c1ef8b350772256a52dc0930296028c32582a10156029c19c8e3b029238d452b8933166e158c52d8a691c4e0a04235894706f60d7c1978b249267024c0a580a30c960a8405580a7067238ec5348e27029238d41408147147e109c2668933167604143c049338542052c0538a5f08d625041bd835f065e2c9a19cc93309e5024e0a58149028e0a84053864b14d2145428f830707ca2a440498e011c220a044b1895512ce386c266856306722afc54a4e1b967e0ef454b4e118a3e145418383e5163a2a3458f8a55077a357c6c989de9c03147c28a830707ca2b845428aeb15da0ef42b189e281272a4428f814b0a2a051c18383e502920a8405380ab0c9629a45588a3f1bfa0a0455f8339084e024c57f4abf9c26388c2a8cd5f14bd0ce659c8b370ac638c2049c64b14d20a84053814b156205246fe8281028e28fc0598a91012605146ca80a30596109c59f8a5f099a0ce455f883f02b215426fecb1d14aa109c70d4a3f9c7a357c51f4ab195d6292c2138e009523147c0a58515028e0c1c1f28149054202ac3258a69014613cc5588a9109fe2a0457f8d8d877a2552548c2a10156028c279814b014e24ce27f8a4d15fe357c708456d89fe2b7219cc049006205bc2b681d68543192c0a280a305420ce45538d251bf638ba19cc2a1067205143258a691b2a04dc05180491266051c0a4814b1c7237f404c858d0c8616ac2df85ef152237ec71f81151c82363271fca911a4a39247228e471c7d391654b8e45163d39265428e4781660a2408c4a9195222b9458b8e458166390e14081189c83045408b80b305022a3271fca8d152638960048df09bf3158c6fc45958b2a0262499c2a1067205143258a691b2a04dc051809f013601240a38149029638d471c8e271bfa0a0404c858d0b22190c31685ab0b7e17544998e251a4a38ec71e8e3f0166044a71fc28103aa2cdc2b1828f0545075614084cd052a075271eca95084e2a4a71dcb3f084e353a712ca691c4e0a045998b2f084e158c59582a7068a09447124e3794d22b946fd8e369c7338e4105820d162e37ec58f4e3994d22b845728dfb1bd138de6e7836f15d938766f48e1c9bfb028c5328d51165e37f47104e35962e2c7469284271631389e6e7842715d50a860a2864b14d2365409b80491266389c1508aaf153a38d410680989b27133458c4d8d81662a12150cd93054224cc183864b14d2145428f8149029636345708b1f1c6e2a341f283bd1632133421389de9c3b2b841068b1e9b270a847138933028a192c5348d95026e012407081531c3a2b8458f820d0132163432185ef1c6e364c58c4e37828a192c5348d951c4e04dc02482a112662c7c570820d0132028c04f809b068a379c1678b149c6b389c499864b028a028c04f809b1c5e0d146f382cf154938ce1d384249bdf0d1c1a04a8f820203aa150c1450c9629a46ca8e27026e01244998de9013216443168617151e38bc1508aed1bde) (q (ReplayFast.packedGroup 6 0x171604c85c501d5024e183851d0a2a024a2eec41505f916de534844f08a6145428f8ae108c20ad413383e085730dcc183805908a60ed4227804905720b141658d171b6e0ce418842b986e6016422983b5089e01241858313064e125415c456d84a6133447b456b80a619122a8caed03aa298a18cc51d0a2a0c6223dc22512b90d0e1128dfa8437086c0524339864e118459a4335852a074218cc21b01250c5e02c804908a6113c1da830b06260c9c24684f708c22cf20ebca69059601640248453089e0ed4185832703ad0ba6246831881df01246b98afd150e041407742b988c22b52151c215152100c6682803085431184227410d95da01bc35e8adb036e3812019c13b00ca01241508a69044a37ec2798ae5006604342f286350b1e0264102856c8543016453d82111c0100ce01982a115c900ce183836b006509f6102820f158908461108aaa821b016422983b5089e012408682cb06260c2c246832709ee08840ebc46115d10436183803385422b9a018c317006200cc0868207163a05ae0b581d6840f0844032813b0502081a108c0a70aa1081e59f820d1a4a2cbc1b98071009202642c586410b02084457f8d5f040e297a108cd2505462cfc5978373041a012404c858f0c6a17942db827d167e0834597837300b2012428e851515ae12ac0b88495034a1adc188825104a60ed407e8a94821b00c40198aeb00e21af456b821102190a8e6928b2f06463404593421180b208544ae4033862e00c459f8b37006602ac0538aff14be0afc58e81d515d61334140805b128107ae24a897483ab08540f54033862e00c459b8033163a07540ebcad71b0e067a0eac03102d7043402c82190c960ac2019c31700622cfc1b78065009204ec10980990b1a190c2d585bf006629a457584cd050207540eb8005022500ce18b8031167e0dbc032813b0092084c04c858d0c8616fc56b803315d61334140817103ad00ce0188ad7062e2cfc1b78065027601241098099006604360dd8afe806701bc2c686430ad2162c320858100620194024821503d607640ee8a5f03be05ac01686c500fa0cd4086800a80630c5c02c82b9006200cc10882a3014e37f4111895c854700c418b82b900660844040820d00e2354409e8065009202642c586410b020a8c0cf8af1040e37f2151c2b9006609f602c8233842e2572108c13d00ca0a04108821712b601c41088345059e0b140148217041607246928d510092156404c827d0b1e16442c985630c6a18b430c85e50baa18bc15382a31abe07e4422833909d60ba41198af686730944029848d035d0ba602484eb061a08cc1918af284fb354410580490132162c3208581160201c4709820783c637bc362403380620ae418b827d0066081c0538dfd0432256a103c317057200c413e8033010201c41a282cf058a07fc6928d51027a019402480990b1e18d42f282e90432380c5668495040d0ba618b8081009238d45658db1162900ce0388345059e0b140ff85151a4a14742558d51027a01940248281006602640538a571c26158c4bc84951b6900ce0ff85150a3a12ac09e85910c5a17540198563054e25e40d1848f15a100ce2c8862d0baa163c31a85e50a2a14742558d5100922b6c5998b2900660c8c221830a840f081c564427d85720846038805912a900ce4bc81a3054d00c618b8031006629a46dd8ae0806700c40198211043e085456581bb15e1084601982b9033301c419c408196262c7a019c0310572349418b8d51027a01940248aed15862b841088081157a15ac019408180622b8410c8e008067167c02c82b504a229445428dd915bd00c615c8071062e354409e80650092156401881ff06820d141a38029002a0b14167827d14d2085c7138ae315ba00cc19180ab15620264039858b03f219042c085dd01020ba4522847b033109f615c803103fe02841a1821504fa256e6af8a4c84fb0c5c28a82b91a4a14742558071068a009c1a08d51027a019402c80490a3e02642c8862d0baa2b042b1827d12f60a9c4bc825109be25f41bb8973087a256c07b83e4958335fc56d4343862e0d0c5764031857201c418b8d51027a01940248abd0062014c5348e271bd202646808ae31bce0d1255ec07100b2029c5488ab080630c5c14b8e15057201c46a8813d00ca012404c858b0c821604018833906851b1601680808687158c18b85150572349428e84ab1c4e2b0c24a827d12f100c6038806515da07640ee81df005205d41a18ac1068e0d4c018808114c50ae621386c505722c6411182191b250ae62138abd15ce1b140ff83171672354409e806500920a042b18b11042e2be405580990b2218b42ea82b905452c4618b84271672158c55e8ae705021b140ff8d51027a01940248b110132015c3c34b11884e2b4c0b88563050204f4032858d0b22190c31685bf0baa2c8a55ec6c503fe028404e8317084e2ce46a8813d00ca0164024821f0d7a085458c8ad315f2158c05580990b1a1644321862d0b56175455e82a70546094412982b71c7a058407b8123015a044a55ec6c5084e087c13e8b188d8b0c5c2138b391aa204f4032805900922af4573820d0d8a2c6455f80990b1a1644321862d0b7e17546dd8b10957f02ac55f46c595ce0a042b186c70d8a02926ddc2bf033d2af62138abc962301645698dbb16322c441584dbb95a6) (ReplayFast.packedGroup 6 0x15466c08a6289cf2bb424a8ac2862f2bb45618a850ac6094c48d422b877a2a3a107c20f1585043603681210032029202dc5e10aed00ce004805915462b840368d9f024100c609f8143152a3554556400980b200c400480ab00660434526806b1abe2afc0ea8b130456016c56e41d5844e35bc6c2410d857e00ce01981d5021a02040188009014e29546af8b1900b7133402d89a485432b2c040851d0a2a12ac58b849513ed00ce01981d5801202ac08681d51a0a2bc458084e715fd07560188009014e04342a88d050c8a07545348aeb0ac60c5a0eac009014e0754682810d0aa2016401882a1128201544bd84e78ac60024018831780b6269a150c51d0a2a0c1c24a84ab0de625f44fd410d94f600240558059021a00cc57840ef9af6178a019c281001200c402b877880130024077803305422c4c0cf82070376372a150c03301de002402c8227056a257418b825d1a0a15bc15043179a0a0a840dd8dc915ad0a8657c836d15fd00ce077803100660a846a883170502258c4b384e71a0a2cfa18bc0ef054235442c942a1806603bc02c82a100a60d0c112895d062e2c5c1b58b18854334142db8b1b054116de07782a1037637222c9cd0516390ae60f188388543002407782b91b2e0db41504339924a23fa15cc0ef00120dc4150cd0515fd00ce077800900663544103827f06e60dbc682867c84ff2bb403786bd1ad9081e6cc8b00806703bc02c821115c2081c6e7833306da00cc575420786e23414575410d84222b72077c1c7001200c402c80ef021a2c041038d97045609fc56e422b843e2aaa103c19f158a2c0428e85150ab20c1c24a84ab13ee25840db8207039213340e58af910ae357c0fc420795ba087c55a410d81de0024113810d126606fc562410d80b2089c27b82b50a3a145418384a704ba2bba077c009006201940248af1027616dc5808213013216342c785910b26190c31a862d0c3216ac2df85ef0b3e185c317810d15ee365c0778a691c4a2b72077c05515e22c04109813b00622b140778aff0c96158c1da844708aa0e0427c84eb091a0c6a086c00915e204ec03280490b6e2c0410980990b1e18d42f2858d0c8617bc0188059057229a456e822b021a0c9c10382a115f90ae658082b9067116de0048af1027616dc534822512662b74194822a8b6f0024578813b0062019402c804904fa2b1404c858d0c8616ac2df821115ba2a044b944e98502094c47940ef80b2114c1ec83b5079603ba19cc3070a2a14742558af1158a2c0457f8563092a27ea115c065009200246ff80990b1e18d42f2858d0c8616ac0e4803100b22a043588119015a001c059830b0c2a2a1a0ebcaff077a2a1a086caf102d62c02004c03100b208ac0048053042e04340eb8e3712660c5c04080a50dfe139c37b43178062016435941d7842e0c1c4ae8a7b1b55043608682bf1a0a1bd2086c2bf021a002410b8a6900a608ac018806500b201244998e390132163c31a859f062e261c35981d6862f02044ae88f10149075e5768ae10ac61bfc052416b8502158c4b3410d8012085c018806500b20c1c0868297056a09441338a7b16260c5c05981d702d6114c2db83b5041a3712119c2330131075e18385150a3e10ec1f281d6862f04340048059042e0ad41338a69006201940248a8512ba083454980990dfa08ce4aa858c83af019405983bd13be278c2748dc4821b002410b8a690062019402c804914f6387404c858d0b1e190c31a85ef0bca1adc0868979040e113c11981d706720b2c37e8316821b002410b8a7b00a600c402c86b302191ade570808112ba1bf458c410d80621adc08648f191e22c624c3c21714d2014c0188059130e114c4fc86b385021acc05249f9876a012457283d907962a1457480b3020a03aa4c3cb2f15d62cfc6928281130e2cda4bcc58f0c6a17942c686430bde16ac0048a690062019402c8049040e114c1da82330616075c0038e42840f00c40328b3f15d6081c59b86fd859637c20ebc58f0c6a179453481d715cd1bd609d813d16390026004821900b20ac415d8d4d00621bd44ae8a7b014a2b4c589806f0dee133456146f5801200c453d8b130432016415882bb1a9a1bd45848d25161a029403786f7099a2b7a37ac0090432016415882bb1a9a00c428e8515060e0c6458984ab092a1bd40524009801200c402c8a7b01021bf458b80551a4a2c6447880a5042a09fc57048f180de23c437b46fd81022b2c28e8515060e125425586f30dea27dc4b089fb014a138410a89f915c208e40e58856801300c402c80091a0a29ec6a88b3f06e60dbc710894080133414018805914f6002456b8adb0ac6259c37e86ff014a0a0455d4009827601940248a7b1c2a02642c8862d0c2e00c44bc83071a4a0024522828112c637e44b34a4580aa01644bd8055027629ec018851d0a2a192c1da8df6801304ec03280490132163432185ef0b7e16ac018810d1a9e0a040b8800906761acc08b81d1068e01ec09181df011e298a4bcce150062016428e8515095625044bc84950de625844fd828112fb158c4bdc84515d525e62c686430b7e16ac09d803100ca0434140897382e20cd619a811692b7178c4aac6430bdd0d06038834092832cbc599856312ce1bf41408ae5108b085452d46b78ac6376a325c5630891075656181d5148d191652a81d515c1)))) (q (q (ReplayFast.packedGroup 6 0x2450a40598012016451340e9801228c202cc0590296148428a80e904de29ec076c0091436284c51c8d0b146e094c08e40e9828e0162040c009144d016602c806f0545016628e851500b203a4076813b02721bd458c8acb15c202045468d9b099a12ac58b82a1092a04444ba40e983922a8c09f803101d229fa0e4c13b02721bd454680e99b360c6202cc00901d229ec0768093144e148428a826f00b20a040e48ad315262ce402681710166094c47d88f70ac6139459b81a508a616ec1da86190b4603c20e4c2810a42145413780091436284c2b68a38823b158c48c410d8a42145413780091436284c5138d0b09d103a60498a7b01d203b671584ec81d3002428e85151436289c5188a39050213344b18d0b1b3612ac0f58a2e806716fc2d584270012289c14080330669024e0048a1c80b301641058209159501661078ae0806700140b8811915a6109c56b4009812600cc00480590219024e01980ed00130164004807103910026019805901d201b409080251b3a03a40498033001204740eb8d8f09cd075e0198d55044e36e20e4c1d701d10436111810c81db016411182b504ba002455040e9862e024e019800900b2148428a821905620ad415d8deb04d900ce004805901262a8c0368121004e379400480931bda2a8c0368059024202dc5398101015a006401280330b72047403481bf159629a457080ed099a020411281c901d205042c940e9809203a404c41c986d60d0c58b40e98092163c31a859f1c5203a2049c0330012016404981c900a629a4076847b040e340c01842079a4a01c4004805905d201c402c820703ae002402c8049153e29fc6ca8aaf01560dcc04c858f0c6a179468b82c5059e2a94191830b076a0ef42298aac840f002402c80491aaa2a7c6ca8aaf01560dcc04c858f0c6a179468b8027058a0b3c5528323147d072601981c90125075e09080270689072600480591a2e009c1578a988127024c0e48a690066002408e81c709cd0726004850d0066075c0e48b251b2d07260498e150066075c18b822b03921544103836f04fd15466ef81df00d201b402c8121016e02b46b881230b72355402480990b16163c32086350b02167c2a881bb1bea01f452381ed1bad15460248a8714de15bc562422b80da016409080b7015a009c00c8d550d6216820ebc0930066002408e81d714d219146aa85b90bde19146f4822b00b2355418385150a3e374a115c64500da016409080b7015a35541838dab00120474024855100d202642c786350b3e16dc11584cd1c362a3c53e422b809229b41158aea8b6f16dc54b455180922b9c5498a79166e019c08083bd0b89139e57c8add099a2c020ebc30700660c5c6aa861500660c5c02c85151aaa0c1c28f8dd301263854019831700da35542dc8059024202b405b83071b56012427380990b1e18d42cf8551012600cc70a83171aaa01b402c8121015a16e41838dab0376075a273c51f0a2a0c1c1f2851d095601a459c8a93166e36dc1de86e883af2be46b98a8703ae01a46e240938012016404984e700a608941a18aa70c5f01b4052450d9a0a00c2273c0331c1d024e02c84e700da048400c8093044a0292049c30709ce355430a80330b72024c110850d1b25185600480590a2a147c6e980308b7301646c08a4c8a1b0b2c1b5806904fa01b402c8121016e02b46aa8049013216342c786430c6a15a42cf8e010a1a15465418a6b1b822a3a286c06d00b2048405b80ad009205c4005802f037629ba273c0330012143218bc009153103b66ff8e1915b900ce004811d00b229ec0768aa3010201b409080271c3e03b4019821515c103b653d805901da29a410b810d0c5d03b60048059062e03b40388d2505d30d145538027024103b618b8a7b1c2a002408e80590092148428a84e700da3554090810d04de006401380ad016e08542a88453076a16842dc84cd15a62cac5498a7902e2094c08082e901d916e66aa8ae7150a04fc35845a180922a5c5768adb166604fc12981710c2a0ba62d0862d0b720ba40d24551842a01b402c8121016e02b46aa8009023a012401885510d62373c33e8ad3152629e40b8856304a6040447d80e903961684418862d047216e448f84df03491ac60368059024202dc0568d5500120474024806906de13345618a6d150a040412980e90b4218b42c88099014e36045254551801200c40368059024202dc0568d5500922bb459f861500ce35442d0862d0b22154404c44e780120164553864500aa211218bc00900b20c5c0388345004e0abc3df431780b20c5c229844f060e29ec28a851f09ce35546e844e780122a6c5338644862f145453d851d060e12ac70a800900b201240188317066601c41a28027058a0b3c1578aa5155e2ab46d9832306e6158c18687190bca18d42c78099014e357c52143178a2a29ec28e830709563854004811d00b2148428f8dab0d623554086826f07ca085418b80670d6613346db8b371526158c27346b380da016409080ad1aaa00240188a971c362b6c1298dc50aa3029c2a846b18a2a147418384ab001201645578a9b155a19142b1849500de085438b80a48c8b0024716462f8012047402c8aaf12ba3772273c3bd13d50c5e28a851d060e12ac57584e7062d18560248a9714fa15bc56d45ef827e2a5c54985b7899a2a122b7c2531b85) (q (ReplayFast.packedGroup 6 0x4145fb492580aa0f7248fc427067516260f18588923b010c06d458980fa162448e491b827202cc0894599865a0e542cc805e923302bc0598bf88b33166406845c580961712480c047005523fe0b781e5123923ee23a88f78a8e14a2479c1f703f204c409481f30222024c140808091e3162c3274857885a0eaa06fc54309cd036606f801101b1211628a8560860b148c24142fb85f6005418248398a3a1582418c04106aa1efe16782fc8e3334fc28b84848e2f14b42b046fd85e60ec237dc54907c91bde1c483ae85a3148c2428483008e0b4417e46f587120eb2379c2f309111ba62fe84410d8b187c22b46b981aa0ec2348c47308e200aa0adc15b0149184e34882850d7115be2b786128d7b087c6f046b780220652359c2cd1a311ac6020808a854f0a04153467d8086066a0a1c143027219f20a1c14318b205046474143827e04ec0a18c5a8cfb04f409d8c828c97012c1de85a91a3e03c2322c52d0335190e3218cdb065a335a321c323064e3362320c4db06d118f60a680f68c6b049c08d43d9859a0f6468c449b88ce158224bc497093614a20f8cd53025a00f40f8808b01be18ce21986318a5e1582316c4350ac1189e16c82d70a5105ae0b58ce08c4b0b4c17e45cd83e21732311c2cd07a2346230dc05f0c3315ec03f46178086348a30ac15501ed140628085608c1f0dec1be85011a19182e26985608c0f08fc300c24509aa07ea2fcc21902ae02922fbc2c7061517be1da80f88bdb011c17e45e582f2066a2efc2cd05f9176e01482fe8bb314ac2b0459781d6166c2cb45d5877a03c20f9c1f30ac1174e21985608b9b0d8c04645c186c215822dfc2cd05fd16ee1af808c8b730b3418045b7826215820b2c42f02c90b4e16982d10a5116ce2c584568b5f019c4c241d5829207522d5c04f1b9916a61b68da28b4f010c69045a380aa02922d0c0630d89167e0048d0a8627010c0ca405f8092017a089c0650225074e03381d2822b019408a411980ca0462187c04f061d0c36027830c80fb018c03e430b809e0c2a188c04f062506960278310822f019408b404d809a0692078c04b01e103ae02580ea867701a419d407f80c601fa19ec0690679164e31e86068b2318f42d3458f8c8217b22c6c5db0b99162e31286228b071894300456f8c6617e22b6c6330c4d15a62ec86308aab18b430b45538c5a182a005c6430015154632185de801715a4005450d8166012c6c144e980a6183a05cc04301710236035808c890b14b424241ab80a606aa0d9c053036506be02981ae835b014c0d641b180a606c20eec06f03b9076603781d883b701bc0ed43ad8a5e0eb207bc05101ed03f602880fc81ff014407f408b80d6022a044c06b0111023e035808e81f7014407d40f980a203e2241c52d0905122e296848a890f14b424344898a5a12221d9c52f07650ebe29783ae875714bc1d543b18a5e0ec2273c52b0aa511ee2958554823701b408d411f80da047a18dc0550635118e1998098888f01bc4804031827600c21b7c0091ab10d1629f8d3e85ab0b5468c434380a633da19cc009146d0cd60048a34863b00245174317801228aa174c00914350ae60048a18854b002450942a38012283a150c009141509fe5b2812516a109f60a380511ad108d626d81f6845f1194689422d88d60e02115c14b08c6058a0ebc055063905ae660825318f504862ec85f6821719042d44099857e00ce0858033001228c45138069028a35c409381231b0235540048a21142636f45058a0f040a012c09f8035024201f42c186430b1a02641b68d05146d048600481df03c6377c50e410b8216014c019806d028a048401289530c1d042e019806d028a0484012890100663554290851504de042c0b5825483a30024512416b801228c450e84cd14f628e2019c111010208ac14081d1006629a40048559144205ac0eb8235124e08b441c8a2503ee05cc11742358012343a0ebc033058608bc0098a6903ae01ac0298559044a08bc0b981f701120564052422f80120d0c517822500a6145428f81ab04c234145098d0b146e0f946c641d7801228842ac81f91a0a075a115c033041f29a404941d1806629ec534816b801228e4682816a81db01bc67e4033822200cc0404059844213da019cd05001228c4076803300b2002410381c9146e0dbc13e813b0a4214542138563067209bc0a38065001207440b08167024604b422a8a0f088e02c430d81150bb216ca0e8c6fb1b7a02640b3859108aa18b430b844682d7002450e8d0b02d628da076c00914620164019800903a2286c10381c9056e01340768a8b1b4103b61b781c904fa04ec03281eb0142028c0048d0b146e36f42b180990b2218b42ea8617054a192c12883b501fa03b20e8c1d10066148428a8147041d074601985210a2a0744107c26f01d907460e8806b0066016411480510149081e0048a3883d701bc2ac8d7503b100ce02c803300de08840ee8175021b07240048da1143500ce01981470296043404941d180b2024c0f581c8806700245188059012607241408d0500b209f409d80650012286c0868d0b146e01340b8836d0066190c2c685d30132074411a892683a30144140813b00ca0adc705825101ee02b408c85af0c5a170411781d083d70a0402c855903f2075e0048d0b0572282a0e4c009144104762c880988223) (ReplayFast.packedGroup 6 0x278c5f6832f19dd11362268667934a037c3828423096a12fc38187110e011136336809f00aa199c67a837b08660eac1c4844c8cdb269406f870513f61b7420184250cd927ee4d280df0e0a0dec17984bf0e01199e4d280df0ccd174e2e989a500aa2d8c62a809f0662314c23080df0e0a12d425f87030e021c4422845d3865227ec2e980df1427150420c8d3e8ba72da419285d28ccf199c20787048ba72d9c2308b670546174a4fdcb6908ca037c32f842316cd269622a84a901be269450d89fb16ce174e1bd8655141a174a4fdca1b08aa269406f84a900aa284c516865513f62fb250dc45501be027c02a805107ce10241f886eb089e0f72389c4dd00aa014c24784a509961c4a50cc32117d1284e2548a12942b11bc2424a138caa0dec4d280df14261094297866a9427283c2b083251465283e00c800d086610dc06e4a0b8a46145c1f047a18a8a1e82336c0550d1633d2254c4a9134a01541948331065e19b45968cef06f61954337466d934a037c02a8e33164219b421249fb8cd610922e9c5d3084912a619489a500aa29dc1bd8655065e19bc62744a58952145c25249f9803a0034297852d060229d24fbc331065233a24f5c32f0652339a37ec38908661bf2388c5450e21278e06f842493bf007400684d309a20bfa4d2c09f089e0ce2356c4d10905039614286ac81c703940718d4a930b150c13884e692eb032c1ce48058776317236dcc99038232da368c1b5036e2f32367c1bb020e30c232ecb7302062d6a06fc65d0db6037c69f465f8cbe1b44371840b0d9d1b461fa83f90da1197e333865f07e2198a3d0c05500a20e241f046db813e1504228465d81be1b6c32e869f00a606fc66846db81be197436d869f00a2014c0df8c6e8db7037c32e869f020a199c1f8865e8d3f01540288bf517020eec5f7465d80a2037c02a83dd0db61e84402865d013e059a32ec2710d3e0af432e480581be014402a83dd0cc6017436747bf89e612a23d0c05100aa0f740298cd1176e31bc39cc1050cc51b6e06f86db00a201541ee805319da33ac63f8cc5077611ec29f85430dce068c34f46db813e258c22840df8d16037a350c019001a036a345c09f089d19b632a866b874a158206fc0df067214ac334c37b0ba619561c084d306f5037e20f854109ce037c20f854100aa01441f2852300a6129c32a809f00aa059c15e8271037e2fbc32e84930d4119760288b8104a62f7232dcbd718fe040462546598db6032c345465580a6014400c800d176e31bc08080db1885037e1f3809f0cce19b432a80df0cb2139c2a084510cb60a5c32e465b99c60a7c32d465d8b6634e22b3c5b30acd195633686670a9e0f9c32a865d04e2196429c86690c9f15942d9c5b30c9d19a602a805309ba12a433484e50cd50676006801b09ae136c0ce46058c0a34c2337c35b0ac1194e33786528e4b2d6c0df8c3c8cab0a2c32a471d89b2122a388c05500a61c2623784a68ddf0e0c6a1861d88ae1816302861c8b63134c2e94589858e0c7c185411381b6035c21a83aa80fb02c40928114800705f40d540018502078c0018113000200142c440038b62362c2e185870b5e000c03e4119884e04622c4c2010b1103c609c80b301e11b4e16e85288d8308240264689851621e233ac6750d121ce406588048d13031c06687a08ceb1d743ee80c91151194e3298661019a1952337c6890cde032c33a46898192031c34446a9986e30e41dd8c228d4f0e242a485288d1b121424180470f7d10a621f84288cf7136c04381f88cf32eac65e8323197d05ae0b586730ce219e438884b90da919e60b584c909661b4a0b5c6790ce619c41bf8973013a026c33d853f056a05ac26386a90e4e0a7c38f84f309c233920b5c09d004206ac038806f0d4e1c940b5829f19aa1c7427984cd19c919ee33c86730ce21a34263837f09ce25d433cc6730ce20dfc36084b3098e1aec37f86c28ce719e4339867a8dcb1b84372843f0ddd1bfe29f84e68de31c2437884410dfd1c2621e84430e1125f604e8961804206aa479c41912c519e614386788d2f13442b0437f86fe09da33cc2850cf11a3614286968d0f01ac03781f903ea1364326467180d601bc11e86708d03157c0fc467385221a022d0c42d082a1bd21bfc973013a01c4035800f00de008429581ab0b420b0415e815f006619cc4b0868111e6065433c897d031a1a3c34a81cb06fe158421b86870d1a0cdc61081e719a50dfe26b84d106fd25f6037898491e70af4160806f12fa23ca4b0c071057a00cc160852b12c210d42b0829112fa0a1433d497d801e00844be84d9033526164c289a50502325c5ce81bb1949269664f8c5f04a632424b0c06b003e003c037806d01b604d42af81f9050a0a4433d467f866e10a2339c67f0d3916864b085a10ce5258614489608a7b25d436143c38a7a039c1f780c9078634d41cc49878b1a180a4c2c06b00de01b460b8c8703c632224bec06b00de0b040fa497b8c8a07ea338c4d503f1193600780210335095e12b864c8b430a14338457b805a017c2bd85a08cff0a1433f497985061b324bac2850d3125ce00f809b01ed258e2a0847a92c30a4c340495b843a05ec0d646c5842e254a0c1c041011906060c081830a5117462e886c492a705cc0d6433d86d60b2c188895b06792506160823e924b014449249339816))) (q (ReplayFast.packedGroup 6 0x16b4557851d0a2a1252028c11f004e35c468b814f006500760508051003a345c0298db90065184e17f83aa892b125425586128cd305cc0d546678a3234fa331c217036119860128011033519660b981ae861f0b1c187465582ae113a329c1710d81191614282830e9d174e21683ac89bf174c4dd84df1379174e27184e1136912a62a3846f0941126e26384b31371113626484c7136110ee23b802a81bf1b6c0dd80de86470c8c3e0818f0f950c8e0c5818d0fb9090e0b08167047e0914218824080330fbc1fa83fb13b1003600c800d04860ca4028832516fd090e00c832906460dec00680510646006432a824306b61c12121c0511422090a191c0190652014400682a50032284424d86450e21090e1528560818b11ac04fc52f0a56109200dc43307610036121809f00360034235832308460314191842507121a2c1d84323895214ac3344243813e003425485d30cd105960ca8488813f090c04f83250031027e04f8a33066a006421d8465124a05945fa409f94660cd400c801b018a027c191844d02ce11a423283b3124a2fd41de8658889b031421d84690766194a21dc09f06f6195467f8162864728cc19a86451a1a191421d400d80360034191844d0202040c5ea444d864600640288b75064e31f2191c1d1003201443308b7515120c8c2268c788cc3006c00681010f42003400d810114460744226c6eb08d610ee337837a801b090c00c844d0486014c5d58a2303a200341ad843b070214040de8bc48877090c00c846b08ca2f54492843a801b090c00c801b018a0074006837b05fa1684235846517aa10ee5eb83b70cc5090e194801882cb0ef4331405582820ef4075401980aa00640b289eb0876006402a89f702cb006402a8165048619841988cda8cc3090c00c83310ccd090e21d801900aa0c7433086690485194e0af86528cd3027c375846b02c633fc1bd466780aa014c0dd8ccc82cb199c33081648ccf1bac02a870082cb015418e860f05821b7404f843702c9198602a85d30b2f0cbc59040df836e329a00cc01b01be015400c8bed145a0c742cb866106f6195467f466180aa00642358bec8b2f027c068c46b02c500d62a4826e8033015404f801d001a00641c9839517c20bf40688035085e058a068c019072600740068055072a2f8417e8437006b199c02a8a2d0d3d006602a805116f6040c00c8b4f145a0c7400680350116022426d85c0806b01540288b7b02060f9c06286610cc610d437a401980aa01445bd80af00322e3c09c85970069006604f8019055d00d601a812501a1197e217860a81bf037c02a805116f611942358bef07722fb2233c4830a460ec206fc3b500aa197c5f6841f145a0c74334401b80aa006c06f84670cda269432a87390d422d8c02a831d0e051a861c0805500a601441908b61175e2de41de8493037a2f2427f86a1094a286437384170e25278e212842313bf10cc1c483b08f4301543d049a588d6037a3d0c44d17a11ce600c800d0a5e036c506471180a21c161908b788cdb0cbc33647038032003433580da8dd711ac32a466d80aa119c1948053037e3322321c4d10bbb11bc241446781be006c23386430652007400682fd074e01445aa83bd06f6177420d84cb0dd5190e06f8019001a3524151864288cf037c21dc66d08ce015418e843a8cdb015418e837b0c870d6c21d44b583a2158221dc6450ba6158206fc0df003a0064006843b085e10c421682fd096a037432144b58032003406e8055096a2d8c1968c4e896b0c9c18f8b608877037c00d843b124a0dec1ad84b50cbe190e02a8b6718a60c8c62844b581be283c1bd40df896a0ca425a805500a6037c1988ccc81bf037c25a800900aa1c0c3218af50cd91c0e0dd84b48e03191412144b5896a014c5da80df0dc706f45e644b5896a191419284b50ba61b7602a869f863a158225ac055064a0cac5f044a98142007468b8d6f0065037e02a869f01be12a45b18a0d16ce0c7c3368b608953037c34f84a906460c9c4fc866d18a112a600d843b124a01540288c290952314a06fc69f00aa037c25a8bd117aa288c18f8501179e0e043228d0c896b01544fb44a987721ce2121c32f066233ba06fc6dd0d3e158405082c10c1e140426d82428037006c19480df0952006c25a800900aa11743718b2d065e19b467746e38662006a336c5610c8b0d744ef837c896b01541988cf48037037c25484b50dc6015400d837d0c8a0c941958a2d17c2277c22f464586fa1b8c22e8a3300aa2fb42b089df0cd9090626a85608037037c25484b50e02006c02a8a33145a0c7c514401b80aa006c3368bec8037006c1bb86e3064a117c02a8b9f00a62ec405084db048206760da8bca80371b8c006801b033a191422f470181be12a425a86e306ba174c22f46e3813e0154028851f0a2a0f8422945d3803a0034297852d060112d602a8bef064a2fd2254c0df0ba60154254846117de0c8425a8be68dbb0064006852f01b51a7e00e8d17013112a619780df0ba611842544667803a003418084d705f912d61d386a08953015400c800d0652352467840df8cce037a226c321179d037e22683290952269406f87050d3e12d4381469f813e1e8437184510d3d1a2e219837a8cdb0c845f244a9934a037c38286dd080612a43458bf4889b269406f870500aa19b422686dd0806) (q (ReplayFast.packedGroup 6 0x83668d83e082e300740b88209886e0dea0b8ca8b007e1344296856103a2024c0b88195010e0d04100c2bd006505c615182b7024605cc17482090402044415e8277010209440b84201805200946b581f39a2e00ca0f6c2db067d054e136826902a603e20e9c389084505c614085d6803b28ac01f8171003a13440ca84730905067e4bf8299124105c600e864309a214b40ef808703e62a5421889d70a3a122419f81ed03de2a6407480330126072410382ad033e080468d84cd04a20ba418e8171041a16d40e94a2b803a18ea0f9c4d1003a11c4241401d80d613442968a2b142a2a8c21885bb03de07cc281801d09de056a0eac83100d6134429681ef03e6140c0ea80328f571eac6264aa3952a16ea481c547152e14a247cc8f912052a8614d88ee946b00bc02f43f387e628d24a8c8a7050a2542060c26d018214a254fc4370d2d2a762a48704945728ac2dd4a9784962a5a2ddc0410b752a6e12d852890770a1441d4a998f1e1582521c7430dd528ae5218a2b10612a5e126802a94d708940d64a438a5a134452181ef14d62a56043837a94d7275c281878f9a8a00ca1ffc3ff0f1610344c943ff880e0ffc3c74a43948610d4268852d126309ec25a490392620a7c4814a438082021c26889e185fa11c424249d988822782375ca430dd629ac4ec4a9387c6295e2a1827292cf15241c8824d0a5125164a28285113500d632a844f0896055401a47b7880624da3d9c75908861d5a3d5cc8102022f6a3d4c7a90f66110c3d546e78dce295a3d8c7b7087a1ec206dc04501b52226444828b050621ea444c967111123e614e829b11f11bee07a86fa951f2a3c65a81bf1789190621b8640952309ec134494d850a2532547c1bd038e2eaa4ebc4310ac121264eb8a8f080a0fbc4cf47439092100c203874290932124207874493a3100c207879a9323264420183ed133526464e883f713210d461a8856093af275c3d383f913312a3e3ca83eb0f5d18561f0861507b50ace10c82b2951b151c251498d85ce2632543c27309cd2a1602e8ba2931b0b944c64a83886a0eb22ebc0b10bad2a062a28529087711d421d4a7f85da0ec253ec58f0b01111608e8555088929ee20b86f494f306340c7882894ef10dc50d4a75820231d2270c4e10ac91ea621f84410f51133e2678d1694e7105c1a24a6f807a036a001c225000529b624180470329295e52b898f07ea1e2a52dca5b133a0fbc3c74a6b88162662533c4051121298e06080fa8c0b181422b4a5f871e14a252dc3eb080a1eaa52bc3f108161e6a374c3fd0dd234b252ac4e707c6150420f46118c920e5a2ffc6110bfe0e5a528c2e11a59293611281aa890f11bc2434a4b89a2285231dc4d1091515be31d854c869715bc1a54a4781961e5247bc52d08de23da521ca430dd529161ff8403080e1e3a521c401080a26a2375c7b90f2a0ff43d3401994861bac1f987a70032275a521ca47148a290a523c9d313b20fdc4c94a4587da100c4ce4a4393520fac4f3496d91d610fc46245d192da10f42e84a3f947e1d441fa888c947f102c1f88756916722cc464843d117d22ce220843f116528e626384cb11310fce20683f308121e3251bc09b02cd28d651a83fb081e267251ac78f07ee1eaa518cd1706d128be26e87108d2f14b434b4a2b85e628721cfc519073e34fa513c1a7144b34642534a2189ae33fa50ec2cf067d1e861c487a0811300f40444a1b89a617624dac43f13691e8620b87a093f3151c23b852893ef110c21f89e6904327e441049e588862792369c5450a5118ae023804307610596268816488db11b43158534851b1b4c4fb828c8da70a2c14986d28f970a4c3e54a19808e0c0229ac4e50a6a1592507c377068127ee220856493f30a543ef47dd852a1f722c5c58b0882115a3e9c41f1a7d1f162a08d3e8e63032c39846d385221f12146c7c1051a1f4a267c2db0da50596014801502c911b623684e5099d27de14789f68f970a443e549f7852a20520b2c2dd059e05924f5c03f011526f62a284a093770b040e8464b8c960a4c559473985121f52389c7390e2526d622089dc8d1726d434546b988660bd435c49b585160a14491492f850a24ba4d2c0271a2d0666051819892f70ce410385630101220643882831101259e1428930924f0a2c1428926924b0a144b3487f90de0a0c43f4869923a0abc09a4247848e093a3fdc38f005515d606585748fe709ec55b47f1804e005406d47e9885e17623edc2890fb11e862a083da8c53160c314474f9a2e0b741678482873314241cc473985260a2c3fd47138fca0a3c444471188de1c42271c53509c61592388c53f0941173e07385ce8dcf10043734429870a10a2382c3910a511c0e1c880f30df51b6e00a819a8d431b6c350470183261222360c2930fe11a1600686848d3f1b0434f46eb87fa0ffc1f4899e8dcf0ff41f4878c8dbb0a243ed46db85261fca360c28b05260a143f446a790e60a243ee469f8d3e0a3c14187d08d4321dc14487e08d3f1f4c14488688d1721f4336c28310d5192e3ea828910d5000610280008c7b15744bd45af8282192a153c20b054d046609e81188b5714bc35345a9843236421e1c3830785125610585ae841b08342d54151809e16a208dc1510235053e0a380f8814302f431e406780ca01a45548d25154e019c54e8a691536) (ReplayFast.packedGroup 6 0x2de2002c20b084e0a042fa85f30242170c6c585950232045c03a8005092903be04d844f1426114a054c53f0c0e25cc08a848d00d6007c037806d01522d4c5c98bc30502082c07785e31b5e35ec47f891b174a048c0928e0d16d103be0388bf305960dac04d8023001e0c341908be706022ad41c0867102cd02a629f848d00e2008c007806f00da0dc41de80a917222f04140820b01de0c441638be306022ad43d086e481df01b40388b9100de2f040358b510bc636bc6bd88ff12362e8409185a704fd02a6246806b00da05442f18d7b01de02a45a2828101660462077c1510bce155468e83bd06e204fc037806d170e02cc21380f101de0a7c22440a9891a05446d38371027e013c04e806100da082c03b8da901522e244be8a6509490456246807100d60184037806d169a2f645c58bbd01c62ddc03b8bdc81c714fc03c84611a7d01e604d844e80ef04e405982cb06d60ef421385af02a20cf42f185e71af6255468e8119022a0cec07581cd039e01dc03c80e28c0f2614303869b0d061ad426186ae8d07003c010819b00de01b414d86c915c61a0a34dc00f0042066c037806d0e1a1b1c34d8ae3831e2b8a303c00f0042066c037806b173a02740e18607178d2b9634c870b001e01bc010806d0d86066c0c78b9d15c72e0c1408b9695c31c8c38540ef80de01b45c38b711786054407781188e4712f43914aa396922e5c0f38bba8c031b7c38580710046003c36c830305ce0cdc5f141998332180438f497b813a026c6b0460180de2efc0388beb099a2fc404e8aa309e60ddc570419980d60274007806f004225ec4c2819b173e066430081f4833306640e18bca92f7027401081ab1762003c4bd4ae18db20cdc37c4aa38136113c0368b8f00e22a8c37c4adf97e212445d8497b8372066c5cf476b80de2efc0388beb17e2133438f87110e1d19ee26b8482844313542ec41eb810e136c11e867b19fe07ac6bc80a30442113c4bd471789b21c5a380c4d905f21c023a5c08b03f519ce3a5876b019a1cb2338c6710ce52b76057814101d52b6e13d8a22948f00a4180405b80b61a1246ec35f0d61226e09f81d4901714b429785b88f63202c06587e488071ec420184c1098614ac523889a8f7b13bc05247bb89de140a201c7b10a5a14ac3dd840508061ef23ddc7b10a5a14ac3dd88dd01961ef23ddc7b1080e14b43c847b18a5a14ac29787b113b6132c4ca47b18a5614bc26084c313311e6e3ab8735019a1e6a3d4c7a90f621eea56bcd1b07c918b6297862c8bb7004c2ed4ad589b21212569c43305e60eaa447c88f00552b460b9867c959b07cc1678032959716842168415158b01141d54ac39a560e0c69b467f870e19fa560c4d709152afe21a83b0957b08840ee4abb88660eca55ac41b1a7d2ace5598ccb091e333a559c493092233ca558c18b031a2372417cab110c6062c4174ab1831e06344084a078986281a4b0c96101492abe11384f2955b175c06b4aab804a035a554c0b301d52a9e0bc867c8c6310b43184aa581660452551cbef084e2faa54fc3bb08212a76016805e9533004454c4841850a210254cc02705fd087626c848282f71d6c3ab84410ecd05360bd821d035502f605e814c952b07145ac4a8b89aa07da536c0b501f5116621e845894bf150420b8d3e9487069c0ca4a2b88ea0c5425349f78a4e146c1ef49f387220f82317c1450c5d16261b885888d0b0dac165830a8c370cb41a4861a8b3300bc2cc45d58282175212bc53704ae378a072c38307810036342800d01c909b6292851704d9278626a823d0a052766110898b830207724bfc49d14d50a9e09d82a68c83021c32046f389ae1bca25ac4d90969053e05a814e81c7012c07146cf836e1b3a4b2cd2901b510ae087842a92bb011417e4921887e34e21b4c06b00e20da2106c0f30419231e079826c911f2a5c54e4869844a140a41dc47105e2120a000c0a9000120c64f0848a8e0b151c25346b7867e00ca25ac47303221212218c4ef03b9007600e827b0862074454f4431803a09ec268852d086212d2157c145055d10c6218837a8c7727dc4ec89f2833f067c4c545ff850a223a2ddc54914bd16b60fd81fd04720772214c5ff08510dce22783e4857f151438242b78292059a150c0710b7508de0e48d8f0065066604e823e82eb0cfc238868c829b053407c4165808e120a018c0a3047d00760af82b7003a134427c852d02ea10d42b0816503be08f40b88d7903f206440198a6903ba16b44d283331a4a06646d281ff040e0abc0e4808106de113c1b980671b7a00c411b41658a5a134421a856102b20afc0e48d8f0066059468b41d99b1e07220bac01d09a214b40ec82090ac205d411e8d7903f200cc0cc89a510d105d60ac8425057e0cd40e482a11486078c049817503b50afe11d82bf12ba00ca0bbc52502ee29b22ebc0250d6d076600e84d10a5a05c41048561084a0cd415082b91486079c0f281c9012608ec0ec45bb859e00aa2dac291107509a6463828512c9075605780ea82e308f40fe4133857a074200ec01d0a5a134409984350ac2074415e852d09a210d42b08d5f006504ce00e84d1026605c421b863b008227820b8c4d10a5a158428e81d1091220c41004133803a057c099820903aa16ea099c4d10a5a190c0b881330ac2147c28a8425123a0cd401380b50032))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc13081ab0362090c0bf83d11379015e07089330096015c0a48c050426052c606856306ea05145fc8065026e028c08e85951b5a15a411684eb091a06c44ad8251054e2ffa116c4f90459094e0e28bfa848706ac01280fa809b01346b380f08473189c68c41ef85a624020f2c6eb07fe291420784090f3d078e1c48ad683c30f3c1e38528833f23e40cf41df83be07940f08c1483bf30440f18c60839f03d40e1c54907bd06ce0d981c30f8e032c3e041c3818e032440c41b38e8a1ca40668740833319143b7828b0e9905ae0e181c503de0a5c0f484d5036605ac0f7829703d206640e781df1a2e29620efc4ff14c207a42878a490a5a19342858239099a077c2d184a10d8a090a0efca61028a05240a58a4114a629742b1842713f9073e11e81cf052e094c0ef80a7060615ea129c52b0a5e09ec48e8253020e0404587827f15110c0e0f7823d060614ac13d8a4e86070d1c0f7829703d20664295823d067e0c0c1a4827b160d0c0e295827b16150ad601e80dc8537011406e4297847a0a5a0f7c23d03de0a5e29587f2851f35946f942438a5a14ac12189b9098226b213fc1471b7d094e295827b14e1073e0e1852d0cc214ac11e81ce8487090c24884931661090e56c848f159d082e1458892839f07143f941cd865228a20d9c52d0a5e07ec0cc8a1882d708f40d98331047a05aa0e1c23d036714ac56d41998052005431e416b8a5614bc13d8b0f08d61092003c007061504fe09f81bf03722e6a09fcc95038a2eaa090c73b100e032c3ef409d8e4a02740de8b5881df04fc0778121027e03bc5cc4151835a09ba0a1c29d154104fe0e181c503722ea2090c1bd1729045e1c383c081ff0a3c14187ea81c7004c523407789e612a2011c6f10dc1003e26b843305e60da2002c005001e008c26586d48047131c002400f801e19c400284c10d1e0a2c364400f8ce2026c0b080050a960072002c53d000a008c68d800f013601dc0b3409d837e071c61e4077930a0dfc37f406196ae070c5ad402183ca078c618400f800a008c0078a131a31005e26d8cfe801f045c0af80e28013146c29284a0800b001429e8121013a003c3438009013614ac121400f802e048404e823f038a071c024807100d60184007806f004201b40ca8077194632a46448ca7183632740d6826104ba0dac1658329014e12346308ca5061a04e41058570802f005c090827280ef02740078021047e06540774017802e026c04e896100e201ac030801f00de01b437f84e70a8203fc22984f7037e32cc6628c6b1982307c6468cbf198e123c03b4121930a05aa077c1bf038e071464940e38cee0a4c34c4005800a14f404d89850a8636fc69f407589fe12a2002c00500ea027404d801712c21c24252853f01de13ca03ac005013a01d427b80e30ed5045e34c828b0d9904565518115168e07845a5411583c607945cc40e3813a13dc01081b315be124c07140ef8d8619c44bc400581de001404e809b022a1c5438d86bb130a0ac4365829b013a003c01081ad03362eb40dc8b9c822b03bc0028199092612bc04e809b00421c2c38686b5130a0ac4364829b035a2eb2077c00500ea0662071c09d004206cc04d806f00da2e9c5c280e309ea0ad45d6867105021aac34e829d0d8d038e04e8021036601c45d9806f01de2ee4247870e80eb027401081b301360ad403a86a50e1e1c8435f8493053e2eb203ac973013a00840d9806f09ee01d407180ef09261a8c38d829f0d7503be5d384cd1771038e5de84cd17bd01d604e8021036601c45ec8b7d17662acc12986a2800b027404d800500ea151c15a407580ea038c002897b01dd038e04e87be80eb038c03a80e1000a0a5c0cc809d0136045429183e5056a045c4c282b0822f01c439386f90e3e1bb41dd83bf077a2fcc19b86d906ee159c3834115894e00144bd84e70e16130c36b40ef89ce2b8203ac07501c7038c04d844f08a603bc2a2811508c21c2c0908116822b0e2420a83e081c7026c011800f01c60f5c1e6844f01de1c2c37c81150242184c08b412186ee1c8a08bc6df0e160664011800f06061b6417386d7064a2f9208ac42f085a180438f40e38136114a03ac00500e201bc0368075170e2f045b88bc3084e045203ac075000a026c00f80e301ee01c412f8bd281c7001408a81990136007c0718337022e03fc2a3825f09ce1c7a08bc117022b026c00f80f70a8e097c27386f881c70664165836b000a123404d801f01c6045419d85f11b4e371c188830d076a0c8407f825104ce194c5d7411585960dac246809b003e01b408b80ff022a16f42f5830d06422e342138be6822f0b2c1b5848d013a026c03683b5062217a46ae81150569038e0cc848d01c6001424681990136008c00f800f00da0bfc08b85e91aba045407b411785960dac246809d0136007c18883b501fe097c13384a509e60ddc3788bd6822b09441338653170a109c5db40e385960dac04d801f067617c46d385ef062101d6246819900e201ac011800f00da2dac5a18b8116fa109c1b8813d059601d419d85f10be6369c6c58311061a01f41db832116aa2dfc5bc80a9874e0c0203ac07116fa01ac5a18023001e01d2002c199009e01c403580610046003c037806d15ca181c4b9811501c6050c0548b6b16862dc45c08b7d084e0dc41658005067601d61a3834905fe) (ReplayFast.packedGroup 6 0x1a6449085fe8acf057c345434b898224f214cc409087e110c4ce4143828623f40a1834b1245050e2b382990286242a363c4b713591a1e34387ea8d87030c00d802a8d7f051c07e46bb8316063444946b58ee21ac614287508bab0abc09a41d38762074c2ea4695850a1a522ddc0cd0e61003600685ba872f00341cb4223801a088a188c00d062110ee006843a8d5f0034540421b801a086a0d8c00d03611aae00689028d23003434846a5801a1ef2317c00d0c5d0a8600682a08d47003454b45a9801a16a20adc00d02b517e600685f88d430034699402b801a00aa34ec00d19f1033606680c90ea103fe07f87f9052621f234dc89505261ffa34cc28511211a5614888328d27136c2ec468f8d1e0a1c14288168d1f20cc148886a8d0f0a1439c46838fd60a4c435467f89b6021c0fd40a5801a029233bc935050a222a2f1c5e3127919c649e8285112515ce4cc898d136115c62b985708ca70bb41e9464d834e2a3231ec987048d187e6588bf5036e3342309cc3d16b606dc618460794ea311a300cb6f036a2db22fac1b718d117ce26c862c84d7021c13540918122017a2f8c1c1176917be3e587dd103d17a63e68293104900260048a05098626e2004c4b9095e26c2001c5250a36148429384a7000600222f1c2871095119e26b82f30866119a2eac435076505ce23981730909166645985991181170e1428836889b170c260844d099626ba2e1c5c3140e26fa2e1c4bd089916f618082fd09ae28522ddc5bb111d0ee61dd83b919b90bae1ca803905d50d961b286b08b6300fc0cd45ad85120a143f245a5874e03622d1c3b906a9166646a8443116916564f28a008b2710fc21e89a08b170a4c14887c28b13094c39e80cd0ec515ee14987c88043008402b4573876a0fcc4d483f50f2915c61f987af133e102c4f3456b8a3614942514569810e136c518440195a6148c37943fd87fa100453388a687fb1d443ad83fd0ea9100620584011115159e0a189468aaf23740fe455596be0414613454581b211d406b453d804e005406e450f81e6030a286c4c10996260227fcd1b14151116032842706da1112121c2430f3a03343ac44f189fe13c43a644ff818e032443644f58712215a279c4f30f62032406388b089e71e9c39f80cd0ec913c627887ed01961cba278c0cd018e1dd2276c51b0a261484293898a89d714bc2d8417f887a05fa267c63b13fd13361f5858a827714dc4fd40018276000213fc54504fd12fe2198a7e894b029c54e449f847a2a2a24cc545145512561db858882e313540b8448f825a0c3223ac3891595116628a851d09e2129c6928aaf0065030612680c0889313542d643f787ee2122215c24b13f110264cd89a70882268a1cbc0431a750d5609c8aa884930104167835505fd088e06a80d3087501ee03d878883d71354316407b80f6088a047c0e7049101ee03d889703d622b4047837a86d7135411e836b02e107ae215876100ba130c46c81eb0c3e18842fe8591072e1f840648108872f102426a88c5072e0b7c17086ad1a5e228a0f5c07b119e25b422b408f80f610242978433011e07ac475442b80f6233c2058760881f14fc3888709142a095e112866884930a7c124825680f701ec111c22311cd0efe13182fe84830f8c52b8d3e8447132444b408f881e1f8414a856109b6208a03dc76111d621dc141888502be10ac474852b10ee0ddc45188970d261a543f0840f077e10b420d8241068a3504411808f02ba2384432807b118a02946b881a300ba0a7c5a6810f044630621dfc7e1085623a41bb88a3112e22b406482e1080a0e742fd8573077e284c45d43bf8fc20e0c1df88c488571a842a58897003a12fc46c440f8fc201442768877021e2312204c92d10450ffe2a283e087ef0ffc1fb89d087ff0ffc1fd8407131d0ffe3c583ed0f190f5e3738a5b13261e7c1fc89d287a710cc1d5430b88d60dea054c0450151077e18581df18250f3e23786d2878f205c14288328783134424243bf888610aa1bfc28510850dd6065885086d7065c0cd84d51aad0da64a1828511310c2e03981df18be079c638412182420c2c06480cd0ebd0c2e3d180c7115502562f185790616025402f434b85320a7c4c1433d81621662192c36d123d0c4605d87fa861b00f404543038b26188422c42a7898226ca14bc63b1405006e17a801a84ff11d418a84a084d7136c0fe4263804e005406b425384a6032406587e284a7202406388ae8487090c40180c71149090e06480cb0fb108b628c852704d5089e11e82c28427135426d837c82ff0cdc1a5867e80a7014c0bf41ef87122b4a0f4c50b1089071614388708363089c6c8418386aa060a0bfc17303dd015e0bf8057180106961be81b10aad015e0028b4100ae06fc0d240f981f203dc1e483d3153506c61be842f070106962b58bfc82ff071c5a0411d8932127c2944119876a346202bcb4100ae06fc5fe40579682015c5fb80a31806094c130866880af028c08e82511682046402b805d181e094c0a2814b02e6254c48c8c0d12fe123460385d5077a0dc42d285eb0349047605181ab02e6094c5a041199682028c51e8a3b029607140e38c0d17f6300c600866904c2097412c825104c62fdc602814512822fe448c81e90a1a2ffc2ce82811af604642678c0880af051c4998c0309ba028c0df8bfd00ae)) (q (ReplayFast.packedGroup 6 0x63c0c6881484a7162412987a4872f03342dd87d484b3029c1cb415d88de0962004c15d00110836238820c873b0e2c25f412f825e0e9406c439983fa111c0fd4397806e186a19ec10706790d2e1a583ed0f6d0d2e3ba83fb129d0c5626a8630860b0054042804514610bd629482d307422572176c2ed10320a1c43642ed8522170a141c283125e221a141c2830d1108b6116892b050a220a07fc0ff0f820a1c3e841db936a076a132c4d504ca127a001c51300050a9e1538287050a2042153c82b05222172133c2a710e60a1c40f40ff852a0a24409407780ee03fc13342a9850a24fa03bc07705da132c029834b05ea136415442f580ee132c029834b04fe0dea154c52f0a9610b42b0827703a1082e26d863280b30164105427f88de05d2105c825050e21e203bc0ff099609fc10580ff05da28e42658053098e11bc56a8187121214cc03b879284ff131c4cb40ed8bd203b414a87e281ff09fc105854b01fd09fe17681b100a62622105c27f0a961134029854b04ee06c410542a7850a0a4441e427f899613042f1420d85de19ea0f7c46f0e120b3451241a9872208320bac2f30cf503b614885e880ef032c20382a680b30a44420405380a6099c076805304fe0164154817509b201dc0d4417581da11bc2a380051076120c51282f3034e07bc0ba42a9885a03b429680050a920e2420a847504ce2b4c42b846f05e21aac50e80330d5e0974341427f80a6099c26584c700a603b413f84d91132132c2638053132e1e4c4e0884f080e032c298818b054d09fe02984cb098e2264076846f00a6132c26389970f26270420380cb0a6209fa153c54d0c7217f42e38399049d09fe2a686390bfa120c16f839c84cf132c2a5849b096e26da0f7c33f0a1906a62378547000a1214243855905f20bc451386ca80ef351c03b417588de0be4365407788de151c5128d19035201da02cc38100a703b4029805905da0ddc268842d02ea152c00e808b0a5a20ec0f7827b03a218c20f7c23d0ac235e40f9417580220be40f7883b0a5a001424185230a3a145c1cb4075841a035a02cc05305da152c076801d06ee01d426881750a06099c4f5805903f1099e2ab848a82eb014c076837709a214b40ba80990c1d01d607684d1096a190c2378267059a12a4218827f01da190c166807484ff23740fc420d8a920832133c4d10d5a17b4242426593d607e2029c05306f507be002848b090a0be434841778a4a05da0e7c005054d014e0e783f304ce014c2a580ed003a13440f7827b01da09fc13241ef81da07bc2a5801d1a2109fe179830515a507be02981cf07e6099c07684d10a5a09fc0f783350cdd07be2688ac10906149428b847304de29ac3628502839f099c029854b01da00740e781ee854f00ac34882ef0d5907be2a580ed03de079413d826581b2312425b8120839f152c13380ed03de014c00e80d904fe073c07a8162839f1524268852d000a096435682ef05ee1a8c13281ce84ff0014154863682ef05dc24242678a9603b4268842505e6120c28e84d10c6506c600289e10362089a132c17304dd096623884fe839f1a8c015800d0722014406140ff803a132c07f40538a9603b402980e9803a05a2029c6431496011c2378547091a1344128800500a6073c12c883b144a069c365802b0896287456680e9015a0ce468c8267063a16bc1524259839e190c52580470a8e134417e82d1083a00641668709066a23dc1328259044e05da0e7c64305e6107400c8335030b0d6c34b40538c86292c023846f09a214b40028053039e20ec1c486ab159a0aac0c241cf8a8e0bf41688425093209fc18a83ff07b5014e32182f3084a079419a80050c86292c02382ef0d4614b4237854712ce0034029864d006a13bc0e780a4845b0a0c145887281db03b40ae422987120f920edc59513e1057626084cb0d8d03b6343820b02ba0bd40cb80ec82bb0574343820b06f6134c0c281db02b203620edc20b0d0e0dec269818502b20dec343820b09a60614155815d04c607cc27541cf81ea0aac2698547039e27dc1ee822d04de12741608502830b001435087bb014905760c284a1054d03b617a800502ba029435086a5055206a4114856b01da076a250c5310982132c3c888930aea265217ac00513c213bc0ae80a485db132c34741858d0e152c176818515760ddc4f1418585da1a1c105852f0a8e0dec21685a10762147c2918527071608e451284a1034e13f4364862d03090bb610586870a9600142ed84d308660ddc17a82ed069a0d7c351836b032e03b434e86d5075a108c36686c28dab18b4369c099046d03b623b80ec8d871a8c01580f30d851b3602884ea8bb7082c34385db06f61b240af81848d9308f44f084310d91061626085ee81db069c32680ed03091b2e297869d0d551b2626a85b08a1b00cc12e81d08417082c28645b183ee16c40fc42a789960a9a358c16b0061082e26084cb04150ffe24e83ff01ea113a357c52f0d3207443554699958a0eb22b7c5310add0e5e1cb83b08d0f152c226468388b2128a2bac2850aea257a0a9c1a70e09030606081528c6f0aac05245ff871e1aba27ac08305fd103620a84f486970d2c34382890d060d2e2b3834b0bfe10343b8840d0d6117fe34c893a8697227469e86370c8e1b242ff834a8d93241c29889050adf10fc2b745ff853e) (q (ReplayFast.packedGroup 6 0xdc032802d065a068412c83471982119413e814f0a9207b469383da80ff077c1da83bb197e049c646806502be00dc091802d03e201fc2c0810b0c8a246a0f8c34905dd077e03280370246077c2f3858703a601fc65f83470692349c66041df805a34741aa81271919074e24a84651989068625280a70c3104fe05a82b4825f2eac01684a5151e04fc41f8c1e80cb019452a812f00ca1092097ccc300ca07944b18cc300ca0f5a083c02d08961ea4662406580ca0dea06dc32700b7016c252406595920192016cac9175604bc66184bf020e051c61f827d005a059c6a081e506f601962758380805b2b240978bab097e330c0838c3f029e09f42a48147016a15145638d0d028a048c31a8465198a32340328c1f005a029c3f880db197a068466081b5067d05162348465081a0e241ae83db06fa1a5c0ef412f88d605140b18ac715922eac0a38c6b020230fc09783810c160dea0a2c46b07022eac5638ac9061610dc0e38501196904de212843503a5019609b836300ca04c41cb413786f601940968c3f08d6330c0838baa80cb2eac032816308d6330c25f810707d230fa032cbab0092237465e8ac9026e05140a58149028e32346628cbb18d601940808c3f03e2123c65a834706a602ac1028cc105920db4119832487d300f455c4397958e2b242b042ef85aa3302172cbab05b70ca465f411b82363232150c3cd18d50a060b98a4c84ab14b451042258a861f4a103c0550397147426c8483037b0d343694113810e10dc0de81cb004e0054177864108d60b6c08985d4839706f404384d90a5a34346be81f2837b0e040438437003a08846be820d03e5068e0d1897680df11f42c1806e83470a1447240cd83461f54066888a83470e5c3fe80c70f15037e06f84a8827711042d9813a83430b241a4832514fa01fa08ac3ef07d21d6a010c11500420b920a1c0131555024e0498ab1031e209a049cab110b1020604086d3002a009c014833305420dbc1908316810300a404083690a3a14540498459040e128c26f409389d206ac0e4822509f6081a040c1d1005210ec17480810342068a040c02908760ba428e8515037a1944223809908c602040498d2506de050c14084a7092608f412a81cb109906f60de81c88a0b357c2cf443b8ab213a443481aa8343147428a81a1037a1264253843b0391068e47781a3127d11ee237853f144a19a41128d190e2110c62a3846f041a09fc33d82f7144a290c2de43fb911a0a1449b419387f22a120c8c193032200aa1dcc43100bd0b7616e81c7037a2ec216ecbcb037e32da167c33f059e0b7435642a9855222521b8c3fb1106062c423435190a2062c454434f808e01041cc41db869e076c4f440558a5a143a003c59b0bc20ef41b8800700a90d3e0ed8504833b067466f41b5869e0d420cec3b918ee0edc63940df88f6037c2d781b5033a0eec5b745af973e0eec5b640df81be07040dd8804820b041c367810518490916051824488f711ec1dd8c610bea2dca2aac7ab0aaa041c0818b768b2b165409a449d813a1274081810716e606f45b7449d893a1b8c5da4519829a198c0fa450f89ae33ea23dc19d194d0ce62a1847a81830bcc56040718a320302036ccbf06e23312011c09b08a601c403683390b3e008a1b9c38f06e50036351802b001a014428745ad887e19243064595828a059a293c5490a4d143e126850e88af10fc22b44e38882115e22b88f109c5164e2418485008e00320c6c2ef05ee1a8a02bc18f031a205a010c0570042079c622458b831a063c3a04527849a231a131c263073903062918527018116262d6887b05261fda1bfc37f104e0a1c43d437f85220dfa2bac1810e95143e1c8850e89ef028c27b44d389a634ba2b9c0290db515c614287f48ad709dc1134569861a0e621cdc2e707350a5640d82950fad0efe1d68699077e0eaa0e2c5b503890f4e17983d28353009c0d4438b8716194a222cd25013104f609e844484cb08f413244f1824613c2121c123048510761428948821b29a408642c384ee0b0a17cc2430e6d034e29180d3157d0bc617c82f10839155e2968839090901d61c486f50d32098c03a454d803a0de20eec40903b907160e2881c85131d34144872a8a97053407740ff8b1603fa294c5490a520f8412fc25f006514ce1188caa833b037c0ce8bb0870b0bbc5604383870620041c3880287070e141c1880c8a6310dc2b442e385c615ca188c02b062202d41ef42e5804230ba0efc42d10ae1a642df411583be040408a42e385c6276c17082e5139d0b8e17182e5138914361f8876c8a0b25644fa44cf8b0a19541f242978c760a5c267843d13dd13f631383e089df34944d28614857f0afc2ff802a89972d5c0da8b58898f1d0c42984050e911306642810118ad102e21a843705f50fce1f9857087a70f4c007869c87e70fcc20544bf9986041463544b7893e2af44f044a989521b445d181bb195512a665c85f119350c060228300894332c466f81c117e9127624e81bb0c0d1276620810118d9126e686816288e70d6c312443b85aa0262204c0a302c50a6614c84090b2626aa218c02f005a015a205c43108160fc43d744318f720fe44f3441d8d221a8c2d5440791f610ec355406f8a0a0e6a035c06f00d607ea1f6c73307da1cd206ac2ad1609034e06a80d30d210ffe149832287f7) (ReplayFast.packedGroup 6 0x1d8c29f8ab50f660282053c0a708de14fc05587630782190c2688345008e07bc20f86ff02e627b41d182cf032a00cc38b40ab814e13e41bc40a788de1d443ab81750cf61d5416f80a70eb61ba43b340a788de05d43ab807f0ec61d643b38443014311bc3a887570eaa14ac32b80a1014e1d4c26b820d142a022423d86ab09ae2854106847b039610c2053c3eb0a6e294417085fb1586191c1838a2f0ac902863a887570a6e1d5428f80550ea629442fd807b0c8e138204bc4b10ea1025612d80fa8123033409083090f3502360218aac81130594242407d80fa351c68d407f941e14b426886d31a1901f668d8d0705b21222039c549152101c629683ce80db29e442d818b11bd01a60498ab6805b162c016400f82ea0bcc00780d280cb0324063886080c715bc3ac405f89861d4202dc4e707c6145c2a08175083d013e23784830d66103a024c741050e1d3201fcc3b188606dc5b440398bba285420780470bbd00de2ee8a15081e011c16682fd005f072c0c2402d8e8e062c3ae4007975600dc65e832f0092331401c8bab005e00b45638ac9000e022468e857d094a307c1858363007d001e01c8037197a001c61f802d19861bdc1ca878a809300e401b8cbd175600bc0038c3f005a0f2c1ea8cc3075e0e54196878a807300bc68c82d7009200e4662814b08ca38240398162809300dc65e832f175500e60178d19002a2eac0168ac7159200e42528c1f00c600fe2db812e80730fec01c8cc106da00fc01b8cbd059200b42bb858f0676110c3cb403f805e346400a8037197a00e46608ac715920d1c1a48065183d00de0178049175600bc01c8cc1000e30fc5638ac90d6600fc635804f183e029c02d833119863824662836d0282022403e859d191a35ec01b405b800e30fc0578005175600b425285770b3603ac44d8141197633142fc8a8e809f0d7c0208064807f00bc35980051756051c1ec862300be258c01f804f04362a3a027ccbb198a331c2b18077138500fe00285a9151d00be5d582db000e30fc017806d024601fc01c8cc1197e0b2c0278069005a2b1c564805b0d0a025460f85eb1ac604a42bf8c8d146a02c4055800b019e32d40c485b7192a00fc2e6406d80da0234235846508d233140388147007233040038c3f005a03f405086f5191a109c17c4071811a11ac0368ac7159201c4046800708d60ce42348c3f0dea014c279408d9a2201b203fc06d028e01fc0b1808d00fe0ed40368147158e2b2407e807180e2001c2e98cc3028e30fc016816101fa02f46a08c8d09e60fb44c8810f0695023603f806d028e034203fc3b500fe11ac083407f99860ed40368147000e2b1c56480fd00e20ce454183f680e7330c0038a8307ad01b66358cbf007233040038c3f005a2eac017807305ca01b4342407398d632fc1da83bd045e3312036c5e70bd634742bf809103a90196031837b13ae022a031c3630426023202fc3310652330c3118cbe80930ed43594039809200e460f8353061500e601c807300be32f4024802d1756029c03183cb198a0a3c044406397560ed402f8cbd0092001c61f802d197e19e41dc85770bc2166c2fb809700da0754150403980be00e416a86788073001c02f8c3f00c632340928bab197a00e401681a1068e0192031c0630092001c61f802d017a31ac0578e07198a050431781ff05aa32fc03683bd0216171202fc07f00930d040248c1f06b20d5c1cb4049975600b46618d25197e0c9c252857d0aa615e42a885770bc20ccc0248cc5000e30fc680822f197a0ed41ca82c7061e104c25682ea80932eac0538cc100920dec5638ac9036901265d58d0108aa330c0038c3f005e00b465e832d072a017c2bb857d0bc2154c24a8049082102260038c3f005a0ed41e88add18d501fe1a6830a80fb018c0038c3f005a02bc0a085c503fe18ba032c007187e32340928bab014e32f419e830b1985012665f83b505a900de213807c800f01fc024803700ca001c65f8d19081a036203fc007197e012403f803700ca0b5c42b853c800f012465e807f198600dc0328455005a0c7c0448393085a0eac05d80ad18d60eec54f86090b36001c1aa811b198902b60328089009210340a74089806e02b460f8089027e31aa044c07f1986012465e831f07760fec03f80e1016e00dc0568c1f0112136c1838065158e2b2422f83dc816f00dc1868c1f015b01fc6618049197a0c7c032802d175612942bb85e103a501260248cbf016e077a024c049075200dc056829a816f2eac01b804906ca307c03f8cc300ca00b406d83b708ba3312024c049197e01fc6618bab064e01fc5d5803711ba307c0248cbf008a330c01684a50aee15f42cd855302320e4c06e80b5016e31ac64683bb06a9046603f8cc300ca11540168a9f082231ac1da814e809302b403f803700ca1acc479829b074201241bb8ad3089901260228ac9009216fa056c0ad183e00dc46e40ad859a02d463580b7191a04e4056807f198600b408c80eb1a3a15f45d58331094900de01b812d183d012634b837c806f2eac01b8cbd024601940938c8d03da31ac0a783b5014e012422a802d08ca34046628cc1027a109c0ff866502b507b6016813908ca11ac6628cc30b4616746bd8aa5084e077e6808cc0806f00dc085c0a7175500de01b8cc300ff11ac0324037824601fc6358bab07ce)))) (q (q (ReplayFast.packedGroup 6 0x3504032814306260b0420481ab0951019606d83e30002012405383f5007e0ed46a0809700ca0e2c55d82c11a320bcc2cc819d032e2fd40e08cb0812f03ec07e80250bae028c2cc81ab0c3d019606c80db0092029c1fa83b51a8216642608124807f025c21b8433007e000406d83b5045e036c6a080d90092029c1fa83b50b32315c03280cf015d025e06d8001009200fc05383f5076a1a4c2cc844b167500fe26d80db076a35043f486bf007d000606d83b51a82000421786bf012e1a4c01fc03f0102346204bc09701fd00b60c78323005a20bc1e18350812f057c0004055868a015202bc0db076a35040cb85d7068a03ec02ac31b00aa00fe19a82a507760c72000c03f023e000402b80db076a0f5c04b8129068a04b461c8121019a0c2418d8cae825b062c0d98c4703822d9a04bc3e30582036c1da8d47068a075c6a086590bae03ec048403f823e000402b80db076a350401f8d3f012e14fc0eb865902521afc048c2dd013a1274048412985820f8a092c3b508962fd45b38b7f0f52039c032403f89b6047c000805701b60ed42258719007d033e1da838704860e0a01fcd3f0a7e00fc33a84af024100fe29f80db076a350409280cf031e198c0ed803e824b036c1da8c3b18721ea41f783f512a1047e000805707c610dc092811f010e0b042ea866104d5047e08583e300ae04946a080db00020ed435f811f0246065c065895107ea0cd46328a7701ce0b0441685331229048e0c5818f06ea00b208fc197076a048c1eb8c388003015c06c81250a56037c21b80db076a350453683d7066a1a4c000811f0059049606d83b507ae04ba06fc0d9123a175c33081cb002d015e09480570286037c1e980430801037e09480570286036c1da8d4114da0e2c2d380de823f062c41785cf078d037e06d83b507c6350416084090356346406f4057825210cc1d6838d023e0ecc179851f0d26065c06d83b51a82298c2ec836700ae04b44178c3918ca2e8c6458c1d02020494396405780ae173c0854057832e0ed435a86710532015c0738d1318cd04a62198d4101b60ed435f813b025204e435a80e7054a1a4c34a413987f2042a094c13b1a82036c1da86bf02520cd409c8a77032e04f409f85cf005904fe63280e7021504f61b484bd0ce104ee06d8d41025a04e4153412d825a0fe4286412d8d6a0fd44834123831e099a000c3e31a82048c15e82c1025a049c65684a919563074645814d0002328209cc335041504de0cb8c2b1872039c417412f866a0952094c2550a3e2b4a08cc20b06f1041e1b48231102d036e1a280da820b11d41bc40c78582031a067c0cf068606bc05f82350026022a06dc7c501b5019633980650fce032c3e741039022204c14f882881b70fec25c88b901b6040c08c83450f8a22e43d6810507f6041c02e829110aa07ac094406f831e0b9c12785c90b9615b4037412987f6272c3d688b913aa032c20282e116ce25945f240c7818e12a208cc7c50231046e14289568233040c69f853f117204641488854823314ac69f8515002e04560af837882170a1401c410787c6350415e80b6820b29dc28a8d3e82071f1425c83fa81d70d741bc40dd80920a4c39d40db8526203a069c08103e5034614a82910af5031e0678105018e040c30040cf8c26132c0e081bb1859031e082865c8183039c5bc40af87ea181204bc20d0ae501ee21f864e80731ad401c84b90efd00e6068877d0072032429f827f156a1dcc04b80cf0f061e1c06387808073012401c876900f6032201cc0c901821e0c068877d0ee2134412884b90efe00e414980af0e5d034626186b4819f132435a40c980ee1e12063c77900ee1e1421f833708da1dfc1a2864307ce0b7c214877514be05fc3bb40c189921dc2058c27103a102360588486805f26140608467005e023205fc6590a31025605f8094817b11dc0a940bb871e13f205bc0810d6d02c623d820d1a8e136441d8038815f29dc26981bd0d5902b61bd802f93c206c411e84d90a5a072c01782770bb21ab41b085230a2e27640fc40ab850a025a053c1c51102029c4688037015609dc0d840ab806e014c4694037912200dc25c88cc806f22440e28881014e234426a86ff04e202ac53984c3006e232a055c891038a220405388d10dfe09c426a804f0986232a053c0a7097a232a053c4f9038a025c36e811306f1028609b8168812f24ec04b8971014213144b740a1812e02ac00e80a0812f025c05580ad1276261405384b912d502b64b784c9127502ae49d84c312d1029e2688a4b0c86103c0c382cd0156297c05340ab88f62852053c8f50ef61f141f3895109a2177416f8871019618f44ba40a18d8221c204bc871051624a2031c07f06f9017e14280498ea20124053875c8093012402f837900c6025c3af8a130141025e02f80970ec5012602f8763009212f43ae40a780be12ec3b140498512044c024407b930a066202fc05f014e01fc055406380ee1d9202fc05f0eb601fc053405f8ece017c0568a3e80bf017c3ae80630eca297c3ab80a102761d7c272807a81571d9c05580af00f61d643ad83fd087e017c3ae86430ebe16cc29a40af8eaa1d9c056875b05be1d6421f8610815b0f9c03b87c50ec902ae3aa8757022a05ec3ad8751083e133431f80ab1a7a1d92055c3450dde1d7a053c05f0eb90286053876700fe) (q (ReplayFast.packedGroup 6 0x1fc227404d80fe01e4026801b00fe03a2026c525043a146c00d807f09ce09cc0c6837a8097052c03f8450808f346c381401d8d3e006e00d84b5130a01fc00e81dd09b208f40fc807f0a5a0dec0e585c08087107c0004041823622e201ec27314a900ee11f8502806f108c0028424806b0b9c0c7806f0a0e142423e8629073500a620d8000804f249c43f4021850a24e200fc9251191006e03f80ac802702ac01b400b94be001413b84350026002c09a80870b42074402b40138036004c29781a4803707ac009ca5f000a0e240098415074e006c13c8077033e035200dc5150036133c01983410a62056413e837280373494320837a8027145427780330b0a0ab41ef815f0ca9002e093800b004e0aba005c389157e10d453d85a10026002c2a682fe80170014005801300360e2421a8a7b010618ac0fa86bd0585006e2d0801e8027002c21a8a7b0226004c11e844c80270e2435c80870226136c6c4826a8017002c0028077086a29ec13c85a1055a067c58285f30026021c2ca4013886a0e242d080210b29002e2d0839d06f500266ab81fc800b01d4004800b00ea017c2a483890a5e00140bc801308ea011c021862b00362afc2af802906f208f40ee85b08053014c3894013871214bc00280750a921794005400580160e242ad807503a20014568825d159a0ec2002c00b0712156c009800500ea00f401380290a3a15642a484ab06322af433e81f90b420ec41248035007500f61c4851d0a5e345c01e84150a52074201ec54903e6345c32a87030077022c11440139a4a1b4a005c3890a5e002c2d08013007600f44ef83b10ab610ac25b8378807b00ec009807500be00f40d384b7089900f6009803b00ea017c00585a10712126401e801b06be0dac226403d85fe01040b883788077002c2d083890076157c26a80eb076100ee00585a1007610d40b4403b80be14bc498402189ea2afa009c0750013017c004400b8426004c01e8075000a15241c4852f001616ac01d802102fa11e408e804a804300ec002800b0b5600f4010807500be0e24297826d009a018c23c849700ca278413d4065881a0e02031c03d000a002c2d5803b0a5e11dc33584fe809b00f42a4800b071214bc025c66b07c100ee002800b007a1524297866b0175002e01e8021081a09441da82b9062e0a9401d804b009a00a416283990256019c08880f101661674005816d02de083c174404d87120134031854903c5013615281d10a9209441da848d00c60f94692803304ba37541748099022205b40e482030099018e68b86550065008603580050a920e241d383e103860b3468d8021088a07cc0fb821f02ae0292010c3890a5e16ac2038223004100f60358075000a15241c4852f01e600f4022806305a60bfc01581810cfe0192031cd01011500f603a805f071200f42ad83ab07a214740e882610e0a002201ec03d01e615241c4852f00c6021406b406380c615a201ec0f3007a18b4045c1d11ab600ca01ec40d1abe03d42a483890a5e07ec0fe82151316074416081668027004c01e408588660c1201ec03d073101d603a808509b201ac04580f305e2122a045c00500ea16ac0ae808b07461c5a045c71d010b001403a85ab08fe10342f980850dfa0dea042c00500ea16ac30b815d074a1c5a03ac1cb00be0d040e88033057a09ea032c02101ad018e009857480bf105c2a48d3e80af07ac1bc400580c6092c002806500be105c23a85250e0213541a780750892010c050823d00ad01d601e808301421024276826480c7092c002806300cb0e2426d80850036010c1cc4063820a001202fc3890d32157c21a834f0dee02e42b440058a4215242978005082a10b40a28560800b1484105824b000a017c316840909da066c3a5405f89aa148408c4057849614842a483890a5e18b42d884091315001626c8005049a092c41d802a80ab01dc2c44025883a227a00fc23d06f1004602f80c8801b00840138011003e0094296847f001900862d28021072203cc12680110a9227cc0d4880b00ae111402a4057804206a42a4801101e627cc40580570cc2175c24088dd1aed015e1c8824d004e15240f9805580e22a9a010c0f3004e15240108301153202a44f98055088a345c11b4055802214bc079854913e610cc03a8027003e00941888391049a0474137815700aa0864077405581e61524126852f13e60e442198075023a09bc02a80ef05760ac202ac391049a149c0e8811c804314b4079824d0a9203642d282f313e6057469382f5088a08da000c02100020dea016c3f107ea1ad2010c15f004210b400080630cce0efa010c15f01b60ed46a086bf068a036c1da831b01b2036c010812101ba1a6c02e83f916cd008602a80db07c603641da8d410582008432c809080430f8c06c82bd0aaa0b0402b800101b63504063814d017e008408181b306fa1aa403f802c80af0f8c06c80011a8227ac0458013035e031c02ac4b90d6900fe0dc8a94805b20bc091802d01ce04dc1db8c288003350406d83b500ca1afc02a83e3000201246a080db076a019435f82c1007e015c29580970572197c057819310bd02be07385cf020e318204bc82f0b9e1aec40b406581b60ed4689803f01b6000402480a707ea0194097819701b60f8c02480a707ea0ed416085990941019606d83e30002012405383f5007e) (ReplayFast.packedGroup 6 0x10fc036400b801610cc029400b800a002c0228029130a0144019800480a70014014837a80a3003c02880810896345c2cf4045800a00a421a8985008a0e041bd8a1b01a619440ec4045800a10d40e88033805200cc50d837a806700140148380800b011401980050701013e00d8116807b2e6c63181011865002e52f805514be002c01e404d9a8e0e12016c02d0ba1007e00f803880771364027403782be00dc01d807f02be00dc025c02b0ce900ee00e8252806f00a4019c15f00a9004e02e8012805f12e400940278642004a00dc30900250046003801080332d5c0df8c2c80230114002c03d00220ddc00880050036135401d82fb08d20c5c00c402589aa0d4c1b0801900a200cc00786550b3d00460028013002210940f28025004e036402e8b66804b135400281e5084a0cd400c80110026006c00b840b007601745f2400580960014012844b005e004c008803707e601745fa4025804a012c002800f062a014402982ab08a6283c2cf404b8096013418a405380660d0413181f2809b04cc2b5404b847a00942b5800f0caa0dec10580510a0a35e2023c0090032056409882110d01011603b8888807b01dc1bf403b80ee0b8a017c077052d009e03b84f2804b00240f5402385c2004a004c0090ab226ec08681f68013074401182bd0066357c16080330ab6156400489a50cfa1752011c01b0226045200ac0150935008600a8238802f005400b401f89e21fb406587d0803300542b0400f804e003c1a3801906f5003e007801982be0062007c0150032003c0128437003e095408984d70a3a0744241855701be175c2ea81830401007e0158020801f00ec0118019001e000420b8013003e130c4f8802f12be245c3da808f13b900ee0118001082e00bc4878949139a1e644e4808f003d00be0118985004d00ae2618012804701dc134402192be0a14461401d8992004a00cc019050a1f6a00cc7ef052621ba00ac01d00260cc400e80150076284200ac01d07ce004c0708015005628a200ac01d07ce0084296850b0a5614bc28882fb06ee006420183e1002a283200ec01d018a28ca00ec01d005e008c0e38afa80473824011402f804614ac297802f165a11842124023807a071c011403d818a004c011801d06622bea018c32f0025008e2858511004600f451983df006100f6010852d0a5614bc04f837705f628a451182e300a609da011c52b0a5e00ec519842107a21094010852d0a5e0ddc00982fb004500ee00e8a1f0a5614bc2ae8403141a02d4537891d141207f450b81e7098e004a018c52b0a5e0fda017c329002500ae195832f1465008e01185971459008e19081cc803b00741608022803b0074296852b00a600ac0b5844c805714b4295819700d10076010852d02d6065c295802b003a2ada015c52b04ed008e011802b02d60082015c02b0a5609d42968197156e0dc441782b300da0a74581402b8d620912011c50b0a2614ac0118219042e2a42011c02102d608fa010c52b0a5a113200ec0770125005602285b88027192c2b3802b002a004c058868a8027004c00e862d0c95004e00a8013113a19dc0178021005e008c00a83450d6a0f9c06585ac805f19b40158015130a21f2015c64b002a007401780d3005500be3458133002a0074015c2090bb1008e154802309660da2011c015000e12bc338401d8abe156400e8369097a19c438b868e803b00542af855904421a3a00ac0771289003614282911069001e00384d1001a26142a18d3f002a011c051803b007a13da006c02300fe003468a8a86801b008c2688007001a05dc29680010056153c017804702ae07cc00a80310ac20bdc00e404780ae008a018c02309a214b4241851d1a5e3422015c02300fe3454273402380fe008c02d837a804700ac011800704762502015c007004601fc01881668047008c0008240804701fc015802306b60dea011c02b008e001c268850300fe122c32184830bae01f4291851709ee0dec07b84330045011e0038985002a10dc146402b89a2140c03f802b130a005401e84f702cd00f600384d102ee14b421885dd149611bc1a682f7032a1b4c0f080bc8057005403f802b04e61344017841f0a060a042a7800702ee14b401e85dd08de129c1a686d303c100f62688503000e003407f8a771a2e1e3a017c015001e00ba015c4d103d2139a00ec55b08e5005603f837a801b00546a3883b041a20c2003c00d0a2e34fc003801b09ce09cc03f8a370056011c20f800d0a3a17cc00e402387ca107a006c023007a087403f800d06b610e2006c4d9003600342ec82ad039602da006c02300fe089401e802309b2121410e8089096a00340e7804a804700f426c8485043a006c03f883b14be05d41cf804d03d2176469f84e70a42008c028833f074e09cc0c8825f0185013610e83a31a7e006c549403d89b2044c00d807f007a20ec2f9833f056e00ca01ec07f003600f4089804b00fe0892025c4d9043a006c044807f0a5a15043e282d10d1a34a42ef8a5504e6001c1f286fb011603e2023c46f08e2011a015c471096a13640c8802b069e122a003c4b500361364296804d00ae026c051815502ae012c3a7803300be018c03b819f04ea06ac003806508de022415f406589ee068c2488ce480c714b42c9807308de06b202fc07f14be15043e28a55078a09cc038815080af))) (q (ReplayFast.packedGroup 5 0x140008009006629dc00e80588003001400d8003002e032c000803506f2005400382668037002c1bc82ed002b08f426a804713c1003e002801304e2095a006c005047a004c138854b093d00060008003003a2532000c017000200340014001800a001c00189e109ba003c0008285002a063c4a54001800a002c009827100020f9c4a8890d138e14e403d4015800a004c138800300020f9c065860d0c06163412389110b5a244a009c00b0026036400a8039003e008a00bc10b00050056142800280270014005815f14a9000e00280150006002c0008049083e00dc00d80d9004a09c400b82fb1a52001c07d801316aa007445e80e710cd005e00280010016006c06c8003083e00dc024801316c2001402480130002009401982710a9e002c00d80d90006107c01b802716c60c6c0108095011a005a012c0050016006c06c80030002107c01b80490047004c5ae401b800a000c005800102be107a00bc0150006002c0158013114222dc45488630046030200ac01d0066001400a8a7704aa00fa004c009002d005600280150056000c00d85ef09ae261450a804d08f5006e00a802b00061a9c002898500750056002800300020f9c0128029005e005410380a7001e006c45f84570081006e002800107ce006c01687df021e21d200ac005005e0094015800300020f9c45b88d711be138c00a80a6805f0094017803d002b10bc00a403d800a000c0058042805f0014012800300020f9c0038207117a238c47680a70a7611040078303009d006e21e853b003618740724029800a009401580030002002c4548207083d009600180d10092004c41080050006002c000841f006e036400d831b16c50056002800b01b201143494003800a000400a83d107921064053804907ce002c0198985002600ac00e8003000e009433a802908b50096002800711be002c4548001079a10640538a7705f62284011800f087e2f9a001c02f11b6000c0384015802a00cc0124029800a18842c8804900020f9c0098108804b0014000841906f629dc1c04015800a01240008419014e005401282c100160364009804b00a20182012c0050016036400084190702001c115800f032e196c014803c802b00140008419004a00541c0402580a60014000841906f600940b8800b01b2012c0284053800a0004019841906f2136c349835b005e177400e803f8056236a017c02f003a238a00ac4d5044e07440a48014803300fc00c4051800a09c416084090cd20272025c005003a00ac12980070ce900ce019831d004e0c5c68086d2808b002c02582a2806700144c2851509ce0c1c040836f066607cc32882368053) (q (ReplayFast.packedGroup 2 0x12c04e400380060a4c00e80010ae2000a002c00500020074004800701d90026000800307fe00240cb800b00020364025803116ad00260cb800b0012005c0718005002a004c005800101b209c40258019038e13a461840178016000406c804b18690056005800101b2012c5ab400980020ffc001400182be) (ReplayFast.packedGroup 1 0x300560002001c011003a000a000c0010459000e1418001800a002c00080d90006278411e800d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21626 : (runProg 6 (evenMask 217) (s21626,get4 s21626 0) p21626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h68 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s21626 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5012,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R Z5842 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2255,Z6890,Z2255,Z2255⟩,Z3713⟩,⟨⟨Z270,(R Z5345 u90 90),Z270,Z270⟩,⟨Z1461,Z6180,Z1461,Z1461⟩,⟨Z2605,Z7261,Z2605,Z2605⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z548,(R Z5439 u117 117),Z548,Z548⟩,⟨(R Z1762 u100 100),Z6532,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u104 Z2920 104),Z4650⟩,⟨⟨(R u65 Z854 65),(R Z5592 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R Z6761 u68 68),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,Z3372,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5203 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z5988 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6976,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3760⟩,⟨⟨(R u71 Z328 71),(R Z5367 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1574,(R Z6256 u28 28),Z1574,Z1574⟩,⟨(R Z2660 u116 116),Z7508,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4350⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5508 u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u52 Z1821 52),Z6602,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2960 121),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z917,(R (R Z5679 u100 100) u127 127),Z917,Z917⟩,⟨Z2171,(R Z6800 u68 68),Z2171,Z2171⟩,Z3427,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5232 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1231 u72 72) u84 84),Z6038,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2407,Z7103,Z2407,Z2407⟩,Z3866⟩,⟨⟨(R u65 Z428 65),(R (R Z5390 u90 90) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1649 80),Z6400,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7591 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,(R Z4412 u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z6713 u68 68),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u121 Z3047 121),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u20 Z982 20),(R (R Z5706 u100 100) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2210,(R Z6823 u68 68),Z2210,Z2210⟩,Z3522,(R Z4921 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5317 u90 90),Z194,Z194⟩,⟨Z1375,Z6098,Z1375,Z1375⟩,⟨(R u104 Z2485 104),Z7204,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4010 u76 76)⟩,⟨⟨Z493,(R (R Z5408 u90 90) u117 117),Z493,Z493⟩,⟨Z1723,Z6460,Z1723,Z1723⟩,⟨Z2827,(R Z7735 u28 28),Z2827,Z2827⟩,(R Z4592 u109 109)⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),(R (R Z5561 u93 93) u109 109),(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,⟨(R u104 Z1965 104),(R Z6740 u68 68),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z1077,(R Z5794 u109 109),Z1077,Z1077⟩,⟨Z2239,(R Z6856 u68 68),Z2239,Z2239⟩,Z3642,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5018,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R Z5954 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,Z3725⟩,⟨⟨(R Z294 u72 72),(R Z5350 u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6194 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2611,Z7309,Z2611,Z2611⟩,(R Z4274 u90 90)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5451 u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1773,(R Z6544 u28 28),Z1773,Z1773⟩,(R u57 Z2947 57),(R Z4672 u127 127)⟩,⟨⟨(R u20 Z866 20),(R (R Z5649 u117 117) u127 127),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u121 Z2112 121),(R Z6768 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3378,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5207 u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,(R Z5998 u68 68),Z1177,Z1177⟩,⟨(R (R Z2316 u46 46) u61 61),Z7046,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R u7 Z337 7),(R Z5376 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1584,Z6272,Z1584,Z1584⟩,⟨(R Z2664 u116 116),Z7516,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4364⟩,⟨⟨(R u80 Z680 80),(R Z5514 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u52 Z1828 52),Z6628,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2964 121),(R Z4734 u76 76)⟩,⟨⟨Z961,(R Z5691 u100 100),Z961,Z961⟩,⟨Z2180,(R Z6807 u68 68),Z2180,Z2180⟩,Z3441,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5248 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1248 57),Z6054,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2427,(R Z7133 u28 28),Z2427,Z2427⟩,Z3881⟩,⟨⟨Z453,(R (R (R Z5396 u90 90) u109 109) u127 127),Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z6412 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7605,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z4448⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5534 u93 93) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1931,(R Z6719 u68 68),Z1931,Z1931⟩,(R u121 Z3060 121),(R Z4782 u76 76)⟩,⟨⟨Z1023,(R Z5717 u109 109),Z1023,Z1023⟩,⟨Z2219,(R Z6831 u68 68),Z2219,Z2219⟩,Z3568,Z4928⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5327 u90 90) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1389,Z6116,Z1389,Z1389⟩,⟨(R u104 (R u80 Z2495 80) 104),Z7216,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,(R Z4030 u76 76)⟩,⟨⟨Z514,(R (R Z5413 u90 90) u117 117),Z514,Z514⟩,⟨Z1735,Z6480,Z1735,Z1735⟩,⟨Z2840,(R Z7750 u28 28),Z2840,Z2840⟩,Z4603⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z5566 u93 93),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1975,(R Z6745 u68 68),Z1975,Z1975⟩,Z3319,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1103,(R Z5806 u127 127),Z1103,Z1103⟩,⟨Z2243,(R Z6862 u68 68),Z2243,Z2243⟩,Z3649,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5193 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R Z5962 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2264,Z6903,Z2264,Z2264⟩,Z3737⟩,⟨⟨(R u7 Z304 7),(R (R Z5356 u90 90) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6208,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u52 Z2620 52),Z7489,(R u52 Z2620 52),(R u52 Z2620 52)⟩,(R Z4295 u90 90)⟩,⟨⟨Z615,Z5457,Z615,Z615⟩,⟨Z1790,(R Z6560 u28 28),Z1790,Z1790⟩,(R u121 Z2952 121),Z4700⟩,⟨⟨Z897,(R (R Z5664 u100 100) u109 109),Z897,Z897⟩,⟨(R u121 Z2125 121),(R Z6773 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5221 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1195 20),(R Z6008 u68 68),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u126 Z2390 126),Z7084,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3825⟩,⟨⟨(R u1 Z392 1),(R Z5380 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6352,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u52 Z2672 52),Z7561,(R u52 Z2672 52),(R u52 Z2672 52)⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u80 Z693 80),(R Z5519 u93 93),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u52 Z1838 52),Z6650,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3019 57),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R Z968 u84 84),(R Z5696 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2187,(R Z6811 u68 68),Z2187,Z2187⟩,Z3447,(R (R Z4875 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5271,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,(R Z6064 u28 28),Z1341,Z1341⟩,⟨(R (R Z2452 u103 103) u127 127),Z7148,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3886⟩,⟨⟨Z462,(R Z5400 u90 90),Z462,Z462⟩,⟨(R u65 Z1694 65),Z6424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2809 126),Z7627,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5544 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1953 104),(R Z6725 u68 68),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨Z1044,(R Z5753 u109 109),Z1044,Z1044⟩,⟨Z2224,(R (R Z6841 u28 28) u68 68),Z2224,Z2224⟩,Z3579,(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5333 u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1427,(R Z6130 u28 28),Z1427,Z1427⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4060 u90 90)⟩,⟨⟨Z519,(R Z5422 u93 93),Z519,Z519⟩,⟨Z1746,Z6500,Z1746,Z1746⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7800,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4624 u109 109)⟩,⟨⟨(R u1 Z823 1),(R Z5570 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z6752 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3328,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z1118,(R Z5817 u109 109),Z1118,Z1118⟩,⟨Z2247,(R Z6868 u68 68),Z2247,Z2247⟩,Z3665,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5198 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z5976 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2274,Z6919,Z2274,Z2274⟩,Z3756⟩,⟨⟨(R u7 Z317 7),(R (R Z5360 u90 90) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1554,Z6240,Z1554,Z1554⟩,⟨Z2655,Z7494,Z2655,Z2655⟩,(R Z4308 u90 90)⟩,⟨⟨Z625,(R (R Z5487 u109 109) u127 127),Z625,Z625⟩,⟨(R (R Z1814 u100 100) u103 103),Z6580,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2956 121),(R Z4707 u127 127)⟩,⟨⟨(R Z913 u84 84),(R Z5670 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6795 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3413,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5227 u93 93) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1212,(R Z6028 u68 68),Z1212,Z1212⟩,⟨(R Z2396 u109 109),Z7091,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3859⟩,⟨⟨(R u65 Z421 65),(R Z5385 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1608 30),(R Z6364 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7584,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6672,Z1888,Z1888⟩,(R u57 Z3031 57),(R Z4745 u76 76)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5700 u100 100),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2196,(R Z6817 u68 68),Z2196,Z2196⟩,Z3503,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z159,Z5301,Z159,Z159⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7179,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z6446,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),Z7708,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4548⟩,⟨⟨(R u80 Z787 80),(R (R Z5555 u93 93) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1960,(R Z6735 u68 68),Z1960,Z1960⟩,(R u126 Z3197 126),(R (R (R Z4791 u76 76) u90 90) u109 109)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5772,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2233,(R Z6850 u68 68),Z2233,Z2233⟩,Z3613,(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨Z265,(R (R Z5337 u90 90) u93 93),Z265,Z265⟩,⟨(R (R Z1445 u76 76) u84 84),Z6148,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2556 u117 117),(R Z7249 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4192 u90 90)⟩,⟨⟨(R Z541 u76 76),(R Z5429 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1758,Z6512,Z1758,Z1758⟩,Z2878,(R Z4644 u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5580 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6756 u68 68),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,Z3352,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨(R Z1126 u94 94),(R Z5829 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2251,Z6885,Z2251,Z2251⟩,Z3675,(R Z4979 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5013 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R Z5852 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R Z6891 u28 28),Z2256,Z2256⟩,Z3715⟩,⟨⟨Z290,(R Z5346 u90 90),Z290,Z290⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6184,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2607 u116 116),Z7262,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4264 u90 90)⟩,⟨⟨Z550,Z5441,Z550,Z550⟩,⟨Z1763,(R Z6534 u28 28),Z1763,Z1763⟩,(R (R Z2926 u116 116) u128 128),Z4654⟩,⟨⟨(R u65 Z856 65),(R (R Z5597 u100 100) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R Z6765 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R (R Z4823 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5204 u90 90) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R (R Z5990 u28 28) u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2293 u76 76) u100 100),Z7039,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3762⟩,⟨⟨(R u71 Z330 71),(R (R Z5369 u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1577,Z6260,Z1577,Z1577⟩,⟨(R Z2661 u116 116),(R Z7512 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4352⟩,⟨⟨Z652,(R (R Z5509 u93 93) u100 100),Z652,Z652⟩,⟨Z1822,Z6604,Z1822,Z1822⟩,(R u121 Z2961 121),Z4724⟩,⟨⟨(R u20 Z926 20),(R (R Z5680 u100 100) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2173,(R Z6802 u68 68),Z2173,Z2173⟩,Z3428,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5233 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1232 u72 72),Z6040,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2413,Z7104,Z2413,Z2413⟩,Z3868⟩,⟨⟨Z436,(R (R Z5391 u90 90) u109 109),Z436,Z436⟩,⟨(R (R Z1654 u94 94) u128 128),Z6404,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7593 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z5529 u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6714 u68 68),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z3048 121),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R (R Z5707 u100 100) u127 127),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2212,(R Z6826 u68 68),Z2212,Z2212⟩,Z3524,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5321 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,Z6100,Z1376,Z1376⟩,⟨(R u80 Z2487 80),(R Z7205 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R Z4014 u76 76)⟩,⟨⟨Z496,(R Z5409 u90 90),Z496,Z496⟩,⟨Z1724,Z6464,Z1724,Z1724⟩,⟨Z2830,(R Z7738 u28 28),Z2830,Z2830⟩,Z4594⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R u104 Z1966 104),(R Z6741 u68 68),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3231,(R (R Z4796 u76 76) u90 90)⟩,⟨⟨Z1079,(R (R Z5795 u109 109) u127 127),Z1079,Z1079⟩,⟨Z2240,(R Z6857 u68 68),Z2240,Z2240⟩,Z3644,(R Z4949 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z5956 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2260,Z6897,Z2260,Z2260⟩,Z3729⟩,⟨⟨(R Z295 u72 72),(R (R Z5353 u90 90) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6196 u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2612 u116 116),Z7316,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4278 u90 90)⟩,⟨⟨Z599,(R (R Z5453 u100 100) u127 127),Z599,Z599⟩,⟨Z1787,(R Z6546 u28 28),Z1787,Z1787⟩,(R u121 Z2949 121),Z4688⟩,⟨⟨(R u20 Z875 20),(R Z5652 u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u121 Z2117 121),(R Z6770 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5208 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z6000 u68 68),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7049,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3803⟩,⟨⟨(R u7 Z340 7),(R Z5377 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1585,Z6280,Z1585,Z1585⟩,⟨Z2665,Z7518,Z2665,Z2665⟩,(R Z4372 u93 93)⟩,⟨⟨Z683,(R Z5515 u93 93),Z683,Z683⟩,⟨(R u52 Z1832 52),Z6632,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R Z5692 u100 100) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2183,(R (R Z6808 u28 28) u68 68),Z2183,Z2183⟩,Z3443,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5252 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z6056,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z7134 u28 28),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3882⟩,⟨⟨Z456,(R Z5397 u90 90),Z456,Z456⟩,⟨(R u1 Z1672 1),Z6416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7612,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z4452⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5536 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6720 u68 68),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3071,(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z1032,Z5720,Z1032,Z1032⟩,⟨Z2220,(R Z6832 u68 68),Z2220,Z2220⟩,Z3569,Z4931⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1390,Z6120,Z1390,Z1390⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z7217 u28 28),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z515,(R (R (R Z5414 u90 90) u117 117) u127 127),Z515,Z515⟩,⟨Z1736,Z6484,Z1736,Z1736⟩,⟨Z2850,(R Z7751 u28 28),Z2850,Z2850⟩,Z4614⟩,⟨⟨Z811,(R Z5567 u93 93),Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z6748 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322,(R Z4803 u76 76)⟩,⟨⟨Z1105,(R Z5810 u127 127),Z1105,Z1105⟩,⟨Z2244,(R Z6863 u68 68),Z2244,Z2244⟩,Z3651,(R (R Z4967 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5194 u90 90) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),(R Z5964 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2266,Z6905,Z2266,Z2266⟩,Z3738⟩,⟨⟨(R u7 Z305 7),(R (R Z5357 u90 90) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6212,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u52 Z2623 52),Z7490,(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z620,(R Z5463 u127 127),Z620,Z620⟩,⟨Z1791,(R Z6568 u28 28),Z1791,Z1791⟩,(R u121 Z2953 121),Z4702⟩,⟨⟨Z909,(R Z5665 u100 100),Z909,Z909⟩,⟨Z2136,(R Z6776 u68 68),Z2136,Z2136⟩,Z3388,(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5223 u93 93) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z6014 u68 68),Z1197,Z1197⟩,⟨(R u126 Z2391 126),(R Z7085 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3830⟩,⟨⟨(R u1 Z398 1),(R (R Z5382 u90 90) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u127 127),Z6356,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z7568 u28 28),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z696,(R (R Z5520 u93 93) u127 127),Z696,Z696⟩,⟨Z1871,Z6652,Z1871,Z1871⟩,(R u57 Z3022 57),(R Z4741 u76 76)⟩,⟨⟨Z969,(R (R Z5697 u100 100) u127 127),Z969,Z969⟩,⟨Z2188,(R Z6812 u68 68),Z2188,Z2188⟩,Z3449,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5275,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,Z6066,Z1358,Z1358⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7154,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,(R Z3974 u76 76)⟩,⟨⟨Z473,(R Z5401 u90 90),Z473,Z473⟩,⟨(R u65 Z1695 65),Z6428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2812 126),Z7637,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4496 u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R Z5547 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1954 104),(R Z6728 u68 68),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z1046,Z5754,Z1046,Z1046⟩,⟨Z2225,(R (R Z6842 u28 28) u68 68),Z2225,Z2225⟩,Z3608,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5334 u90 90) u93 93),Z247,Z247⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6136,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z7241,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4068 u93 93)⟩,⟨⟨Z535,(R (R Z5423 u93 93) u109 109),Z535,Z535⟩,⟨Z1755,Z6504,Z1755,Z1755⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z7822,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4630 u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z5571 u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z6753 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3333,(R (R Z4815 u76 76) u93 93)⟩,⟨⟨Z1121,(R Z5821 u109 109),Z1121,Z1121⟩,⟨Z2248,(R Z6871 u68 68),Z2248,Z2248⟩,Z3666,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5199 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R Z5980 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2280,Z6948,Z2280,Z2280⟩,Z3757⟩,⟨⟨(R u71 Z324 71),(R (R Z5361 u90 90) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1557,Z6244,Z1557,Z1557⟩,⟨Z2656,Z7497,Z2656,Z2656⟩,(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z5502 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6588,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u121 Z2957 121),(R Z4708 u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5672 u100 100) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6796 u28 28) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3422,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5228 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1217,Z6030,Z1217,Z1217⟩,⟨Z2401,Z7092,Z2401,Z2401⟩,Z3860⟩,⟨⟨(R u65 Z422 65),(R (R Z5386 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z6368,Z1637,Z1637⟩,⟨(R u52 Z2678 52),(R Z7588 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z5525 u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z6692,Z1893,Z1893⟩,(R u57 Z3032 57),(R Z4746 u76 76)⟩,⟨⟨(R u20 Z976 20),(R (R Z5701 u100 100) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2198,(R Z6818 u68 68),Z2198,Z2198⟩,Z3505,(R (R Z4888 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5302 u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1370,Z6080,Z1370,Z1370⟩,⟨(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),Z7185,(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5405 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z6448,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2818 126),Z7714,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4554⟩,⟨⟨(R u80 Z788 80),(R (R Z5558 u93 93) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u104 Z1961 104),(R Z6737 u68 68),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u126 Z3198 126),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5777,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2236,(R Z6852 u68 68),Z2236,Z2236⟩,Z3620,(R Z4945 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5338 u90 90) u93 93),Z267,Z267⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6160,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2560,(R Z7251 u28 28),Z2560,Z2560⟩,(R Z4200 u93 93)⟩,⟨⟨(R Z543 u76 76),(R (R Z5430 u93 93) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1759 u100 100),Z6518,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u52 Z2885 52),(R (R Z4645 u109 109) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z6757 u68 68),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,Z3353,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5831 u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,Z6887,Z2252,Z2252⟩,Z3707,Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5015,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z5855,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,Z6892,Z2257,Z2257⟩,Z3716⟩,⟨⟨Z292,(R (R Z5348 u90 90) u117 117),Z292,Z292⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6188,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2608 u116 116),Z7287,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z555,(R (R Z5446 u100 100) u109 109),Z555,Z555⟩,⟨(R Z1764 u100 100),(R Z6536 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2945 57),Z4666⟩,⟨⟨Z859,(R Z5621 u117 117),Z859,Z859⟩,⟨(R u57 Z2089 57),(R Z6766 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R (R Z4824 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5205 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5992 u28 28) u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7040,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3763⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z5374 u90 90) u109 109),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1578,Z6264,Z1578,Z1578⟩,⟨(R Z2662 u116 116),Z7513,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4356 u117 117)⟩,⟨⟨Z657,(R Z5512 u93 93),Z657,Z657⟩,⟨(R u52 Z1826 52),Z6608,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z2962 121),(R Z4728 u127 127)⟩,⟨⟨Z943,(R (R (R Z5683 u100 100) u109 109) u117 117),Z943,Z943⟩,⟨Z2175,(R Z6803 u68 68),Z2175,Z2175⟩,Z3430,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5234 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1233 u72 72) u84 84),Z6048,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2423,Z7107,Z2423,Z2423⟩,Z3875⟩,⟨⟨Z440,(R (R (R Z5393 u90 90) u109 109) u117 117),Z440,Z440⟩,⟨Z1659,Z6408,Z1659,Z1659⟩,⟨(R u52 Z2683 52),(R Z7594 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5530 u93 93) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z6715 u68 68),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R u121 Z3058 121),(R Z4774 u76 76)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5715,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2216,(R (R Z6829 u28 28) u68 68),Z2216,Z2216⟩,Z3550,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5323 u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1378,Z6104,Z1378,Z1378⟩,⟨(R u104 (R u80 Z2489 80) 104),Z7211,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨Z499,(R Z5410 u90 90),Z499,Z499⟩,⟨Z1726,Z6468,Z1726,Z1726⟩,⟨Z2836,(R Z7740 u28 28),Z2836,Z2836⟩,Z4596⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R (R Z5564 u93 93) u109 109),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1968,(R Z6742 u68 68),Z1968,Z1968⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1082,Z5796,Z1082,Z1082⟩,⟨Z2241,(R Z6859 u68 68),Z2241,Z2241⟩,Z3645,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5021 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1145 7),(R Z5958 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2261,Z6898,Z2261,Z2261⟩,Z3733⟩,⟨⟨(R Z296 u72 72),(R (R Z5354 u90 90) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6200,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z606,Z5454,Z606,Z606⟩,⟨Z1788,(R Z6548 u28 28),Z1788,Z1788⟩,(R u121 Z2950 121),(R Z4692 u127 127)⟩,⟨⟨(R u20 Z877 20),(R Z5661 u100 100),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u121 Z2119 121),(R Z6771 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R (R Z4840 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1193 20),(R Z6002 u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u126 Z2386 126),Z7082,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3823⟩,⟨⟨Z387,(R (R Z5378 u90 90) u117 117),Z387,Z387⟩,⟨(R (R Z1601 u93 93) u127 127),Z6284,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u52 Z2668 52),Z7535,(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u80 Z689 80),(R (R Z5517 u93 93) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1833,Z6638,Z1833,Z1833⟩,(R u126 (R u121 Z2996 121) 126),(R Z4736 u76 76)⟩,⟨⟨(R Z966 u84 84),(R Z5693 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2185,(R Z6809 u68 68),Z2185,Z2185⟩,Z3445,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5253 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z6060,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u103 103) u109 109),Z7141,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3883⟩,⟨⟨Z459,(R Z5398 u90 90),Z459,Z459⟩,⟨(R u65 Z1689 65),Z6420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7614,Z2735,Z2735⟩,Z4464⟩,⟨⟨(R u71 Z742 71),(R Z5539 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1951 104),(R Z6722 u68 68),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨Z1038,(R Z5725 u109 109),Z1038,Z1038⟩,⟨Z2222,(R Z6835 u68 68),Z2222,Z2222⟩,Z3570,Z4934⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5330 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1391,Z6124,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7223,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z517,(R (R Z5416 u90 90) u127 127),Z517,Z517⟩,⟨Z1743,Z6492,Z1743,Z1743⟩,⟨Z2851,(R Z7763 u28 28),Z2851,Z2851⟩,Z4616⟩,⟨⟨(R u1 Z814 1),(R (R Z5568 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z6750 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325,(R Z4806 u76 76)⟩,⟨⟨Z1108,(R (R Z5813 u117 117) u127 127),Z1108,Z1108⟩,⟨Z2245,(R Z6865 u68 68),Z2245,Z2245⟩,Z3661,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5195 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),(R Z5968 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2269,Z6906,Z2269,Z2269⟩,Z3753⟩,⟨⟨(R u7 Z306 7),(R (R Z5358 u90 90) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6224,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2632,(R Z7491 u28 28),Z2632,Z2632⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z621,Z5470,Z621,Z621⟩,⟨Z1805,Z6572,Z1805,Z1805⟩,(R u121 Z2954 121),Z4704⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5666 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2151,(R Z6793 u68 68),Z2151,Z2151⟩,Z3390,(R (R Z4847 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5224 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1199 20),(R Z6016 u68 68),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u126 Z2393 126),Z7087,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3854⟩,⟨⟨(R u65 Z415 65),(R Z5383 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6360,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u52 Z2674 52),(R Z7578 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4400 u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5522 u93 93) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1876,Z6660,Z1876,Z1876⟩,(R u57 Z3029 57),(R Z4742 u76 76)⟩,⟨⟨(R u20 Z971 20),(R (R Z5698 u100 100) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2189,(R Z6814 u68 68),Z2189,Z2189⟩,Z3500,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5280,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1363 u28 28),Z6068,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,Z7155,Z2454,Z2454⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z484,(R (R Z5402 u90 90) u127 127),Z484,Z484⟩,⟨(R u65 Z1698 65),Z6436,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2813 126),(R Z7643 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4504 u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z5551 u93 93) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,(R Z6731 u68 68),Z1957,Z1957⟩,(R Z3120 u128 128),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z1047,Z5756,Z1047,Z1047⟩,⟨Z2226,(R (R Z6844 u28 28) u68 68),Z2226,Z2226⟩,Z3610,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨Z261,(R (R Z5335 u90 90) u93 93),Z261,Z261⟩,⟨(R (R Z1442 u84 84) u90 90),Z6138,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z7244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4082⟩,⟨⟨Z538,(R Z5424 u93 93),Z538,Z538⟩,⟨Z1756,Z6506,Z1756,Z1756⟩,⟨(R (R Z2876 u103 103) u127 127),Z7827,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R Z4632 u109 109)⟩,⟨⟨(R u65 Z843 65),(R (R Z5577 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R Z1123 u94 94),(R (R Z5827 u109 109) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2249,(R Z6878 u68 68),Z2249,Z2249⟩,Z3668,(R Z4976 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5201 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z5984 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2289 u100 100),Z6955,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3758⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1560,Z6248,Z1560,Z1560⟩,⟨Z2658,Z7501,Z2658,Z2658⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5505 u117 117) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1817 u103 103),Z6592,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2958 121),(R Z4712 u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z5673 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6797 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3424,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5229 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1223,Z6032,Z1223,Z1223⟩,⟨Z2402,Z7096,Z2402,Z2402⟩,Z3861⟩,⟨⟨(R u65 Z424 65),(R Z5387 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1638 80),Z6380,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z7589 u28 28),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5526 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,(R u57 Z3034 57),(R Z4748 u76 76)⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2207,(R Z6820 u68 68),Z2207,Z2207⟩,Z3506,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5313 u90 90) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1372,Z6090,Z1372,Z1372⟩,⟨(R u104 Z2482 104),Z7202,(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z491 u90 90),(R Z5406 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),Z6452,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z7715,Z2825,Z2825⟩,Z4562⟩,⟨⟨(R u80 Z794 80),(R (R Z5559 u93 93) u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u104 Z1962 104),(R (R Z6738 u28 28) u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 Z3204 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5790 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2237,(R Z6853 u68 68),Z2237,Z2237⟩,Z3632,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z268,(R (R Z5340 u90 90) u100 100),Z268,Z268⟩,⟨(R u30 Z1450 30),Z6168,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7253 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z544 u76 76),(R Z5431 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1760 u100 100),Z6520,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u104 Z2907 104),(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z5585 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R Z6758 u68 68),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,Z3355,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5834 u109 109) u117 117) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,Z6888,Z2253,Z2253⟩,Z3708,(R Z4992 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5016,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),Z5860,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2258,Z6894,Z2258,Z2258⟩,Z3719⟩,⟨⟨Z293,(R Z5349 u90 90),Z293,Z293⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6192,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2610 u116 116),Z7308,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4272 u90 90)⟩,⟨⟨Z561,(R Z5447 u100 100),Z561,Z561⟩,⟨Z1765,(R Z6538 u28 28),Z1765,Z1765⟩,(R u57 Z2946 57),Z4668⟩,⟨⟨Z864,(R (R Z5631 u109 109) u127 127),Z864,Z864⟩,⟨(R u57 Z2095 57),(R Z6767 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5206 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R Z5996 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,Z7044,Z2310,Z2310⟩,Z3780⟩,⟨⟨(R u7 Z335 7),(R Z5375 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1579,Z6268,Z1579,Z1579⟩,⟨(R Z2663 u116 116),Z7515,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4360⟩,⟨⟨(R u80 Z679 80),(R (R Z5513 u93 93) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1827,Z6620,Z1827,Z1827⟩,(R u121 Z2963 121),(R Z4732 u127 127)⟩,⟨⟨Z958,(R (R (R Z5686 u100 100) u109 109) u127 127),Z958,Z958⟩,⟨Z2177,(R Z6806 u68 68),Z2177,Z2177⟩,Z3434,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5241,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z6052,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2425,Z7124,Z2425,Z2425⟩,Z3880⟩,⟨⟨Z452,(R (R Z5395 u90 90) u109 109),Z452,Z452⟩,⟨(R u1 Z1663 1),(R Z6410 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7596 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1924,(R Z6717 u68 68),Z1924,Z1924⟩,(R u121 Z3059 121),(R Z4778 u76 76)⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5716 u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2217,(R Z6830 u68 68),Z2217,Z2217⟩,Z3564,Z4927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5324 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,Z6108,Z1384,Z1384⟩,⟨(R u104 Z2491 104),Z7212,(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R Z4022 u76 76)⟩,⟨⟨Z503,(R (R Z5412 u90 90) u117 117),Z503,Z503⟩,⟨Z1729,Z6472,Z1729,Z1729⟩,⟨Z2839,(R Z7741 u28 28),Z2839,Z2839⟩,Z4602⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,⟨Z1969,(R Z6744 u68 68),Z1969,Z1969⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4798 u76 76) u90 90) u127 127)⟩,⟨⟨Z1088,Z5800,Z1088,Z1088⟩,⟨Z2242,(R Z6860 u68 68),Z2242,Z2242⟩,Z3647,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R Z5960 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2262,Z6900,Z2262,Z2262⟩,Z3735⟩,⟨⟨(R Z297 u72 72),(R (R (R Z5355 u90 90) u100 100) u109 109),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6204,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u52 Z2619 52),Z7367,(R u52 Z2619 52),(R u52 Z2619 52)⟩,(R Z4292 u90 90)⟩,⟨⟨Z609,(R Z5456 u109 109),Z609,Z609⟩,⟨Z1789,(R Z6554 u28 28),Z1789,Z1789⟩,(R u121 Z2951 121),(R Z4696 u117 117)⟩,⟨⟨(R u20 Z879 20),(R Z5663 u100 100),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u121 Z2123 121),(R Z6772 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385,(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5216,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1194 20),(R Z6004 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u126 Z2388 126),Z7083,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3824⟩,⟨⟨(R u1 Z389 1),(R Z5379 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6292,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z7548,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u80 Z691 80),(R Z5518 u93 93),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u52 Z1834 52),Z6644,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z967 u84 84),(R Z5695 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2186,(R Z6810 u68 68),Z2186,Z2186⟩,Z3446,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5255 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6062 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7145,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3885⟩,⟨⟨Z461,(R (R Z5399 u90 90) u117 117),Z461,Z461⟩,⟨(R u65 Z1692 65),Z6422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7622,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5542 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1952 104),(R Z6724 u68 68),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3107,(R (R Z4786 u76 76) u90 90)⟩,⟨⟨Z1041,Z5741,Z1041,Z1041⟩,⟨Z2223,(R (R Z6840 u28 28) u68 68),Z2223,Z2223⟩,Z3575,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1393,Z6128,Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z7224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4058 u90 90)⟩,⟨⟨Z518,(R (R Z5419 u93 93) u100 100),Z518,Z518⟩,⟨Z1744,(R Z6496 u28 28),Z1744,Z1744⟩,⟨Z2858,Z7799,Z2858,Z2858⟩,(R Z4620 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5569 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z6751 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z1114,(R Z5816 u127 127),Z1114,Z1114⟩,⟨Z2246,(R Z6866 u68 68),Z2246,Z2246⟩,Z3663,(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5196 u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R Z5974 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2271,Z6918,Z2271,Z2271⟩,Z3754⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1553,Z6232,Z1553,Z1553⟩,⟨Z2651,Z7492,Z2651,Z2651⟩,(R Z4304 u90 90)⟩,⟨⟨Z623,(R Z5482 u109 109),Z623,Z623⟩,⟨(R (R Z1813 u100 100) u103 103),Z6576,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2955 121),(R Z4706 u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5669 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6794 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3412,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5225 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,(R Z6020 u68 68),Z1206,Z1206⟩,⟨(R u126 Z2394 126),Z7088,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3858⟩,⟨⟨(R u65 Z418 65),(R Z5384 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z6362 u28 28),Z1606,Z1606⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7581,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,(R Z4402 u93 93)⟩,⟨⟨Z705,(R (R Z5523 u93 93) u100 100),Z705,Z705⟩,⟨Z1879,Z6664,Z1879,Z1879⟩,(R u57 Z3030 57),(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u20 Z973 20),(R Z5699 u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2194,(R Z6815 u68 68),Z2194,Z2194⟩,Z3501,(R (R (R Z4882 u76 76) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5287 u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1364 u28 28),Z6076,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7167,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5403 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),Z6440,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2815 126),Z7705,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4508 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5554 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1959,(R Z6734 u68 68),Z1959,Z1959⟩,(R (R Z3123 u116 116) u128 128),(R (R Z4790 u76 76) u90 90)⟩,⟨⟨Z1049,Z5759,Z1049,Z1049⟩,⟨Z2228,(R (R Z6845 u28 28) u68 68),Z2228,Z2228⟩,Z3611,(R Z4943 u90 90)⟩⟩,⟨⟨⟨Z262,(R (R (R Z5336 u90 90) u93 93) u117 117),Z262,Z262⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6142,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z7245,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4116⟩,⟨⟨(R Z540 u76 76),(R (R Z5427 u93 93) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1757,Z6508,Z1757,Z1757⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5579 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z2070 104),(R Z6755 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3351,(R (R Z4817 u76 76) u93 93)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5828 u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2250,Z6884,Z2250,Z2250⟩,Z3670,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5202 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z5986 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6961 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3759⟩,⟨⟨(R u71 Z327 71),(R (R Z5365 u90 90) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1566,Z6252,Z1566,Z1566⟩,⟨Z2659,Z7503,Z2659,Z2659⟩,Z4334⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5507 u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1820,Z6600,Z1820,Z1820⟩,(R u121 Z2959 121),(R Z4716 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5678 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2164,(R Z6799 u68 68),Z2164,Z2164⟩,Z3425,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5231 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6036,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2404,(R Z7097 u28 28),Z2404,Z2404⟩,Z3863⟩,⟨⟨(R u65 Z427 65),(R (R Z5389 u90 90) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u80 Z1640 80),Z6392,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2680 52),(R Z7590 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5527 u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6708,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u121 Z3046 121),(R Z4749 u76 76)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R Z5705 u100 100),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2209,(R Z6822 u68 68),Z2209,Z2209⟩,Z3519,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5315 u90 90) u100 100),Z163,Z163⟩,⟨Z1373,Z6092,Z1373,Z1373⟩,⟨(R u80 Z2484 80),Z7203,(R u80 Z2484 80),(R u80 Z2484 80)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5407 u90 90) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1712,(R Z6456 u28 28),Z1712,Z1712⟩,⟨Z2826,Z7727,Z2826,Z2826⟩,Z4584⟩,⟨⟨(R u80 Z800 80),(R (R Z5560 u93 93) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u104 Z1963 104),(R Z6739 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3207 126),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨Z1076,(R (R Z5792 u109 109) u117 117),Z1076,Z1076⟩,⟨Z2238,(R Z6855 u68 68),Z2238,Z2238⟩,Z3633,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R Z5344 u90 90) u109 109),Z269,Z269⟩,⟨(R u30 Z1455 30),Z6172,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2596,(R Z7254 u28 28),Z2596,Z2596⟩,(R Z4256 u90 90)⟩,⟨⟨Z545,(R Z5435 u109 109),Z545,Z545⟩,⟨(R Z1761 u100 100),Z6524,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u104 Z2914 104),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5586 u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z6760 u68 68),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,Z3359,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨Z1129,(R (R Z5837 u109 109) u127 127),Z1129,Z1129⟩,⟨Z2254,Z6889,Z2254,Z2254⟩,Z3710,(R Z4997 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21626 ok21626)
