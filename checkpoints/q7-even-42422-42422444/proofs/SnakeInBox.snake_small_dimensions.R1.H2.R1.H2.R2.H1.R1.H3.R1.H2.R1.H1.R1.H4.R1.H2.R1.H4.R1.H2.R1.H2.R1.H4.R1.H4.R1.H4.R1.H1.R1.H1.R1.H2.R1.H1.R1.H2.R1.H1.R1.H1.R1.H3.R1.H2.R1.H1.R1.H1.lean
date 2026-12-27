import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740903416971292) (lf 57349) (lf 57349)) (node (lf 1315106069256880132) (lf 1026906483659063324) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113263322349706) (lf 1117010363385823316) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 6272586616372495335436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900799099506311300) (lf 100064618512438) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 1130496974353940492) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 999881586957139990) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 900805692213133336) (lf 1187981) (lf 1187981)) (node (lf 16711688377) (lf 918828889097732140) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1130511270018580522) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 1044942878038360132) (lf 3326247) (lf 3326247))) (node (node (lf 85772310036618) (lf 1117004865827602456) (lf 85772310036618) (lf 85772310036618)) (node (lf 97926090784102505085681668) (lf 112156226453562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070777794724) (lf 7010438362724686807048) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391845))) (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 117655261102166) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1071950179198124044) (lf 2023635) (lf 2023635))) (node (node (lf 81000833945388945089052676) (lf 918839882200645643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333661712) (lf 917588) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376054807) (lf 1130517865612050452) (lf 6376054807) (lf 6376054807)) (node (lf 3350935) (lf 7453367395972985421850) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 868376) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 94565517049900) (lf 4362575901) (lf 4362575901)) (node (lf 6376087583) (lf 138004682637360) (lf 6376087583) (lf 6376087583)) (node (lf 3473723) (lf 8560226103384309628990) (lf 3473723) (lf 3473723))) (node (node (lf 121506572181645) (lf 136347495645208) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630151028807) (lf 1008911876090396736) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 792708305905909768) (lf 1908841) (lf 1908841)) (lf 3441009))) (node (node (node (lf 4630585349) (lf 15301959780) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 12885426234) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 126451354255462) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 7453178241490100633620) (lf 974951) (lf 974951))) (node (node (lf 647185) (lf 123154631229524) (lf 647185) (lf 647185)) (node (lf 12013838485) (lf 15033253984) (lf 12013838485) (lf 12013838485)) (node (lf 5839167513) (lf 1130496975293464602) (lf 5839167513) (lf 5839167513)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 963870381587218456) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935485086) (lf 7896071254737473241142) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321425) (lf 138001863196740) (lf 15101321425) (lf 15101321425)) (lf 3211591)) (node (node (lf 12819095703) (lf 774704901707366428) (lf 12819095703) (lf 12819095703)) (node (lf 4899528713) (lf 9150593976835685220424) (lf 4899528713) (lf 4899528713)) (node (lf 136355080093924) (lf 7674728314962298044424) (lf 136355080093924) (lf 136355080093924)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 94567328596012) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 12885639232) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1130500272620437512) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303956185273) (lf 738672806958759958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695883) (lf 123152416636939) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 864785690750566444) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120770585) (lf 1130525563267301412) (lf 8120770585) (lf 8120770585)) (node (lf 3326231) (lf 1071961176327831594) (lf 3326231) (lf 3326231))) (node (node (lf 1677910025) (lf 963875879145439256) (lf 1677910025) (lf 1677910025)) (node (lf 1153027620231119024) (lf 1026920777310224438) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731139018789) (lf 5460866824533992112136) (lf 57731139018789) (lf 57731139018789)) (lf 3424597)) (node (node (lf 2617548835) (lf 7527172387765978988572) (lf 2617548835) (lf 2617548835)) (node (lf 127557309112516) (lf 1035940071327088716) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742765) (lf 828743704692031500) (lf 7315742765) (lf 7315742765)) (lf 100064618266648)))) (node (node (node (node (lf 548869) (lf 1026906483658555403) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 1008892085552283676) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 7516930132) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312604388730732592) (lf 7453178237092054122508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1138699) (lf 100064887128118) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 123158993305676) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 25636552766) (lf 6272640667264605274138) (lf 25636552766) (lf 25636552766))) (node (node (lf 11879456905) (lf 11543085080) (lf 11879456905) (lf 11879456905)) (node (lf 34638576115755) (lf 94565114216492) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 1130525563669954602) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 127555697705030) (lf 3309867) (lf 3309867))) (node (node (lf 51129237069837) (lf 125351037141016) (lf 51129237069837) (lf 51129237069837)) (node (lf 112713432342723) (lf 7114227770) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 8191029983444245594120) (lf 65427854647335) (lf 65427854647335)) (lf 3359079))) (node (node (node (lf 1597575) (lf 13422911560) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 12214288438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 123152416637018) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 1044936278015803404) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 963875879145439243) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 125358687682646) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 1130494776001740822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 8560054952304818077732) (lf 3383707) (lf 3383707))) (node (node (lf 12013723795) (lf 900814488306286616) (lf 12013723795) (lf 12013723795)) (node (lf 4362592315) (lf 900819985864540214) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926440472734) (lf 138002266783818) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3350935) (lf 1044942872669372484) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 9150548936441364922432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 882806691161735176) (lf 66528037642343) (lf 66528037642343)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 1106026) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 14362001466) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 137998105485324) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 6494019607249497178132) (lf 7986798647) (lf 7986798647))) (node (node (lf 253959) (lf 9060614228) (lf 253959) (lf 253959)) (node (lf 101167016476820) (lf 15301738596) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120885321) (lf 1130511268944838682) (lf 8120885321) (lf 8120885321)) (node (lf 3260687) (lf 130854233096230) (lf 3260687) (lf 3260687))) (node (node (lf 84023517438318590189256710) (lf 100062672109592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702576) (lf 9150449851752004452406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942032) (lf 138002265882694) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342663)) (node (node (lf 15101075615) (lf 774704903854850076) (lf 15101075615) (lf 15101075615)) (node (lf 44535120437257) (lf 1035937872975020104) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 999873890375745544) (lf 136355080077512) (lf 136355080077512)) (lf 3506557))) (node (node (node (lf 319495) (lf 94567328809004) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 12885770304) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 137997836664840) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905708339384) (lf 8560081966206000955414) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1433759) (lf 125351439925259) (lf 1433759) (lf 1433759)) (node (lf 100617327796375) (lf 1008900880973905964) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 101166210785318) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293467) (lf 8191210149419573297200) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 1116998268757737496) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570601027) (lf 900825483422728250) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 6493884492663606050824) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359067)) (node (node (lf 11476967587) (lf 918820091528314908) (lf 11476967587) (lf 11476967587)) (node (lf 127557309112456) (lf 1008918474234003532) (lf 127557309112456) (lf 127557309112456)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645)) (lf 117656804573208)))) (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 105564659515436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1117015860944044116) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 117653516009483) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 13691125836) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1130485979774369812) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 7231889373497756303386) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 13422362648) (lf 14027202705) (lf 14027202705)) (node (lf 11584834534455804051482) (lf 94565516918828) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 138001058758704) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 130856783380574) (lf 3178801) (lf 3178801))) (node (node (lf 10478164998020038606860) (lf 136347495596056) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571875973) (lf 126450683035706) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777063) (lf 7453178234893030866952) (lf 131407277777063) (lf 131407277777063)) (lf 3391851))) (node (node (node (lf 1335443) (lf 688139) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 117659958689846) (lf 58827026571307) (lf 58827026571307)) (node (lf 121509793800333) (lf 136347495776346) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126035161941164210) (lf 936825693676290060) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552966797) (lf 105560230330379) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 15033172058) (lf 3959873587) (lf 3959873587)) (node (lf 122060220809366) (lf 1130507970141470742) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260681) (lf 8560145024297365651492) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 94565113888792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341807) (lf 100061598400566) (lf 4228341807) (lf 4228341807)) (node (lf 122609909481630) (lf 1130511271360757822) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473729) (lf 1044949469739221062) (lf 3473729) (lf 3473729))) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 963880277192114248) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 1044936277747367944) (lf 62129454227529) (lf 62129454227529)) (lf 3408249))) (node (node (node (lf 10000343173) (lf 1138800) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 15435874362) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966989007) (lf 16846274677) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 7674701299961603538964) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 1008923973335646294) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 136354877866086) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967253) (lf 1130525562596212762) (lf 8120967253) (lf 8120967253)) (node (lf 3195157) (lf 999890383050162214) (lf 3195157) (lf 3195157))) (node (node (lf 118209782210711) (lf 109955995090968) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926223011888) (lf 963870381587464246) (lf 175926223011888) (lf 175926223011888)) (node (lf 7181492323) (lf 1130517869235929162) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 15101075601) (lf 8412535038512355262492) (lf 15101075601) (lf 15101075601)) (node (lf 7047094345) (lf 963882476215369804) (lf 7047094345) (lf 7047094345)) (node (lf 1630362445917470762) (lf 8560226073697495678984) (lf 1630362445917470762) (lf 1630362445917470762)) (lf 3408255))) (node (node (node (lf 1368199) (lf 1008900880973791243) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 13422461000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 1130531058946473992) (lf 114912858317001) (lf 114912858317001)) (node (lf 892989) (lf 1044936278686892054) (lf 892989) (lf 892989))) (node (node (lf 1187857) (lf 1117018060974129252) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 864785692092792876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 137999849930790) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522845) (lf 936845484885590064) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 1008916274136809496) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235326147) (lf 1008911876090232890) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 7010429355525432049672) (lf 130307766132933) (lf 130307766132933)) (lf 3539291)) (node (node (lf 12013854883) (lf 918820093407363100) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1035940071998275660) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 1071938084570038284) (lf 15906676909) (lf 15906676909)) (lf 126452897726488)))) (node (node (node (node (lf 1106053) (lf 12214951990) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 117659287601196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827939109294114897932) (lf 126450951569492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 765688907164893196) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 7114014731) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 15033172052) (lf 62126769446957) (lf 62126769446957)) (node (lf 5704818709) (lf 138001058529300) (lf 5704818709) (lf 5704818709)) (node (lf 3187075) (lf 828759098794573850) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 737304) (lf 1812127763) (lf 1812127763)) (node (lf 4362575931) (lf 1026915280154820652) (lf 4362575931) (lf 4362575931)) (node (lf 6510338139) (lf 138000521019440) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 1071964476204941374) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 117655261069336) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 900825484228100160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071984270166999206) (lf 747672309632122888) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539307))) (node (node (node (lf 1089541) (lf 737291) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 126456051843126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 1035953266137808996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023543) (lf 6493929535256949604372) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 112156226453515) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 917594) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951382) (lf 1130525562327777302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))) (node (node (lf 83418980732527781374738436) (lf 864791188308672536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691372703) (lf 1116992771199549494) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 1130525565012131902) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)) (node (node (lf 1826975) (lf 10469851164) (lf 1826975) (lf 1826975)) (node (lf 5436416071) (lf 1117002666804412488) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 7674701293364533772296) (lf 136904835916005) (lf 136904835916005)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 819749693805658123) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 109964048269376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 1130488177992351752) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 999880487445512212) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 125351037190155) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 819749694074175532) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120868889) (lf 1130500274499485732) (lf 8120868889) (lf 8120868889)) (node (lf 3211543) (lf 101166478835754) (lf 3211543) (lf 3211543))) (node (node (lf 963870386419851398) (lf 7114014744) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17248559295) (lf 1116992771199762486) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 1130531063778312272) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 1008911880251736208) (lf 1026906483658801180) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 128107132035269) (lf 112157300260940) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613)) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 94565516541963) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 1130485979237498892) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056429) (lf 8191210135125922136086) (lf 2056429) (lf 2056429))) (node (node (lf 3288473609) (lf 10469212184) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 900814490588217388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 138004682555430) (lf 6510321755) (lf 6510321755)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 112155823800344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 109957203165242) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040516) (lf 8191020976244990836744) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3318163)) (node (node (lf 8338730055520019054755) (lf 1026906483659014172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 117653784674388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902830) (lf 6493929530858903093260) (lf 16040902830) (lf 16040902830)) (lf 136348502523928))))) (node (node (node (node (node (lf 90117) (lf 864776894657298443) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 85769021243420) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 123151745499220) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 828747003226963980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 900799099506311300) (lf 963870384875814966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702699) (lf 13690896460) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754267504860) (lf 1044917583901933590) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11879456909) (lf 85767544340504) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 918828889500385324) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321741) (lf 138000118366250) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 130855038550084) (lf 3162411) (lf 3162411))) (node (node (lf 86871821664394) (lf 117653516222488) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 112157702848570) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 7231799291609604079624) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 1138823) (lf 12885426187) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 11543593004) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 1117010363385856086) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 7010555458514021908492) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017446539126980612) (lf 105562176651328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 16643981396) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 1130525562193559572) (lf 5839052823) (lf 5839052823)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 917528) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 1116987273641803820) (lf 4094009373) (lf 4094009373)) (node (lf 105784551419033653416149022) (lf 104465953628222) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 1071984267414536254) (lf 3506491) (lf 3506491))) (node (node (lf 990878240020267148) (lf 1035951066443415576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 105560230494272) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 8191147077034557440008) (lf 62129454243941) (lf 62129454243941)) (lf 3457393))) (node (node (node (lf 1409392645) (lf 15436144742) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 13422362682) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465227) (lf 1117019159479058534) (lf 5436465227) (lf 5436465227)) (node (lf 974935) (lf 6272631656766815633428) (lf 974935) (lf 974935))) (node (node (lf 253963) (lf 125353654517844) (lf 253963) (lf 253963)) (node (lf 12416491669) (lf 15033303136) (lf 12416491669) (lf 12416491669)) (node (lf 6510272585) (lf 1130500273828397082) (lf 6510272585) (lf 6510272585)) (node (lf 3162383) (lf 936849888703545382) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 100061598367768) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 864791190053584950) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 1130517868833275972) (lf 17248821471) (lf 17248821471)) (lf 3227975)) (node (node (lf 14966579351) (lf 7084324429206577840156) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 8486529204579442917448) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 8191237149027105013768) (lf 128108541542600) (lf 128108541542600)) (lf 3416479))) (node (node (node (lf 1105927) (lf 864785690750451723) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 138001058430984) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754200477928) (lf 828753600967917590) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1302663) (lf 123154631311456) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 918828887084318764) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792315561036808216) (lf 138004682539044) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3162395) (lf 1044936280431722544) (lf 3162395) (lf 3162395))) (node (node (lf 1677893641) (lf 105559156588568) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 100062672404534) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 5682227753418909384712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 2885984291) (lf 900805693018800156) (lf 2885984291) (lf 2885984291)) (node (lf 114362699776136) (lf 112157300310092) (lf 114362699776136) (lf 114362699776136)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661)) (lf 109960223064088)))) (node (node (node (node (lf 155659) (lf 85769020735499) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 85769424027676) (lf 15369347237) (lf 15369347237)) (node (lf 51132458688581) (lf 136347495645268) (lf 51132458688581) (lf 51132458688581)) (node (lf 974965) (lf 1071941383104970764) (lf 974965) (lf 974965))) (node (node (lf 106507) (lf 100063074762763) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1130517865075179532) (lf 5839167571) (lf 5839167571)) (node (lf 210014640521278) (lf 828753601236353050) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 14026940553) (lf 12214255640) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 94565516869676) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 1130531061228175402) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 15973417030) (lf 3375405) (lf 3375405))) (node (node (lf 33537050976269) (lf 126450682986520) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571876035) (lf 7516880954) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238713586335814) (lf 8559964864919107715080) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3457383))) (node (node (node (lf 1204363) (lf 13691314252) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 105565330604086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 123152819290202) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7453340366678639755276) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 105559156588555) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 126458199326806) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609976631447) (lf 1130496975025029142) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 7010555471708161441828) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 94563637493784) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 918834384642457654) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 138002669437008) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375425) (lf 8560226106682844512324) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 100066027552796) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 1026926274868363328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 101164197134344) (lf 62129454243913) (lf 62129454243913)) (lf 3473779))) (node (node (node (lf 4630683653) (lf 868363) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 737338) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 137999045009434) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 7010555462912068419604) (lf 7986667575) (lf 7986667575))) (node (node (lf 385055) (lf 7516880907) (lf 385055) (lf 385055)) (node (lf 11946721428) (lf 136354743648356) (lf 11946721428) (lf 11946721428)) (node (lf 5839069209) (lf 137999044624410) (lf 5839069209) (lf 5839069209)) (node (lf 3293455) (lf 8560145025396877279270) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279848181766) (lf 100063074762776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 175926223028284) (lf 900819986669961270) (lf 175926223028284) (lf 175926223028284)) (node (lf 1859683) (lf 138002668585030) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 12953297041) (lf 9150359765465805717532) (lf 12953297041) (lf 12953297041)) (node (lf 7047028805) (lf 9150620998433449492552) (lf 7047028805) (lf 7047028805)) (node (lf 59930564976683) (lf 1044909887320539144) (lf 59930564976683) (lf 59930564976683)) (lf 3539325))) (node (node (node (lf 581639) (lf 963864887317676076) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 12885819456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 1130514566271811592) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140754200363192) (lf 855785094336987158) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1695903) (lf 125353654567012) (lf 1695903) (lf 1695903)) (node (lf 105015642742935) (lf 94565114003500) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 138001058676774) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375389) (lf 8560145030894435418160) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 109956800512024) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 105558753935418) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 7453115184498247565320) (lf 128108474425541) (lf 128108474425541)) (lf 3391835)) (node (node (lf 12013838499) (lf 918820091930968092) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613)) (lf 123154362794008)))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1035953265466703956) (lf 59928551661581) (lf 59928551661581)) (node (lf 974931) (lf 828755799320117260) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 9060433978) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 136353133035596) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 17248821441) (lf 7453250302382673575962) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 13690830872) (lf 1204243) (lf 1204243)) (node (lf 11584834534455803985946) (lf 1008900881645305900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123160135041180) (lf 855780694075883568) (lf 123160135041180) (lf 123160135041180)) (node (lf 3309873) (lf 130857454469224) (lf 3309873) (lf 3309873))) (node (node (lf 10537361557) (lf 1008923970718318616) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 7114276922) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 6272631650169745866760) (lf 135805726941351) (lf 135805726941351)) (lf 3441003))) (node (node (node (lf 1597587) (lf 14362402902) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 12214550582) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1035951066711900256) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 1044912086343794700) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 105560632983563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499315) (lf 15301640282) (lf 1499315) (lf 1499315)) (node (lf 1108007568553951382) (lf 137998776188950) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 1071961175925178404) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 94565516541976) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 1008906378532044854) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 138001460543550) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 130855843004486) (lf 3506497) (lf 3506497))) (node (node (lf 1302683) (lf 10469670940) (lf 1302683) (lf 1302683)) (node (lf 4899528773) (lf 109957203263560) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 130854232850440) (lf 66527500738633) (lf 66527500738633)) (lf 3424633))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 868410) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1130480481410842632) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 1071961174851436564) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187979) (lf 117656804786262) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 917610) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510256153) (lf 138004682457114) (lf 6510256153) (lf 6510256153)) (node (lf 3227925) (lf 1044926379994955814) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 5637619736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691389105) (lf 1008906378532257846) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 105563720745104) (lf 864776894657544220) (lf 105563720745104) (lf 105563720745104)) (node (lf 5436416009) (lf 112156226519116) (lf 5436416009) (lf 5436416009)) (node (lf 1630362445917274154) (lf 1071971069650927624) (lf 1630362445917274154) (lf 1630362445917274154)) (lf 3441023))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 117661166649416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573325) (lf 138004682309640) (lf 123709085573325) (lf 123709085573325)) (node (lf 761917) (lf 130854232965142) (lf 761917) (lf 761917))) (node (node (lf 1140957193) (lf 7517061131) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 9150449846254446313516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130514568285077542) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195173) (lf 999895880608301104) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 7231790284410349322248) (lf 130307766132901) (lf 130307766132901)) (lf 3211615)) (node (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 112157703094348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301)) (lf 9329000472)))) (node (node (node (node (lf 1138821) (lf 1105978) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 11543461932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 126451354222676) (lf 114912724082885) (lf 114912724082885)) (node (lf 13651122103079349665842) (lf 7453250294686092181516) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1155085) (lf 9329000506) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 15301640276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726246480931749908) (lf 1130507970007253012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3195139) (lf 909828290133966874) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 15033171992) (lf 3422773267) (lf 3422773267)) (node (lf 4094124077) (lf 1026915280557473836) (lf 4094124077) (lf 4094124077)) (node (lf 6510338135) (lf 1130514568956166192) (lf 6510338135) (lf 6510338135)) (node (lf 3522871) (lf 999903577189695550) (lf 3522871) (lf 3522871))) (node (node (lf 10537312397) (lf 1117010363385823256) (lf 10537312397) (lf 10537312397)) (node (lf 1026930679425286276) (lf 7896107289032050409536) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108013067185963174) (lf 6494019600652427411464) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3285391))) (node (node (node (lf 872488965) (lf 1138778) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 12214681654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 9150621013826612281444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 991351) (lf 828744804740546580) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 112157300195339) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 16643981402) (lf 12282388627) (lf 12282388627)) (node (lf 6510272597) (lf 138004682424342) (lf 6510272597) (lf 6510272597)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 10182981044251920580612) (lf 900819985864507416) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 864796144030826654) (lf 7379562420672666271798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212113) (lf 1130531062570352702) (lf 123710025212113) (lf 123710025212113)) (lf 3195205)) (node (node (lf 10671579287) (lf 10469900316) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 8265105225299742343240) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608659657) (lf 8560145008904202862600) (lf 128108608659657) (lf 128108608659657)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 819749699509993516) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 112163071557696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065200842) (lf 1130493675550572552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1693419988264583272) (lf 6272586621870053474326) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 7114276875) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 7084369473998944649260) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967241) (lf 1130507971080994852) (lf 8120967241) (lf 8120967241)) (node (lf 3227927) (lf 1044936280029069354) (lf 3227927) (lf 3227927))) (node (node (lf 7896026205551422750854) (lf 7516667928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526449) (lf 963870381855916086) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 138004682899536) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 123158188507280) (lf 1116978477548388380) (lf 123158188507280) (lf 123158188507280)) (node (lf 114912455598217) (lf 112157702914124) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194667) (lf 6124985642184786214924) (lf 7584194667) (lf 7584194667)) (lf 1105931))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 1130488178260787212) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056413) (lf 1071961174985654294) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 819740897712504856) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 900814490990870572) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1130500274902138922) (lf 6241869909) (lf 6241869909)) (node (lf 3227943) (lf 1044939579503476798) (lf 3227943) (lf 3227943))) (node (node (lf 87421711769747) (lf 963882476215304216) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 1026930672914726970) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040484) (lf 1071938084301602824) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408225)) (node (node (lf 1351717) (lf 85769021194268) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1008923970718318676) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 7231799293808627335180) (lf 131407076245678) (lf 131407076245678)) (lf 10470121500))))) (node (node (node (node (node (lf 155653) (lf 85767544340491) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 85769423896604) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 125351037190228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792527921232) (lf 7231817308207136849932) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 109960827576454) (lf 100061598367755) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702695) (lf 117661435084876) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1130507969470382092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986733119) (lf 130851950608406) (lf 7986733119) (lf 7986733119))) (node (node (lf 14026940557) (lf 85767946993688) (lf 14026940557) (lf 14026940557)) (node (lf 34638710399019) (lf 963864884029325356) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321693) (lf 1130514568553513002) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 114361557975110) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 6040485912) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 117653516222522) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 675614715594063880) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 11543642156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130305886871693) (lf 9150593984532266614870) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056419) (lf 8560081960708442816524) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 105558753935371) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 14362034262) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 138004682407956) (lf 52232641470535) (lf 52232641470535)) (node (lf 3482023) (lf 7010528450110397169700) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 16643981336) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1116987273641852972) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 138001461477438) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522875) (lf 936856480001867844) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 1117015860944044056) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 1116998268757901376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 8560081958509419560968) (lf 66527500755045) (lf 66527500755045)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 13690830906) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 136347495825514) (lf 5436465223) (lf 5436465223)) (node (lf 974903) (lf 6493992585651732906004) (lf 974903) (lf 974903))) (node (node (lf 385035) (lf 7114227723) (lf 385035) (lf 385035)) (node (lf 12349489316) (lf 136354475212896) (lf 12349489316) (lf 12349489316)) (node (lf 8120967255) (lf 138001058578458) (lf 8120967255) (lf 8120967255)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 1008906378532012056) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015575691422) (lf 8265006136212335362102) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305041) (lf 1130525565414785092) (lf 15101305041) (lf 15101305041)) (lf 3260743)) (node (node (lf 14966841503) (lf 7379472334386467536924) (lf 14966841503) (lf 14966841503)) (node (lf 5436416069) (lf 1026930673720262728) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425608) (lf 8560172030501967134728) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441021))) (node (node (node (lf 73735) (lf 918828891312324652) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 125357211287616) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 1130507969201946632) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153058410315186360) (lf 6494019608349008805910) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433735) (lf 123152819290123) (lf 1433735) (lf 1433735)) (node (lf 135802102669463) (lf 94563637608492) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900401952093700120) (lf 1130496976098770982) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3195163) (lf 7453340386469849055280) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 1008911876090232856) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 100063075057718) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 6051162634893771505672) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178841)) (node (node (lf 2886000675) (lf 900805693421453340) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 112157702963276) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637)) (lf 9060384792)))) (node (node (node (node (lf 286731) (lf 85769423388683) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1035951066443415636) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 7010501415318493364236) (lf 958563) (lf 958563))) (node (node (lf 221195) (lf 105557411708939) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 25636356158) (lf 828755800259641370) (lf 25636356158) (lf 25636356158))) (node (node (lf 1450129) (lf 475160) (lf 1450129) (lf 1450129)) (node (lf 32439015923739) (lf 1116987273641623596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 138004682588202) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 1044946176573243466) (lf 3391789) (lf 3391789))) (node (node (lf 51129237020685) (lf 7114227736) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840311491) (lf 117653784674362) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238713586335782) (lf 1071939183813246984) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342697))) (node (node (node (lf 1335435) (lf 13691347020) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 109963377180726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 126451354222682) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 8560145011103226118156) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 1008911876090232843) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 14362214486) (lf 105564995960976) (lf 105564995960976)) (node (lf 135804653068439) (lf 1130500273559961622) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 8560081973902582349860) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 963864884028997656) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 100061195747382) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 138003608961118) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408193) (lf 1044946171204288582) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 10469457948) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 105560633196608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 936849886690279432) (lf 66527500755017) (lf 66527500755017)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1138794) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 15033172026) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 16845283398) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 8560081965106489327636) (lf 16712130791) (lf 16712130791))) (node (node (lf 647199) (lf 136348502523988) (lf 647199) (lf 647199)) (node (lf 12349374612) (lf 15435907174) (lf 12349374612) (lf 12349374612)) (node (lf 8120885273) (lf 1130514567479771162) (lf 8120885273) (lf 8120885273)) (node (lf 3326223) (lf 1071961176059396134) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 1116992771199516696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 138003608223814) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 15100780689) (lf 819740897981153308) (lf 15100780689) (lf 15100780689)) (node (lf 4899512329) (lf 109958679838792) (lf 4899512329) (lf 4899512329)) (node (lf 58830516477995) (lf 130851011084296) (lf 58830516477995) (lf 58830516477995)) (lf 3359103))) (node (node (node (lf 1122439) (lf 94564040146955) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 136352327729216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298454544) (lf 1130517864806744072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958525) (lf 101165136658454) (lf 958525) (lf 958525))) (node (node (lf 1695919) (lf 125351842578443) (lf 1695919) (lf 1695919)) (node (lf 135801968320663) (lf 1116987273641410604) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391773) (lf 1071961176730484784) (lf 3391773) (lf 3391773))) (node (node (lf 50029859659795) (lf 963880277192015896) (lf 50029859659795) (lf 50029859659795)) (node (lf 13624713411) (lf 963875879145439290) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 6493920521460625080328) (lf 128108474425509) (lf 128108474425509)) (lf 3473755)) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1026932872340865100) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 8191020978444014092300) (lf 7315497005) (lf 7315497005)) (lf 123154631229464)))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 112161729380396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947084) (lf 125351842578516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974899) (lf 7010528436916257636364) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 6040272907) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 14362001492) (lf 16040583343) (lf 16040583343)) (node (lf 117661905731730) (lf 1130496974890811412) (lf 117661905731730) (lf 117661905731730)) (node (lf 141303889002688) (lf 7674611231267590848538) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675923) (lf 688152) (lf 1543675923) (lf 1543675923)) (node (lf 11584825526706189451290) (lf 1008900882047959084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 882809985267433534) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 1035945568885194776) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878649893058) (lf 7516930106) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108016365787996386) (lf 6493992579054663139336) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3457387))) (node (node (node (lf 1597603) (lf 14362435670) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132676) (lf 1035951067114553440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958565) (lf 8191264172823892541452) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466531) (lf 15435874394) (lf 1466531) (lf 1466531)) (node (lf 135254360342678) (lf 1130514567211335702) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326217) (lf 936838887815823396) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 1116987273641295896) (lf 46731190542357) (lf 46731190542357)) (node (lf 96111964126363120197550110) (lf 1035927976698921014) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690051153) (lf 1130514569895690302) (lf 53332690051153) (lf 53332690051153)) (node (lf 3522881) (lf 1044957166320730182) (lf 3522881) (lf 3522881))) (node (node (lf 1302679) (lf 10469720092) (lf 1302679) (lf 1302679)) (node (lf 57729259987013) (lf 1026930672914825288) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 7231979435594699227144) (lf 66528037642313) (lf 66528037642313)) (lf 3449251))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350181) (lf 917562) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 1130484879457419272) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 882786895523250196) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187975) (lf 1117010364392734806) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 16643981418) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120868937) (lf 1130494776941264932) (lf 8120868937) (lf 8120868937)) (node (lf 3326229) (lf 7010555475006696325162) (lf 3326229) (lf 3326229))) (node (node (lf 963857191810515078) (lf 117653516009496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 100062672355382) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 138004682850378) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 123155906789520) (lf 900805692213379100) (lf 123155906789520) (lf 123155906789520)) (node (lf 57729796874249) (lf 1008918473160163404) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355929156955920744490) (lf 5534689831825006821388) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3473791))) (node (node (node (lf 40133852209157) (lf 94565113888779) (lf 40133852209157) (lf 40133852209157)) (node (lf 1433647) (lf 13422510152) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 666609718516678668) (lf 123709085573321) (lf 123709085573321)) (node (lf 1711431637323710524) (lf 855766397270605846) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3288473613) (lf 9329049706) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 900814489111822380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1130517866820010022) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227941) (lf 104465953243198) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 109958679560216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1116998268757737530) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 666607516339306504) (lf 128108474179749) (lf 128108474179749)) (lf 3277151)) (node (node (lf 12013887651) (lf 85767947452444) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307430383788) (lf 6051207673089068548108) (lf 130307430383788) (lf 130307430383788)) (lf 9060614168)))) (node (node (node (node (lf 1204357) (lf 475147) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 123156845821996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 7517061204) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 8191120057635816423436) (lf 2056439) (lf 2056439))) (node (node (lf 42334217805837) (lf 7516667915) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 15435874388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 137998641971220) (lf 1761367) (lf 1761367)) (node (lf 3252619) (lf 1044936278955327514) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 15301640216) (lf 5570256915) (lf 5570256915)) (node (lf 4094124061) (lf 1035922479409578028) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 1130517867491098672) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 1044939574134489150) (lf 3359035) (lf 3359035))) (node (node (lf 14832345237) (lf 123151745499160) (lf 14832345237) (lf 14832345237)) (node (lf 1026932878448541828) (lf 918839883140268096) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365787996326) (lf 7010555456314998652936) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3375473))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 12214730806) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 125351842627684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 7010438369321756573716) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 112157702848523) (lf 139275) (lf 139275)) (node (lf 12416606373) (lf 125359358771296) (lf 12416606373) (lf 12416606373)) (node (lf 5839167561) (lf 1130493676758532122) (lf 5839167561) (lf 5839167561)) (node (lf 3260685) (lf 882806693175001126) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 918834384642424856) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550638) (lf 7527136373262611120182) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 130854635348030) (lf 15101321437) (lf 15101321437)) (lf 3342661)) (node (node (lf 12819095707) (lf 136349911810076) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 9150548940839411433544) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1071961174046130184) (lf 136904835915977) (lf 136904835915977)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 94561892663303) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 12885590080) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 6272631657866327261206) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302667) (lf 9329000538) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 7896026213243641315372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510157849) (lf 1130514568150859812) (lf 6510157849) (lf 6510157849)) (node (lf 3277079) (lf 130854233129002) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 900825483422728216) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559289) (lf 9150548930943806783542) (lf 17248559289) (lf 17248559289)) (node (lf 1035953273856082082) (lf 138004683014238) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342673)) (node (node (lf 123158188490896) (lf 7379562406379015110684) (lf 123158188490896) (lf 123158188490896)) (node (lf 128106595131529) (lf 1117004865827668044) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742821) (lf 6272559594774731063308) (lf 7315742821) (lf 7315742821)) (lf 1105944))) (node (node (node (lf 9740205143287027277830) (lf 100059450884107) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 13422641224) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322191048) (lf 1130493675819008012) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105581) (lf 882787995034877974) (lf 2105581) (lf 2105581))) (node (node (lf 5436219409) (lf 85765799510040) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 9150485875051465343020) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 138001058709546) (lf 6241869901) (lf 6241869901)) (node (lf 3260711) (lf 130854635896894) (lf 3260711) (lf 3260711))) (node (node (lf 711654513434574986) (lf 1035940071326973976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 109958679560250) (lf 55531042054213) (lf 55531042054213)) (node (lf 1044961022799544484) (lf 6493929528659879837704) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3514795)) (node (node (lf 1315075282931302404) (lf 85769423847452) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113263389532298) (lf 1035945568885194836) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040706222) (lf 675616914617319436) (lf 16040706222) (lf 16040706222)) (lf 774704907143184412))))) (node (node (node (node (node (lf 286725) (lf 85767946993675) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1116978477548650524) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140427) (lf 7114276948) (lf 51132727140427) (lf 51132727140427)) (node (lf 1657386792527921200) (lf 693631313126834188) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 109960827576452) (lf 100064886997046) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819243183) (lf 13690945612) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 137998105100300) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 25636552798) (lf 1071984264730181654) (lf 25636552798) (lf 25636552798))) (node (node (lf 1187977) (lf 1116978477548142616) (lf 1187977) (lf 1187977)) (node (lf 33539064422427) (lf 1008900880974118956) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 1130517867088445482) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 122058139484230) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 123151745450008) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115943860034904068) (lf 6040485946) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 56631493189671) (lf 7674521149379438624776) (lf 56631493189671) (lf 56631493189671)) (lf 3506533))) (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1035951066443415642) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 909828289194442764) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 963875882433953856) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 123159664394326) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 1130488178931875862) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 765702101304426532) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 819749693805658136) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 864791188308705334) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340878) (lf 16845832262) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277119) (lf 999906875724578884) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 7517061144) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 963875879414054976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 855785093397463048) (lf 57731273498697) (lf 57731273498697)) (lf 3539313))) (node (node (node (lf 4630618117) (lf 15436177510) (lf 4630618117) (lf 4630618117)) (node (lf 95668988559498) (lf 688186) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376005711) (lf 137997837049864) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679))) (node (node (lf 647179) (lf 9329000532) (lf 647179) (lf 647179)) (node (lf 12349489300) (lf 126459138850916) (lf 12349489300) (lf 12349489300)) (node (lf 6510272537) (lf 1130507970409906202) (lf 6510272537) (lf 6510272537)) (node (lf 3244303) (lf 1044936279760633894) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 1026920777309929496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 8486367065097252634678) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 138004682801220) (lf 17248821457) (lf 17248821457)) (lf 3293511)) (node (node (lf 15100797085) (lf 7527046286976412385308) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874309) (lf 9150611991234194735176) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 936823494653034504) (lf 136355080093896) (lf 136355080093896)) (lf 3473789))) (node (node (node (lf 188423) (lf 94567060373548) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 126456722931776) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 1130511267736879112) (lf 53331750363153) (lf 53331750363153)) (node (lf 140754200477880) (lf 7010555464011580047382) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695879) (lf 1117015862219309152) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 94564040261676) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449786056728) (lf 1130500274633703462) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3277083) (lf 7674701315354766327856) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 105560230330392) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 1008906379606097974) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 6272523563778688778248) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277145)) (node (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 127556839309448) (lf 1008918473831350348) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584194605) (lf 666609715362562060) (lf 7584194605) (lf 7584194605)) (lf 9328820248)))) (node (node (node (node (lf 548875) (lf 11543085063) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 11543199788) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162629) (lf 123152416637012) (lf 59928820162629) (lf 59928820162629)) (node (lf 958547) (lf 8560027917512914272268) (lf 958547) (lf 958547))) (node (node (lf 352267) (lf 112155286781963) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 13691076684) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 138004682342412) (lf 6107586579) (lf 6107586579)) (node (lf 17249018081) (lf 7010528444612839030810) (lf 17249018081) (lf 17249018081))) (node (node (lf 1712273) (lf 12885426200) (lf 1712273) (lf 1712273)) (node (lf 11584834534455804051498) (lf 94565114265644) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101304989) (lf 101166881873968) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 1044949475108126800) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606868) (lf 7516880920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125907840344261) (lf 125351037190202) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608643239) (lf 6272586614173472079880) (lf 128108608643239) (lf 128108608643239)) (lf 3359083))) (node (node (node (lf 1597579) (lf 1106004) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 12214501430) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7517061210) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 1071961174314565644) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 1026926274868150283) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 136353804124246) (lf 105564995944592) (lf 105564995944592)) (node (lf 135254830145746) (lf 138001058545686) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227913) (lf 855774093852000292) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 1008900880973791256) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 963870381587251254) (lf 4228341815) (lf 4228341815)) (node (lf 1008928926440472734) (lf 16846274744) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440961) (lf 999913472794427462) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 105563585773596) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 918844280784126024) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 999900281473581064) (lf 66528037642341) (lf 66528037642341)) (lf 3375481))) (node (node (node (lf 9463472261) (lf 1106032) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 15301640250) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 138002668888144) (lf 14027448523) (lf 14027448523)) (node (lf 16712130775) (lf 855785094202769428) (lf 16712130775) (lf 16712130775))) (node (node (lf 647215) (lf 136348770959444) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 15435956326) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 1130517866014703642) (lf 6510256201) (lf 6510256201)) (node (lf 3178773) (lf 936839987327451174) (lf 3178773) (lf 3178773))) (node (node (lf 118209782145171) (lf 105557411708952) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926223028272) (lf 918834385582129206) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 16846274630) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 15101075613) (lf 7084369465202851627036) (lf 15101075613) (lf 15101075613)) (node (lf 57729259970569) (lf 1117002666804641864) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630362445917470794) (lf 8191291192222633558024) (lf 1630362445917470794) (lf 1630362445917470794)) (lf 3383707))) (node (node (node (lf 1237127) (lf 94567328858156) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 112163608428616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461164236816) (lf 1130525561388253192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 893021) (lf 999900282413105174) (lf 893021) (lf 893021))) (node (node (lf 7600842271574581133446) (lf 125353654616164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 7379562415175108132908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 1130511269750145062) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3490077) (lf 882802288686039088) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 109957203165208) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 105559156588602) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 828743704423596040) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 11476983971) (lf 8412634117704157593628) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1026932872743518284) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941)) (lf 125353654517784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 11543412780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 1117018059967332436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 7231889365801174908940) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 9328869434) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 737364) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 1130500273425743892) (lf 6241820741) (lf 6241820741)) (node (lf 3162371) (lf 8191120065332397817882) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 14362001432) (lf 1812111379) (lf 1812111379)) (node (lf 11584834533905444192282) (lf 9150593961442522431532) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 1130511270421233712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 8560172060188781084734) (lf 3408183) (lf 3408183))) (node (node (lf 14832345243) (lf 117654858416152) (lf 14832345243) (lf 14832345243)) (node (lf 918844288368394372) (lf 7517061178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 828753600028393480) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539))) (node (node (node (lf 7158066364012550996100) (lf 737287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 125356540198966) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 123152819372128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958549) (lf 1071967771384430604) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 1008916276754251848) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 868442) (lf 1466515) (lf 1466515)) (node (lf 135254830145686) (lf 1130517865746268182) (lf 135254830145686) (lf 135254830145686)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))) (node (node (lf 10182728842672787832836) (lf 100059450884120) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115691372719) (lf 100062672142390) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338129) (lf 1130517868430622782) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 130857453813830) (lf 3547567) (lf 3547567))) (node (node (lf 1564831) (lf 123155772080156) (lf 1564831) (lf 1564831)) (node (lf 40136939708425) (lf 109958679658568) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 855758700689211400) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473785))) (node (node (node (lf 10000375941) (lf 16644137080) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 16643981370) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130485978969063432) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 936830091722801172) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302673) (lf 123151745499147) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 16643981424) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704851481) (lf 1130496975964553252) (lf 5704851481) (lf 5704851481)) (node (lf 3162391) (lf 8560081977201117233194) (lf 3162391) (lf 3162391))) (node (node (lf 963870385950048390) (lf 6040272920) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575601) (lf 100063075008566) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 1130525566220091472) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 123158188507292) (lf 85767544586268) (lf 123158188507292) (lf 123158188507292)) (node (lf 7047028745) (lf 1026932871938080844) (lf 7047028745) (lf 7047028745)) (node (lf 1630361895557480490) (lf 5682263784414951669772) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 94567328989228) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 1130484879725854732) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105595) (lf 7674701301061115166742) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 136348770959466) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 8412616112101741101100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1130525563401519142) (lf 1810525) (lf 1810525)) (node (lf 3162407) (lf 936853188446388286) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 1117002666804314136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 109956800512058) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 7674512142180183867400) (lf 130307497435301) (lf 130307497435301)) (lf 3293535)) (node (node (lf 15235113123) (lf 1008892084881096732) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 1117004865827897420) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040902862) (lf 6272568601973985820684) (lf 16040902862) (lf 16040902862)) (lf 7516389387)))) (node (node (node (node (lf 1335429) (lf 1138746) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 125355869110316) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871749) (lf 117654858448982) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 8560054939110678544396) (lf 2023651) (lf 2023651))) (node (node (lf 80999653353768227677749252) (lf 136348770959418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124835161333678096) (lf 868436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376054855) (lf 1130514567077117972) (lf 6376054855) (lf 6376054855)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163))) (node (node (lf 10134659219) (lf 15435874328) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 1035922479812231212) (lf 4362575917) (lf 4362575917)) (node (lf 6376087631) (lf 1130525564072607792) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 130854634963006) (lf 3391803) (lf 3391803))) (node (node (lf 14832345229) (lf 7516930072) (lf 14832345229) (lf 14832345229)) (node (lf 1026932878649892996) (lf 963875879145603136) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108016365720846502) (lf 7231916385199915925512) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408241))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 136351656640566) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898083468) (lf 1117018059967430756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 117656804573268) (lf 253969) (lf 253969)) (node (lf 12416606357) (lf 126458870415456) (lf 12416606357) (lf 12416606357)) (node (lf 8120885333) (lf 1130494776270176282) (lf 8120885333) (lf 8120885333)) (node (lf 3293453) (lf 101166210400294) (lf 3293453) (lf 3293453))) (node (node (lf 10537312389) (lf 100061195714584) (lf 10537312389) (lf 10537312389)) (node (lf 105565935550622) (lf 864791189650931766) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345490641) (lf 138004682752062) (lf 141302345490641) (lf 141302345490641)) (lf 3162439)) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 1117002666804461640) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 882780298453483528) (lf 136904835899593) (lf 136904835899593)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 94561892663307) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 1130496974085505032) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 6493992586751244533782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433739) (lf 136348502523994) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 8264961094718503436332) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967193) (lf 1130517866685792292) (lf 8120967193) (lf 8120967193)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463))) (node (node (lf 1677910037) (lf 105558753935384) (lf 1677910037) (lf 1677910037)) (node (lf 17248559281) (lf 1008906378532306998) (lf 17248559281) (lf 17248559281)) (node (lf 1876069) (lf 138004683096168) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 1335331) (lf 864776895999770652) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 1008918473160212556) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 6493920523659648335884) (lf 7315742797) (lf 7315742797)) (lf 196619))) (node (node (node (lf 79174032212100) (lf 864791188308672523) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 13422690376) (lf 4228243499) (lf 4228243499)) (node (lf 8265082710607389065360) (lf 1130494775330652172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 936831191234428950) (lf 2105565) (lf 2105565))) (node (node (lf 9731940489) (lf 864776894657298456) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 918828888023990316) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1130507971483648042) (lf 6241869853) (lf 6241869853)) (node (lf 3309863) (lf 107764488126532) (lf 3309863) (lf 3309863))) (node (node (lf 86871888846986) (lf 112157300195352) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042086981) (lf 1117002666804314170) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 828744803935240200) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375461)) (node (node (lf 10773348923200854310916) (lf 1116978477548601372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163810721930) (lf 117654858416212) (lf 112163810721930) (lf 112163810721930)) (node (lf 131407076245678) (lf 7453160222693544607756) (lf 131407076245678) (lf 131407076245678)) (lf 819740897712504843))))))
set_option maxRecDepth 524288 in
private def p30951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41de0758344a0eb02641fe8c87083a352a63ec24b18f941ce0288f9ca0e300f403b506f8c5218740db8ff905ea0d12836c7bd0d713f6e7ed829c9eaf0b3c7f047a98c3619d47ab87a8a0d71a2c3e6c6751eae1f32834cf430efd419e2b28ff58c363fd43bf5065820a418e02c80b2a0c3023c03481e52096417e11c905d8df2416e3de8704a06740cc37d505980d2412a82bc6c30f761ada817c093009e02ca7f9c67b009e01440d146a1889e3fca34fc74901a21a8436646998dee1bfc34c869f0d561d1c817469d8d3a415636380d0a0a7034436186c70d321a743558743205f40bc03d50518f5a1d0a827c26104854136034806b19e1412e0f282169fe7024c7f950498336074a823c36b09520eb2822c031048d410e03482151fc2077c67d828d048d41060898119200a330281fcad30466295281ec077000a051a7b8c0531ee140ee028807ea073026422780eea06f1eb436d50358db640ce3d686c68e271a7c3895031834e06ac65c502f80120e9a816c08d011e3302815c0fd01f231b27eac09303363f52814c7bb0dad409e03b80d11fb33f64355502589520532810c29100e20b7411246e78f361b9a80fc2dd06793fae16783471f490cfe19f900b1a410cfe7f5833f0cf20a5c136828d1ff234ba80dc27900d203447ee86c7068e1a7419e86fb059e08527f5c1b71fd53f5e7eb8fdd1ab63f4c7f25013834e051a7f5d021059e406c19f82651a42407c63980f900ca0984686827720263fac1a081d30522066c67c8ca51fc200f437b86990d5601dc697815d05be32ea811c195201140867f5833ca03f406c02c806d202601fa7d2c29b1f4a085280ec7bb0ded406e19f9019a016405280bc7bd0dc9405633c826f04e6025c1469010a0270cfc33c80d301ae03641a082a5020209bc139901183d2091a25bc403084210746a78d471ab601ac22283650762145c6ae84550a5a14c4299849d096d403e3dd873e8a2f111403581ab01a21b0c36386990d3a1d5c3a184690a2e0e92806c7bd0d89402e0db828706ae0d0219fc33f1a5d402604a817e9f9718a430e806f00e20bd47e5500786aa0d02802c1bd1f85400e08f8152a0031b747ffc79b0df93ff60a380771ff71b5c3dd86aa867f3fe4072833e9ff33f8c17d81b706810cfe7f182df19760cfc7f38d0d01b20a1c690824b049e338c64782c300b2329403f8c7302ba243411989209fef1ef43684ff58f9e1ea27f3c0971fcd3fce20e83fc9f1b02647c64ff18d3e1bfa7f7c04f00fd3fb63e187909fd70d546974fe98dfe034434f86ca9fcf0a341214fe59ec635727f1c35506793f7e04a8fde8193032c0648fe183ca08527efc12703053f7614d8fdb81a21c447ecc7bb0d853f5e07e829b0e221a6436180d1088a353a7eac05701653f4e2268d4e9f97038c0728344867f3f2c62886250c3a0c9419f8291144e3d142d08597144a16a4510433f867e3f460db83449f9f035c06c83449f9b079c1124fcb867e0cf41808d2e9f9301c414881e7044d3f1e3ea87a38c0e1a9635287a29f8301547b0433f867e3f027e2c10700fd3f0e04a81829f83189c30e8cbb096a28642518d4e9e8b18ec7a2433f85be34ba19ec33f01d20cf238dc0eb06811a9e353871a83e707c40f986309f7f16f433140a7814e10fa0c7c16b031d1aa63d786a90f9a18ec345477b85660b1a29cc6750a721dec3e04fbd8ca20bf43334fbb8ca21a4417f86669f7307b401b4fb78e561aa43e68fb29f6b07a402c82109f67191434547158e561f3c38a477b8f861dea16ac14505a91d863da87608ed31da43e786ea8e3304b431846a380ba08422aec7cf0ed1121e351871905a90da601880330ab9013633a87bf0f8a1aa435187690f121e0c27785630aca184c1b4804d0b1a07842434fb185160902247c68f0cc5121e246848f0702005c39c87bb0d2d11f623e80db090d3ebe00e8033072d3eb614682409f5701b4084807e9f531a3c3354fa79f3e37441df8dc69f4b1bdc3dd87109f47035c06d852c9f43036c07581d49f3f0f441dc8dca9f3b01b40838080800300240028001088a0ee425183a502923e6e3a28f998f361b727cbc1b90a593e5607080e7006d3e4e2f18f918c6a15a47c7c6750f061ed43e241ed83d607b43184f8d88aa10027c5c64f0a4d3e2608381b503a53e1e22c80ee9f0b049424a4f838a1a10ea7c0c451037214a27bfc6910cd53df632686689ef7041c0da81d49ef3041c7bbc06d00fd3dd608f81409ee7143421f41dd81aa038c0ec41d783ba035c0eb4f7180da0f7c0414f6f8be61a0a7b6c5411ed711442424f6980da3d9e1ee80829ecb04342a3c35b055912de1d284690e7e1eec3ab44b1896e188425845458a8e1514341453b8a7e14ec341453d98d613b4637452b8372074c0ea86930a7a1a0a1fcc09906da0fe2293c52b01d6149a7b1c1b90a8211442964f6180da042c1ed808087f3106c22783f89ebf19d41a487c10f861cb27aec20f040e00da7adc5f30c4e3d6628886829eaf1f3c3df4f55851e090a7a9c6330cb615947a8c7b10f031f0c3c04f4f8be63d3628686829e97147c3434f4989f213c223dc47508f603ba7a3c6330c76166c2d08f458cb61a243d78f438f9e1f327a0c62b0c42166c2ca829304493cfe2f08ad29e7b179c14c86089e770ac41938319061d3ce60f7828b0459) (ReplayFast.packedGroup 6 0x44148169149034a01948ac80d10d921e6c393914b01ae03a407181df220a456411282cf22520cd28b2d14b22c7035c07482aaa2c308ac15382cf068e0cd288fc06501a21b243cd87270d8e1eb43a186c50f7a1c141db8365074e160c113822b03be0b3c11b911f0669457e00f8226a2bb12a465a515b8366334a8acc27f1a19455e1678224a29344f42269148a2ab10046825153a1061d6a8a5d14b01d603a42fe8d20a2a30c8c3d4514f84fe0c2c009801502f20fc411e514b81d603a42fe914aa29b0f0c829c06520a5452e35f9105067e433c0d9902d034a03ac06e80651a7e334c88981b5037232ec6ae81191fa6034436286c70f7a1eb4372874302f213b46aa84011a9e0d8c1b684a9074a0edc6a35147895241fa8a2cd4f0892355289fc6c301a144c63508d34a19f44cc13d8cfe9fd307945934fd7889a332a5b7c44d1a652d7e67c82811a7d1afe0da86be964f3fa410b46bf8d7e03ac07490ce8d7f18a430e814316de4514898832505f2451c7eb81b905a21afc08c82d1050203ac07480dd00ca44fc1858b27043608542c181df0c02091c6864b27834a1bfc3bc86df029a146c28e8b4303922d7a35fcd2d1a3e0d6c5a186bf164d3f5e5b791452262050c314861d064a0be489e8fd7229306e46ae4fd780ca0a0416880f9227a451c04681b3034a03a406e913f1fae444c1248242a28f06cc868c0eb01d2434289fd13f166145168a29131a28e03ac0749130a28f050c074906e9fff3ffc7f0514596de050c314861d064a0b4417c91428d7f023414080e901ba0194185816b1a12091c121910f03be0924646821501e600ec04f86bf0dfd450e1948a28a28307941858249046d44fe28a81430c3a189c28e84b3165d44be1958b2ea24b0cac8924b6f81d203ac8974b4396860cbc5b7513980ca44e289ec0eb01d217f289dc06500f9149e24e85330a4d44e601f8076a26f160c30051359a1a4404671513384fe09dc68a51318bfa34fa897c5fd19f144b601d803d18fe42ac6494fcd81d2038c7e6512b8b06089a894c3470559449e2c886009ffb019481e87790dfe085400880071ff940f603286b30dbe40f2819d033043544961948b30a247035c07482aca2430cbc446511f868e092415350b5850e42d2806c01701a2403434d511d823e0b1a88dc6cb046e1c263bc8708a233336467d9011812e4042889d11319a544060f49100a22f03b424251158e860e92889c30b1a1944463948748a21f024c12f8242a21b0a242fe5057a0ae0342885c6c501a144263688136a20f33ec1858d14a20b025c86c510382060a9a880c09704ba0912810c1e7204143fe03280f321fd32660ae8c98a1ff027c03c90fda1061aea87dc119028d43e61858236a1bf043486f50c180e2430287bc1bd050e0d0286fcfdf0c52187480590df05f143d60478236a14718cc85150f382c6058464850f186320ca41a450ef8cf209cc13890ed8506091a875c7d10e3f1f0c38f50e980da01447e250e7821a0ab2872c75d21c71ca436050e18e121afe3bc86bea1bf0a1415650638126040c1329062a1bb402c661472f8f661cba86dc1fb059543660f7828b048d435e1428224a1ab196c33a87b10f861f02869c3bd1fb303447ec8078a1a317f466950cf8bfa32ea860c2851f99428e31d865aa0bf18a48514cd78fa21dae3e1876a82ff417c42681b303060484529817f14d20ca466b90c11936057c49050c1a0be06cc0bf90cb0681417e529817f14d20ca4663900b036e0cf41a08cc3059e09d41468291197e417c14c8ad282ff43040bf8cc706aa33120bfccd7109221340d9818302fe007409081cb124201fc0b0815f18a9430666b814314a618a430e8325065e28ec86082f28f671ed43d94cd799ae4312866c6cb01a1335e52990c119ae4322865c295067d43266638fdf19614306194832f218229a2863c133058d431665790c39fbe33123afc7c30ebd430617d8a3aa0bf01a4660902d03ca417c7f050bf86a6331285ec23d0e0e1eb437d90bba09642e62c185f6a16f190c28d868aa167025485950b5837a0d12859c245048600c40748fc2a16306cc81150af8b4a3d4a7efc1bb1fbd42ae04a90aaa15b025401d803d190a326c855c12103320602854c2b1065e0c427eac1011fa9429e14a90a588a617f2368c6d10f7a1ab2407c80f067d428e80282c68a7b14f462c480f9fce429430e8629052a0d1466b90a305ea3f7c816904106820d1c5078a1b101e17f4220845708a611648538fdd01fa355c6a884ed199d429e0b7852119a1428e14a90a5068a335c17590a308b217f2851ca1b0c3a189c25c90a31431429666b861d0c4e07040e284b91a5a286c28e8a18a147147469650a188a603ba820c27704f23392812c0671a12340c82081af2049427e1b58016a13b1134678509b83820b7c1a2509981fe40ba84bc2950bf940160909004a12b11042fe4cd7867e0a5466b900781d617f266bc33f052a401a63eccd718fa3202849c4b50a61406e04b828d0486091c12481df203542461fe9075080600ec050508f81a242368198fe0a1171eb437d50899956325462f908782ba051a842c0f901ea314a66bc257049e335a841c7ad0d5d41c60349070a10303fc03f507f80ce034481a814ca0fb1274254853119ed41ee07e80d08e3b1f3c38e507981f203d481586a118a5)) (q (ReplayFast.packedGroup 6 0x44a607c80fb22b61a8468e50bd804605b404c840106da3f4c0d5808d00ca427e06886c30f761aac847c0651a9e351c02091289a8b008c68644b782da008c6a29173096d351604c833501e203e407980fb22ce091c01380ef089e34748878c8a896f008c1928b5f02da3f4c0d5808d00ca034436187bb0d6e12da383c03b014512de04c808d066a34341218247049200d40f483ff19c6100c25b803f0146323a0b6c4ed0046355204ec0651fc1008e0468065004602740b6809908ae461c2008d4d1a120db46a28041076e423c6ab86a1191a03cc8c7827505120a4c68f8cf7049e079411b807b21061c1a847c08d00ca03ec22285fd04ea0a5469c81a920a505b604e8023011a01946a9816d08a6423c13a828905260a541478d1f19ee34e468480f903ca06a484f83ef2179427e229909b80ca05c2847d0a502d933be07c8449229905b604e8d53011a01946ab80fb088605b4076827505260a541478cf71a7234240f281a902e105b60b685fc82df110c032836b02dd2dbe032816f877a0e9a0b6c09d1aa6355c0708d4d06d60ef40b78d3902da34245b7909b206133867f0869d0d312dbe1de809d1aa60dac221806516de354c22180fb011a01943a187ad0d8e034413b919082db0cd41a282cf1aae03ec046806521b2091c67b81df03d2338401f807b0d561eec34b801702da423a0b7c09d1a9a0ef41b580e1088603ec0468065035205bc684827f01a21b1c3d6874316df0e9c34ec5830bf105be03290d9048e33dc0f4828122ea338204ec16f08ba02741478293051209d407680df09da06ac046913107fa1a8420d840106c6427c8ad80650bee160c34e8b6f19e11a76032844d0d3a33ba8adc0f901e6320a677c0650e861bec1d383b7209633ba84fc1ab011a01948b38d031a0203cc01d844d213d44c61478293051209d407680651a0a346c67980f916dd44ae12687a89fd303e4226858522992dbe0f285f70b06147c593416f813a0a5413a80ed01be13b40b78d331a6a34dc1fe840108060d8c8bd416f813a0a4c144827501da037c27681ab011a05bc5b783fd0802100c1b1836d21723fa284fc3b720a7456c0684fe9835602347f48d1d1a96350c07c844d076e414a7f4c1ab011a019407d844722f63fa46784b6f80ca354467980fb088e07940b8d0b9164d027685285fd013a2dbc27681ab011a0cd422084571a9234d48c58d51068a45ac07d82cf023212a483f827702e12dbe27681ab0bfa0234070844108ae34d46a88d0501f64364679901b02e3402c68d409da14a027205cc097048e009c84f409da31e05bc13f8b6f09da06ac011808d00ca45ac6a8811901f6111c06886c30d8a1b1c3dd87bd0f5a1d5c37287050e8605cc2fe8d51088e03ec07080e701b635241de80b9013a08da0b7c4ed035602340b781710132115c014840096df42945b7509f8cf2025c121824701de07a48c44b6f80de008c0b8827f231e17f404684ed1aa203ec0d58065088e034436387ad0e861b143de87050dca1b0c3dd875700de0cd407080db1a920ef405c8237013a05cc0898013074a145e24e8154817301940ef801503ca0e9c8958cf2813b061433d86790492027405980b900b610d204ecd51088e322404e851908d105c627681ab011a05bc8c391791a0505be6a8844722ee3522011c16f02e2008c28b8295213e34e228bd09f1a723fe4696402382d605bc04680650046145c22e918304ea0a2414a828f226233fc5b78d1501e600ec1279057013d34a601480ee8a2f008c046867b0cf234a404c845707fa1004201836306da10fc04d918304ea0a5489885171a65460e8c78d28a2ab092c4074d29804613b469a82951ff234a2011c4ed0616460c013802300520394073824722a9426e84d8d2ca11f355c04684432326342413e908ea327355c221808d203646468058d1ea13f02341858d09012e43641479187048e33dc6a981df03d20a04670803f213e42946ab509f80ca03ec22180d10d8a1ef434d909f1a99463e22b85fca31734d414a918aa31b0404077518ba13634a28c1c4ed0616460c68191871a9146260828272a30f025c1478247006a115c20051858b062c9a8c1c30b09da05ac0b7808d066a0194226917908ba043c229917f1a0a459c04c83fd01e600ec0778403014209d482b5179889a13b404683350cf619e48bb809908ae0ff42008403006a0d8c1b6843f22f204048bd80ef051e341a8bbc0651a0a354404b90d9051e03ec8bb518184ea17f28bfc45322fb0a3c2fe517b811a145e07d83bd0a2d45e613a827b01de091c0818cfaa2ef091c1de8cf303d20a0466e917581a200fc8adc6c7210601ea19ac0e901d60cd42fe915aa2e74414686433581d60cd407486bf8bfa353a19ac1b9036e06d435f91050c3a189c25c913d066a343469f830b171a45be6ae84a919750cd689e833501f603cc8b8916f1aa945c664786a11ab545be0dc913d22db13b46ae51319a7234dc64284ed2261459e6848c811a0e13b43508d048d9b1b340684335866a459a8b5ccb909da32d28b4d1591a7d459e89e8d4e866b0cd489e81b71a7d459620183fca297100c234514982ba052219ac6bf220a44f419a8d0ca2530edc03d4335a27a456c0d986bf220a40b48a481a500ca456406886c50f7a1c141858335046e09248b24335a27a456c18581b30d7e) (ReplayFast.packedGroup 6 0x100c0c284690a6607523a4c1a901da039c0708445011a0cd40328749093a4694068827f050233dc67284a9048e32a40188154a1c7036c07386290c3a05640ed835b05e11d2622b81a901da03841de8445011a01948d380d104fe0a0485e8ce506d612dc12183a518fe09243a4840921c61c1a8d3c0650d8a1b1c3de87ad0dca1d0c8ce83a4a34b115c07684450d8a1b1c3de87ad0dca1d0c8ce869d16dd46760d48023011a004c1b58179061642f2026d0971a7d008e02680231a7d1abe06890350291008e02686af0046425c6994023809a34fc8ce86af0045468e06886c30d8e1eec3d686ab0e860e948d0c00900f5008e02680230bfa0a548cfcf631a6d4676357804d233a45e469f519d80460cd43578531093a013469f919b877a111403285fd04ea0a541478cff19da07948cc83a506c60dac84f8d34a3331d1c3bc86ff2172085a8cbc2eb068946560869074a21f3d8c8058d36a13f02642004fcb9f9603ba381d10d1a7d1abe02680230a4f116469f416980760dac20480a10d761ae43d687bd0e861d64293404d8046013407d80f90d5e05a4381507580e20a140774703a21a41d2357cf631a3911be64584b71a0d08ee68684b7191d05a602680fb2252008a026c023213e09fc185823b08aa05a402691791a9d013604c802308aa10041b68d41189a0cd4296853306c60ff420183eb0a2a02346788d4f221a34648c481e5008201941e4807b0d561ab435787bb0f7a1eb437b87030e761d6c10b823d046e0e041c1846f0aa2178412684fb0b4601320b4c169004608ec22a909f088a443c8bc8d4381321154200836d06c600cc0148f6304fe023419a806519ea350c0f28041076e01ec35587bb0d2e1bdc00b8fe102320b3c0a98cb6a21f008c83acf631ab505a601183350476115429685330a62127404c840106da0d8c1fe8403213e09fc0d4808d00ca034436186c70f761eb435b87570e86443c6a0804102d233c48488d19232641d412780a2a3270f242345091813210041b6802907fa19e41428d2901de040c7b9416984760264011845508020db419a852d07fa100c1b18531093a427c13f808d0352019406886c30f761d5c36387ad0e86443c6a080410d8a1ef434d86b70a66079400b816921220f4c234510f80ca443a11dc0230476460c6a480230476460c2219188a32344348a25183889211147b18d50847708ec011915f1a9e45e48c15185850a17f28c1c02322be427c13f808d035233c40f2909b1a9d45ee032918482db06a4046816ca2bf11646a7423b8046457c11d8d5522e311648bc423ba13e09fc04681a900ca034436387ad0e861b143de87050dca008c19a914f230608ea8afd09f04fe02340d4806501a21b1c3d686fb0d8a1ef4382830b004614548bd8cf303ca08f411b904b0bc215442e785890f231e443e1889b8fa21a1a11dc071213e09fc04681a900ca034436387ad0e861b143de87050dca1b0c3dd87570616008c19a914f22e20ef40b78527074a160c20183ed081212748af889b047614c412480db08b202dc647517ba13e09fc04681a900ca034436387ad0e861b143de87050dca1b0c3dd87570616008c8a79171066a01941de8527074a0fb424e823d0a62079422c8cf8a2e30cd4032917b2253114422c8d5a8a4f01941de83a50a4e11a284fc1a900460234894809908aa0ff42008403006a0db484f918b230e09141248d4f088a351c8b8908f008243f4051518b9a0611147b18d06a13f115404c840106da0c94032918b21b2461c5af909ea317115404c840106c60194681918b0e861eb436380d104ea463c8ac518b866a01948bd51899ec6352a8c1c0ed22f714c424e910ea253008c8948d55228a343404b90d9064a2d7c0d4808d00ca034436186c70f761eb435587431a9e413e1b583c1012e0cd403283a500f6127401d803f0a62323c67180ed209d44d636387ad0df6343404b90d919f20c945af833500ca44d414181e1048e08540138031059e0b440a98cbaa25311648949179852617f2894cd4522ca45cc894517785a23ff28b9d1731a92340c221917f1a9545ce22484451a0a45fc6a8516584f60a04673512988b206a4046806501a21b1c3d687430df644a46819131051e44da898c06519e2340c04b828f048e077c10b5129866a1164298849d00ca42f41b5910f87820e9285ecd0522fe45da6a2c459221905b608c82d120fd008e011816d1ab912de141910e82db12dc011816d217a34fc0d5808d22620a148949131050a3512898d13104fe45cc6a2514ba2960ffa6a2cfd304fe019406886c70f5a1d0c36187bb0eae1adc6a78d211a8a02648b88d5b049e113c8b28706a2e70cd46948fd300ca034436387ad0e861b0c3dd87571a9e35146ad516781b60ab285ec02302da42f404c80ed08020db41b182751fa606ac046806522ce44c406851678d8e1eb43a18fd300ca353c6a383b70a3a0e9285ec023217a34fa694c0991a5142f6011816d096e06ac046830b217a44c607980fb22e142f667c81e504fe02647e9806501a21b0c36286c70f761ef43d686ab0eae1c143a18237217a3484847824f06da323c21083fea17b353c04c8fd3066a35146ad8d29889e044469484009a8b01941de80990a3a14641d2846906c6100c1ff44b7804612dc69fc33f1a7d12de0b684b701da09d46a28283217a))) (q (q (ReplayFast.packedGroup 6 0x1ef437286c30f761aac011816500f6001469f911302f1313e19f8b5e8d7f19e40c480ed01c2117404e8d0d0486091c0f48273006a023403280d10d861b1c3dd87ad0d561d0c35f845b209e355235fc3ff0842423a04ec0ed077a062419a806508b2027406581ab1a4a33dc68f8341068a0d1c16786bf19c2342235fc0ed01c2091c12181df04923e9204ec45901da0624046833500ca313c1a282cf013a33dc68f827901a24234821409d83121afc117809d208209f4673409d8d7e0cd40768c4f068a0b3c22b808d00ca034436387ad0df61cfc04e8cf28e7f023403280d10d8e1eb43a1914a8d7f03b4627845701c20ef40c4808d00ca1afc123803103d2410c88c827919e6335401f807b0d561eec39f914aa23303b40738189066a019468d911906d600fc03d86ab0f761cfc1d2849d09520554656504381da03841de833506820d1c35f82430492019406886c70f5a1bec7ee833501da0d1416780e12086339a35fccfb19ca09e435f510f8616292a627c45701da03841de8189011a01948878c4f048e07a488f8ced1a2a336c13c9174a23f0624046806522ca40ca887c45701da06240468065212344cc819d03301a1313e0768189011a33ec67f8ce504f61afe34e91a483130cd40c482850d7e11043938c4f0bfa3f4c8c48d4c989f1c9c2208285089211346278d292321313e6ab8d51212214b2393c441088a110c8a0852d2122352235fc7270d7e06a4805910f1a491afe627872703120a1435f8d4f21c7114c6a54c4fa016313a6a3c0d1234e1b12627c189050a313c2fe8d3f011a01940c49105050a1c9c62785fd22d203440388023066a44d4185889701de04446ad4c4f989e1c9c62891291ab9314622c84531aad313e3938189220a008c0328c4f22d234fc046806501a21b143de874d0e0a1b9406d872703120a140388023226a0c2c5c9911f02f205dc3428d470026004408e811b18a2356c1fc82371aaa0c8c2f085cd0a4e0fca627c08d08ae114c6a88d37189e341c1b5827f061603445c986c50b96173434287bd0dca1c143a6817921c605da393d1611a7e1c9c0c48285220a01c40118165066a04340779113112d4586393918503111c9e8058726a2a30e94009836b029a32d267ec1a91a651c9e67e8d4f19fa1c9c5b7c1a91a7d1c9e67e8d3f0312441467e9169011a019406886c90f361c9c36387ad0e861b143de87050dca036c1428071004644d41858179002600445b782370b0609248b04cfd83124414011808d00ca116422b8d2519fa34cc6268d031a9a3524185827f172603442e585cd0d0a1b143de86e50e0a1d340bb8179229e438e1f9850b0022047408d9151046d34960d481ab1a7133f6046806521c603448d48cfd04fe349267ec189220a46a467e50e388ae438a8d4c0db03120a142a350e383120a14819c69d17231b1c3d687430d8a1ef4372816f16de467469a4b798c663d120c4d00b03111c0e81980d087fb09f47f0418983120ff438145278a161ea21fec527031234dc2298d3e8313149c0c48441172244348c48441066a14b40118165228a356c04c83fd1a5211dc14183c122262de25c8cb911fa635725c8c441221906260c48527225206a40468065221a2d7c06886c70f5a1d0c3a4c3350a6212740328d4f0782438a0c4c749221a33e40d4808d00ca1d248868b5f01a22d7c312861d0b3e353c36287bd0e0a1b940d48023011a35746289135061607945c9817702f208dc5c88685022e047408d8249064617842c387a9194a06247ea8c8e8e93149c3a48b5f19f206a4046806501a21b143de874d0e0a1b940118d5d18a2356c89a844f1aaa0c2c0f2914f172605dc0bc82371a830fcc2e585cd0d0a142c08e811b22a11d2607680e70352149c046833500ca18a430e845708a635446ab8cf51a960dac14080d10d8e1eb43a1869d208e0eb465b849d1eca0bc40ac45279a821d242938702a34f1ef43a64d419a82110422291a69a831d246a0910d16be46a28d5c097050603ba8d4c3350a621274886808d0352019406886c70f5a1d0c8af8d4ea34302641fe515f80ca0ef48714d418e9211645af8cf91a820ef48af4d41811a06a403280d10d8a1ef43a687050d861eec355845908aa039c01191a91a9235048d083f2a35302340d4806501a21b1c3d687430d8a1ef43728023066a46a418581790226004c08c83a50a2e32ea8d4c08d0352019489a80d0a283111c6a64749a2821d248d3d10d1a9d469603280d10d861eec355807b000e2c9a8a0c7491a661d2403280231a9e06a422080ed01c2023422b8d4919e20a0406886c30d8a1eec3de86b70dca1c143a68d4107e600248a78d03096e090c64382490145350614080db01c2023420184050812350464384b700b6340c8a080b6a34301948d047498e92443469f8749221a2d7c1de8445011a01940d480d10d8e1eb43a190e3093e3572871c3a506c60dac84f8d548e931d2469c8ced035634fc07684450046023403284571a6a0dac871914b8d3a05ba871c7410e861ef43d6874d0d8e0fcc068840904fa321425b8cfe8e930ef4222845d011a0cd403281a90e922d7c22d80d10d861eec3ab91a5093a45bc07380e102aa438c01985332295469636387ad0e861b143de86e50d861eec3ab81a901b603841de84450046023419a8065074a0d8c00983ff02ea) (ReplayFast.packedGroup 6 0xcd401180fb0172443c68a418980fa03ec07980f90046347469b910f08dd02761448f651a5501f603e833f00fa0274220909680fb0274381809d00fa0a4c84a407d80fa34cc365830b0046292a03ec7490e221b2c04e807d089a06248cf8d3883130274226844900fa0624011830b0d42350c8c146a1845e19e46a986a104de3234449c24f15cd1d26365807d1a6e352c04e844122f201f4224844d1aa2350c6ab4711813a11048bc81891a2a1b2c3888d188e7f44945a14711813a01f40c48449089a346c6a18d1e8d97027436587039fa63f9403e8d5a8d97027411a8d03089a462c6844235888245f205ccd1d19f60a3c05c409d813a08d419f46bf9a0e0a3435f4235813a0a5403e8335068a08d438182770d964294167808d19ea0bac8bc8cb721c6314408c81a7228d1b2e11a870304ee0cd404e8295068a0b3c03e808d00ca3f8437f87790d9603440d58c510bf91c0e11a807d013a0a5485386bf866a0d141678341068e0194683809721b23f9c1238cf50492077c13c8fa4813b1afc69f87030d7e01f460f808d00ca08d40c4809d220a433c06886c50f7a1c1437280230616225c0bc81770022045c0c282370492093c1258d5b194a323c671805d0e911c0e04e91051a1a1afe03e8c1f011a019411a8189013a441486780d10d8a1ef438286e505261afc3818d3708a618042c185911a66453469d4703852601f4011808d0616225c0bc81770022045c0c282370492093c12590a51942322c66f917900ba036c05946bf8526441468384530c02160c2c88d03229a342a04ec6bf013a353a14dc09701a21b0c3dd87110e062c9c16781df224a0914124829a8d7f01f460f808d00ca02745af80d10d8a1ef438286e50d861eec35582351ab61afc39f8023011a225c0bc81770022045c0c28237194a423c124824f00be323c3a4c10501651afe04e8d3f013a33e40c4807d013a356c60f8b5f066a1afc68680b901b2008c03e8d5b011a019406886c70f5a1d0c36287bd0e9a1b0c3dd86ab046a1d248478d5d07f23fa46aa8d5f06d60f645c846bf80fa027460f8b5f046a03840768d0d048e1afc121409d80fa307c0c4808d1126438c626913319aa313c04e8cec989f023403280d10d8a1ef438286e500fa438c11a80230616225c0bc81770022061411b8249049e092c84d8c4e99ab01f460f808d03123134899889321c6027467a4c4d80fa307c44990e322fa340a60fc1a9233e3492449c893183e062489982350046023403280d10d8a1ef43728705189a33b4185889702f205dc0088185046e0924127824b189f31fc8328cd4989b1b1c3d686fb08a6019485d4c1f80fa008c8878d369127008c04680651126114c8bf918119fe06a40688c1f0d8a0ebc1db87bd1a021b943a683f9233a17f485e80d917230fcc2018480912708d403e8cf51a0e34dc1408097051e091c12181a90d7f077c12486be846b06246908235064a01f40c48d1d08a6013211ac1891a42062468c81891a2a06a403e8d1d22fe33ec1e0889280fb01f422084451a9e425c22284431a9e45040118d331a92461c887918a80fb08d403e8d4e8d7f023403280d10d8e1eb437d80231fba08541679124846b01f419a8235052a0d1435f82dd1a4d1afe0c48d19212e0cd414a8345059e0234032845919e2353413c81ab203603448468d02846b01f40c48023011a019411a86bf220a45e4867845908ae34946268d491a9a34cc68180d106161b145c987bd0b96173434286e50e0a1d348a7817907e6004408e811b080e44ac11b46bf80fa33f403e82350d7e02345c88ced22fa09e404e8cfe97230234032807d046a09ec06886c50f7a1b9435f80230bee2e441858179002245ec6784b9180fa1afc2fb8583011a019406886c70f5a1bec89846bf811a019407684591a4a33c4699828101a21b1c3d686fb0d3a33c4032904b226108d60c48d18813b079484d407d80fa0cfc03e8b6f00fa34fc03e809d220a45a4046806501a21b143de86e50d861eec35583bd1a1a0c2c35f409d80fa0274046806516be08d45b780d0846b2d7c1de83350d861b1c3dd87ad0d561d0c37d915f093a14c48b7806f093a0cd40328cf922de01ec0038215059e056203ec09d212e02748bc833500fa06a46928531093a466a03ec09d077a0624046833500ca08d489980d10d861b1436387bb0f7a1eb435586e50e861bec35f830b19da46947f0807b00fa160c16780090c020e94072849d028a05646584893811a01940c4913301a21b1c3d687430d8a1ef4372822f00460cd4883889302f2044c0098119074a145c6564235831208d45c8916504f233b25c8c09d077a023403280d1183e461c14791371721307e0468ce52172469211ac1891a2a33ec8c3828f223d027611a8b6f013a441411a833f22d2338239fc30b1a7d1afe011808d00ca05e4002807a846b0274076833508b208d46929197206108d622b8459013a441407683bd0312008c19a80650c3a189c35f8345059e0b7417584b9189e1cfc13b9025183e08d45c6473f877a023403280d10d8e1eb43a186db22a234b439f915ca04b347c2548cac989f34246828cab06d6409425486e122220e9235fc45701da062404680652122115c04e910501da0624046806519fe33ec13d9032813b02745b7809d189e1afc1178ce1877a023403280d10d8a)) (q (ReplayFast.packedGroup 6 0x4848b285fd051e11bc659ccf3193b32d464f8c1f85a205747fe471180460cd430e862721261a7a34dc3352046456a237c36b089202448b28095066a060c09081131fbe019406886c30d8a1b1c3dd87bd0f5a1aac34d86db0df611bc3888ca9192641f48a44711812a0cd40c1812102263f7c03281e5002e00f464882d11fc111be04a8335030604847ef8c951956307c67240b980e6008c666917906d611241988023198609ec65f85fd051e33040f280b9066a14c424e8065078205c68cc83a48173008c65f85fd051e33040f28449012209ec07c80650d3e05c2039c33100460cd403280e101ce03b4220845308b211bc34f87111fbe060c01881130242091c65080731a9232cc64e809102ba034436186c70f761eb435586db20e2051c8ab8cf080e70cc407680e1066a1c440c18031048e32840908fdf0046116434f845301ce01cc11385830b2202e2650d133219e33ea05cccd51ab2341c6a88d1d011e33ba039c0ed01c20cd41988711030600c4123812102263f7c01184590d3e114c237844100ca4594039808f01a21b0c3dd86ab189a02e46798cb5183e327a626c46f19ea32dc6508c1f82ba41c205cc4410662459401184590d3e114c23780ed01711c4601184590d3e114c237844101da330c6668ccf199609ec05c4331866234fc1988335189a1c441428c1f07e11c46670833116be313419a8cdf012a3f7c0c18c1f0226048414180651976343467c81ad05a21c447ff86dc99c3313419a8ce10a620cc430e862707e23f7c25a4ce186623134011833519c2026420080331f86334a670c33116be313419a914507e2307c1418d0d011e314604a83350306044c7ef80230d3e32ec8b78cf905a2338483f4c4d98a2039c19883f11fbe038419a8183006218a430e8c4c99fb023c83f4c5198a244a41988c5101da0cd467e8d291ab533f6011869f06622d7c07680e1066a0fc47ef81830062044c09082470e86338607986ca8e871104032874300e7110407680e100ca01cc3818ce51956024416880d1206a422266fc023199533561de80fb088203b4070806500fa1c0c65a8c9f011e00f40ae8fd898a318a430e833107e23f7c44b80e701c20cd40c18031189b03b486b8f6505e5225e07680e1066a060c01882470242044c7ef8897168706b465d4897a2b203ec22080651a1a1d0e047872781a21b1c3d686db0e2333e40328cbb194a0b4484346cba046323a1f8c02319a50cc6011833505121d242378331198e34dc04a8183004a1c9c01190c9198e025419a81830242326c0ae90ad00ca110422b84591a6a34e4699836b112d0cc614485fd07e21d242378023066a187431380e10882115c22c869f0d961c446678c511aa23f7c0c18091196e12e408984a9171a0cc45a146cb8046116434f844101ce03843a4846f05120cd403286cb1996023c13f8fdf03060344659811302421b1c64e87ad02ba1b6c0a3874305a233c2388c02308b21a7c22b844101c20fc43a4846f05120cd430e86270e221c0c6668d53011e09fc7ef8183196a12e408984a9171a2d0e197907e8e231c44882802308b21a7c22080e701c21d242378289066a01945a18fdf030600c40898121044e160c0b7807d0e8a09fc3cd8d091956325436e84a922912d0e38891050046116434f84410e9211bc1448cc104fe02e2388c02308b21a7c22b844101c21d242378289066a2d0c6798703199a354c140808f0e212d0e01184590d3e11040708289066a2d0c0c18031048e313413f8c4f85023392626c74908de0a2405c4b438046116434f84410e9211bc1448cbf050202e21f8c74908de0a24011833507e2331c69b80950306009439380232192331c04a83350306048464d815d215a05fc032844108ae116469a8d39168634ca60fc09503060094393c10d01dd0fc6144874908de0fc42fe446f80460cd407980fb1916408c66743f18046116434f84570882039c070846f04fe023c3a48289066a019406886c70f5a1b6c1f887430e4e333c6288fdf030632dc089812109524524650474380460cd40328ccb1fbe060c65980310226048464e815d028e0b3c86b472780460cd403280b9199a354c7ef8183196a044c09084a92292327a1f8c46f011e09fc01184590d3e110403280d10d8a1ef434d845701c21d2414483f10e4e1d0c6a843f1811e008c0bf833500ca332c6788d49030607941f881130242005c01e8c9c8e4f008c22c869f08ae11040708335017233346a98cf30e233f7c0c18cb502260b448a3446f8e920a24011833508de1c448828d0719821c9c04a91951723008c6608fdf1956025419a8183024232540ae803d02fe019422b84590e0634243658b4387e2225e1de84a900f20e943d3d00f0d551d26229910c8e23443423782890046038422b84590e221b2c381869f05021d0a237c0f301f611ba3a1c09108820a24011806501a21b1c3d687430172333c628869d1fbe411c65b46cb80460cd466586cb1a051c460118335197e1b2c672470380460cd46668d050d9741140c1469f835a06c465c8fdf19a102e634e807d80ca024434f816e80470cd403e80f101f203ec01180b922b634740498d210d430a542298ff91f9502e680580238172008c69f423b8f4e062639b873506a1008e011910f00fa03e405c8d2100fa03cc11d80b98312114c886807d01f2) (ReplayFast.packedGroup 6 0x276276904d088204343a4828900de008c314861d18da31a41b5809d0a4612740ac854705e1027628d80ca809b13b422c84410e9201bc3a68169009a34dc699836b07e610240648c84809b110422c81690e9a1c1437284ed021a1d24185914f013a01345c9817902ee0fcc12485e10d0a173408e811b030a142c1918409205e31243d441698e9a1c1437284ed004631746328c4703ca0c2c8a7823d009a05e46a081768197119c1d240bf817e3432043c055010d02fe037910d1a0a1d24683844319ca01a40118c5f017240b422c80bf01a203dc64080c9809e420205fcd051a060dac6608d0909da110c0118c5f205a1b143de874d07e610142048d011902015484040b9817209fc13e8cec8173313c67f407385120ab2026c237002207940bc8cf309da33da011c07300460cd4148834505ba417c03986d70047008c039833f00e60a548c74023804613ac039402382d2013405f80cb00e6008c19a8065197e330c05c80971fce0a34123824906820d140ef8fea8173008c666804d00e60cd41f88cc1052a0d1416780c90dfe17f42fc877908a6160c3a38ccf02de332a026c073009a02e4274833e8173013404c83350172060c019840101da0cc205cc04d02d201cc0118cbf198609e405c833e809b01cc02686cb20161a6a026c073009a0cd4148834505d60d0488280710db6033c36e8095201240140c286f7067e408c0e580ef0d421bec1188277192a1afc5c8815d123108c6062802302fe325c67d8c831a32347401e815d04620ef487f46fb995a09dc65546dd80e6008c660827721b91b6e039804d066a0a441a0807100ca1b7404a90090306401408981cb01de110436d80d1011e024438146db80e60cd4148834505ba0b3c03286c70f5a1b6c37d8c99028d1bee039833505220d1416e802321891bde80580728dbb01cc02686d7866a0a441a282dd00463312026c0730c52187402686cb1fbe1a6c87b90b506a60bd2365c0f900e6008c86e404d80e6013413a86cb1fbe41ba365c073066a09d41a08023197e09e485f8cc2809b01cc02684eba1960cc67ef906f00e501360b48073064a008c6618cbf066211040264331804633340488073066a0194068901b0d8e0fc466087ad052a1bec7ab834482d301cc01183350c5218741438341068a0d4c86182f480e7008c19a8073198e02540c1803302d234d420084571a7d05a601180732192331c04a83350306048464d815d0226009401883310d3602440b48ced220a328469f82930d9613ac0d791711a7113ae03284eb01a11b2e2248d3289d7019436387ad0db6455c0a341698122008c03990c9198e025419a81830242326c0ae9009030a0cc434d90ad20e21ab43de86b902d206bc69c919f2046321420480a082d30cc40398d15004643246638095066a060c0908c9b02ba1a6c83886ab0f761b5c36182790122044c03280d102921104225849d0a6234e2039c331004601cc0b49105194213a4365869f08aa13ac38846cb9a9e026419a86cb07e2060c34d803302421004220844f00ca343465d8ca51ab6023c01e815d21a51b2e01184eb9fbe334a274c45722f105a6198807322ca02e404c833502d2060c0198401112e113c6ad4169a2ca0fc405cc023066a019422b9187213e00cc1b68fc31992330c6658cbf198201041db80f900f61aac3dd86f7217501ce03983f11fbe2d0c05c8d4900e613a488283f1012a0cd40c1812106621a6c7ef915900ca02440b484eb01a105a665d86c30f761aac0328ca5007a05a2274c0b900e6337c7ef8b43066201cc05c8b5f19be025419a818302421a6c7ef8cb300e62d7c19880b919be13a4275c44b08863f946ad44e98122025419a81830242044c34d8fdf00ca1c9a0b4c15d00ed02e60398331017244141f88fdf0d362d0c1f88095066a060c0908fdf22b2451403284e902d2341465a8c9f011e00f40ae80d10d861eec35583c100f105a619a8fdf0c3a189c8498091066a40240c2912902d21b2a274c3f1012a0cd40c1812102263f7c8a2806509d2024406886c70f5a1b6c65d916f22923292274c0651a0a32d464f8d53011e057425486ae817301cc01183f11fbe02e434f8711112e44a205cc33100e62d7c1f88095066a060c0908113006218747ef869b0c4e02e4849807316be0fc4274914518a113a60488d54817303b4123874280e701cc8bc80b900e60cc4011833519be02547ef90090306061409085fd051e13a406181ad0d3e32b46488cab007a408c7b18c791a9643cc12783d321fd13a619880730172337c04a8fdf066a1a6c0c181210bfa0a3c089916500ca13ac298849d09d233946548c9319e6023c0ae81490dae1b743dd879b0d561b2460f80d089d301cc27485f6989b28441948a0e89d301cc19a84eb0a62127419880b919be02547ef869b030604842fe828f02264594032858309d2412c04781e50dfe45ec3bc86b30dbe307c65a82d10299307e2218f63189913ae19880730172337c04a8fdf066a1a6c0c181210bfa0a3c8b2806509d633948968ca9192633dc047815d213a409a275c33100e602e466f80951fbe0cd434d8183024217f4147916509d217dc64e81e5011e01942c1917b2096112c37f8cb919461de4168815d207913a664a8c1f195511be27584e90f5102e6039917900e602e47ef871106621a6c04a83350306)))) (q (q (q (ReplayFast.packedGroup 6 0x1340408ccd0536334c65f8cc722ca06e422c8531093a3d8c6678443004631640348335197a07840b88cca853702046668091009a331c65f91650536330c0118c590cf20cd41f88cbd198209b41258c4c8537331c34f8cc300d233447eb802318b201b41a38335197a0fbc0648c7a846f025c7aa4081809a020469a8d3f19da34540118c65046e06e48cf829b066a336a14dc4590a621274221827900d20784699817186d60ee40b842379a7213b40118c65066a0fc468a8cdb0cf233fc136824b143508d61478600810302046aa804d010208d47b18236823b0ca408e4237a2ca06a40468d2119f2356c034844301fa034436287bd0dca1c1411b802307e231ca11bc02318e6041c0d4808d1a1a444c0f282370492093c647902f1faa06142378ca4846b02046aa82350102013414d43f1820e01b404b833507e201fa14dd1650352023401186290c3a31cc67c8d5d00da041c0348fd309da1cfc19a82cf05f2338c0da8f8903c2076c0c282150a661bfc3bc86e90eee05d429181130a2d08d6040804d22ca06a40468023068e08d46358cf31a36354c036833500d23f4c66e83ef0192322211ac04d010208d414d43ef84ae03d47ee423587de0d1c8b281a9011a008c6398d5d00da0cd47e982350192323a11acce301ea095c11a43ef812e008c6308107066a0fbc1f8c01f009e43bc12243ef80463ddc630429b81020a6c233809c8537013414d808107de343214dc02318c233ec2758400846b33e40348fdc810308d4040828f200d08d633c804d0102025c1478243048e07a41398101004e007c8b281a9011a08d4077845308b241341f89081051e008c62e853d20561a7414d43f1804642046304081a27a01348b281a9011a008c0408c6b19e6341403481e50616119c6828d1b0cf209bc644824f01ea2b9c11b87050f7a1b14068851f1aa63d8c6a884451a91020602680811ec613a427583ef08ce3d8c011853d221d0fbe185804d22ca06a4046867904de151c1f8824f01ea2b9c42e8aeb09da0fbc67b80d103ca446a2a3c0230a7a224c62944eb86163d8c011867918c2347c276833504da336457382531906013c7ea8f61192e345c24c8b8689d33d8c8b281a90046317c67d8ce51a1201a422584ed08ce008c62f8f631a12043c0468c8101ea0344364879b0eea13a40ea85330a46127c68144e99fe63de205fc6c901a1020602680bf01023394185846719ce339467a867b0cf209bc21d8c7f0812093c5714081809a02fc2008467010112de221907a81031164298849d0a5a14cc03491650cf619e4137843b09d20c2c0408d1d1916093c5758ae707da2b8a040c069035202342218081190603f406886c70f5a12dc643408188860c2c083806900da06a404680f70812034457186c3049e094c3dd8cd90eae014c23483af010113a622c8531093a45940d4808d19f6320468380f5088603443638d030f5a12de1b583b922291006233840088df045c0b94467809e01b484044018cf619e4137843b08020c2c1f884671a3a355c12784ed15cd0fc633c826f1906323427683f115cd119e2048ae31702093c2768d1e880319e41378cfb1902342468384ed08122bfc1f8cc7d066b014c7bc40bfa2ca06a4046802318ba31b462f8c6100d203f4221830b03ca034436287bd0dca1c1411b8249049e092c6298c5b012601647ea810118aa02cc08b818502e5013602680bf21a10cc60298faa823b2cdc59883ed165502fe02680eb221a34fc02680eb221a355402681b9017e0134075910d01ae03a407180dd023a02746868331048d02fe0da804d809a025c1418247004e02fc04e8109066105a622880ee817f013404b8283048e008c0b480db017e0cd462c40bf809a05a406d80970506091c01180bf066a31920b4c2830bf902fe04680bf0e92013404b82830486092425b9101045e41348b98169221a036c04b8283066a091a0b4c02302d231aa19ac0270663007c03f4169804631746368c5b18a60a04022840901ee032e82b80a2809b013405f8b6f19a502fe05f8cc71a8a1a7a05fcd451a49013605f8d3f017e355406580bf19a618a430e804d05f20474118845102d108c630e8627212505de4e6832b13a505a6185809d02ee05a4598417799f20b4465d416981b6039c30e86250b3e19ec33c8b37166a0fb467c8d4f1656161421d84351abe013c7b3411d861618a430e82f90c4e12e48b6811c8197343405fc6290c3a013417c80bf198e33346608cbf194e0b440bf85cd0b96312c30e86271a8a332c25c8cd109522cbc5ad8685060a0c2423740bf809a02fc314861d05f2189c6a284b9019634d46998d39196212a42768aa48197189c30e8d4509720c2c08e916b019633cc6a48d5305a212a4597411d8e7e2cc45c6835b12ae051465740cb8c4e187425c916b09da33dc6a682d109462cba05fc6290c3a0be467f8d0519ca32ac1688cab0c3a189c6a28d030972342425484ed16b50136026809d00de02fc08e8f88817f01bc314861d017d02760118c72809b4434011861d0c4e1164026809d18b102fe1ad82f10173032c0a9404d88b2008c30e86270172013404e8c6e8173008c30e862718d60276257811a809b413422080bf00de02e481684ed009a1ef436287410ee6034404e811b093a148c2998f7b023b3fcc7e2411b80de0554065c01d1f89) (ReplayFast.packedGroup 6 0x321e093851e837706ec093817c990b17cc21e4c8381b603642fe4c7f821231f602a8f6898f706b4168814698f304840d98c73832605f2638c211056a0b1a637c1b506ae076a636c1b703b514be0e2852e98d7044415542698126068a0d0cfd50336015c13481a098cb44441d241a18342151463281d698d315140eb4c678dea0e5a632c35f0d05318e15982c498c304441564c5f82060ab262ec54103b5316e01d83c90822316603c8c57a1fa028262ac1c302a50fc603783f098a703a40e94c5188060282627c10d090131362a2847e989715040ec4287850e0ab25c0c1c5170131260a081230589311e1b283a4983f12740aa46a1838201bc3504b918dea0e6a5c6c5070ce92e1e22c8b2e97030a547c34b6f8ada18c209bc117026d2d7e20880a096b7042c7bb4b43873617bc7c141fd83fa1aea59ec2bd0c611ef608087bc885b036406b8340834304140d0842d01691ca638e874e8df307b410845b7842e1be4380873b22221ca41c283a9097e16da59bc4a902992cc624c8138965f0a542ff4b2ba10601ea593c7c902a52b9e0298f7695c70d941d34685816a1a140ec49cd8e6a19d24abc1b703a5225e2f1877291270a541a047cf8eae11a23e5cf8f0acd1f2609482c68f8f15d41cd47c5821e07523e1c6750f831cd41a546f586e20dbc31841fd8dea07f23dfc0511eed0bde17b81548f7b1214342848085ef195c17842ef85de188c17b47bb80d22c9a3dac09119dd01f6224807c8d3301ac34c47ad811e43e23d5c0fb232505b6140816c8f53112c82347a5811643fa3cdc5a11f4d1c1e04587068f2b09f4830453d804614f23c7c3d31f3d01ee032807a80ef019403b407980ca01e22b3c6350acd05ce0468172842b01a410a40a38116028a11cc08f047105d6046817482f302340bc43a980d60ea21d3c06b074d027e045809e874b01ac1d243ad80d60eb21d5c06b075508660348218843b01a410e421780d2085a10dc06904350536033814c8293019c0a4414b80ce052a0a3c067028d0fce04883f28143022c050449b8c6e126a11ec08f04790fd604883f48cb718cc32d45698c6a15a22b1c6350ac5159631a85648f0701bc81d477d8f6a1e0a3b9c7c30ee51c363e1870c8ddb1f0c37646f58f5a1bd2369c7ad0da51d2e3dd913e802f1eec00b47378f761d2a39ac7370e691c9639b87248de31cdc378476f8efa1dba3b1c77d0ec51d563be87548ddf1df4377478d8f4a1e523c5c7a50f151d4e3d287528f0b1e943c247898f9e1e3a3bcc7cf0f111ca6394878c8ebb1ca43ae473d8e521cf23bac79b0ee91d9e3cd87668e771ef439d46f38f7a1bca33ac7cb0ce91dde3e486748ee71f0433a474f8f7e19d23a6c7c70ce91a5e3e286748c371eac30d40178d2e005a1fec06907f91d2608c806720251d0e32786668e7f025c7d84727812e3eb2388c10f1ed902ee04980ba816f024c05b422580e208921fdc09907f50ffe04c83fe845b01c4116422980e208a2113c071044d08ae038822a848f025c1234241812e0902121c0970485091604b824482a701bc0a9415980de05620adc06f02b502160368084816b024c05a40b3812602ca0abc06f02ad05560378154810701b4041417d812a05f20c0c09503011c3e04b90ec8e0b042c7b8470380e23ce237fc02318dd1bee0118c6c8def008c63546e5804631a2371c02318cd1b760118c608db7008c62f46d780463172365c02318b51b260118c568d8f008c62a46c58046314a361c02318b11afe0118c648d73008c63846a1852a4282064c06f01911a7e0da806f20051a763d2870e8d3703e48384685885e15122a3c6931e99147e03781b502a5145e2f9826c89d7193c33140b980de06d405c44b78d263d3a237c0d90bfd10060d4806905a243ea1f7c5411f01060e12581fc82cb06e4298411d821e1202068c7290e9d0206065804d050e0d4c1a080d7055901fe3dd86e2809b01fc0268095004606cc0c18025003a3f146358c65012206cc8048193030a408c7ef802318c2315c8428c5318aa09ec03381ad0086020404f86b90f7a1b1425b80d118da112c7b18c6e8103008c124824f2166317a03fc07f00e201347ef80950c5218740d981830062435c179835b21bd01fe02680950366060c00e8025021a3f7c314861d05f2008c040807f18c9020604a81b30306007401290090326408c0b2817f1fbe18a404082c68197008c6314081821a0d6c03f873f004619ec33c8c5d18d6315c16883ed010231cc3a4843a8103047459e404d809a02046668ccb00d611241f78cc3198e33140118c59020e4414660827f205a01c419a807f197a007401c804f00aa092c2748c7b1992329c07a840d035a032a040c46f009a020468a802318ca041c8828cff1a6a01c433d8679066a01fc66d826d00a2013c7f980550496326c64284011a6102060118c65020e44140388679010111be2378107009a01c4314833500fe014416544e980e206d4170815288df11bc185804d013a292c01191710a7911be026910507de01c40118c5f020e341467d867b0cf20cd403f826d00a2013c7f98055192a320463e8d01080310f40c3840d138d0fbe026910500e219e4086840101030fbc040810d050a0aaa200c10d050a0a6c15643f1836a03ba1f7c07100a63f1214dc02306b6318a0b8c1e7042102067f78270809b)) (q (ReplayFast.packedGroup 6 0x3ffe07380e30a59087610e900102993ff61a48ff98e6a1f627f9c0e501aa0ab266cc5f1041633641624fef80e201bc15982f49fd717c42c04fe98aa6166a7f2c0e701aa12127f0cf77003e08927ecc6b10e8a0ef41d2800900f11a6634c82168e2b1c541a54fd786ca0ecc1d24b2b88d22cac3ad4f87809e3e1a7e9c0eb01b6076a684c291232d11be06d846e8d7b10840b9c36d07f5027e0f9822480230c2c127809f02e600140088d08813f1ba437387090d7a1eb4003809e9f9713b40bc4d0984ee34227e2c1a7023205327d8c101032a02ca7d6c4911f4f0dd43184fa584fa08727cfc1ad02993e1e07f80829f031d343c685ce9ee31e343b64f6980e2089c01680ee8ed31da40c847d78cae18c23c8c37d0c27153c2b144ef8bb6146427786170c261e442e744ef8a32176c3eb84ee910f154c4434cdd8af615e40308cdc88331d343a984189ec3195c25747938bc6153c3c985ce89df13e428c84ee9dc7159c2a7877f0f12173a657c5510b9d2d0e2f980b104dd239e1c58391006d238e1958d2891bb016c05d48cf86c20a5c30347a18efa1e82460c5a9108d222640f87fb01be03741a280e101be206419785fd1df921be348866485570aac40f464b9db638a41278ee285571fec40c82ab0d26192c33380e101be03743268601068a0cbc77e48698132024c017801b168610da325c8190c96038406f80dd012e21ec1a285fd10de23da155c64b055621ec473881910d2233a443c5bb0af121a647b85010c6e21a2400c57b0c5a0b123fec8e30a3223723f9c4610c090aae34887fb01be0374069834505560d823f3c0e101a61212325c7fb0ffa192c3f387f31002221c0b58097012a3a3411988888fe71ff406f80dd0fe60d1419780e101be025c2fe8cf290d30ac443447f3918e13643f9487782820b1a439cf430d1121be1978cf290d30cbc0fb48658266126a3f3c1cf0fce230242dc5110875192e29984d10c951ff67b0885b10d23da43fe84d110e61a4c657886910ca21dc284831d10dd32be4398509063a1434657886f9ee205ac4374f69839e134443947fb8602215c3fd8f6910253dc63198f6d8cea1c9485448778bbe21da7b4c35b1ed1356e04980970be2356a7b4c093012e09bc13585d90be221440fd884d108220642a785af0c7e3d4a3fdc7fb103d3d5e32984b49e8b18cc1978f448ff7355c180885706aa1fec7ab823310993d5e06f802d044a025c04a8e5b1d123a3c16888188ff73d5c3fd816b1075388e129824b1c453aae3f984df11c53836706824f1d553d9e2a785649ec3037c06e8099068a01327abc1cf0c9613443f3c4d90fd9192e3f384df11810b5632582d49eab1d3435286049ea31e3439047a38f461d3279cc74d0f0a158a777c78d0ba1357e1378d5d81be034c1564c938892324a6adc20b04e132d665a85d09ab31f3434441f7863607da47ac62d059523be2d7885091d723ac2f185dd11e923ae47585db11dd121e24387d28e5305ac39483108e0f00ec03c90fd0e0d355e01580dd02a5355614581ef044d354e1428d4c9aa3016c05b437b95362a0c1bd8a7083ef1784119874f0e3a0c3a0fac1f503ee18c26a7c08f04ee43326a6c1e7044d352e086835b054d3526048844b0e95351614081b120a9350e32086889a8306dc0774d3b8a1a107c3414d39821a34de0dc80ee9a6b0a0c1554d33806605025e4c5b30b5e2f22698c5e319e134b62d485ad0b4a2f12695cf510cb534a618f834a9a4f01bc25845678a9e159a690c0611721347e18f82991ebd347630386a50f6d346e1e98ef09a3305846ea4d17866a0b2a68ac1631221343608781011bd5342e27683f29a13093c04f90e121e931460d3811902e5312e87e809e88ff03cc01d8c4b0a8211fc0c28c509663012c5984d07812e0a3407746d1879a126436880789a0b045408c8dd68da31b4409c46af80ce1aba681c061006d34062ac8cff8caa18c267dc2a50be602a41374cf98afe17bc2f880ba99ef09dc0f1824b047133d60de828d06751f5e3b787d70eda1e342e786110d0d0abe08180b685530abc06c82a899e708cc77049d793ae0c845b54cf18a9a1592677c58d0ef21dfa336c6710cda15348334ced8c3a1a0a667c319199d339e08284828f27158c1cfc77d0f250e561ca8021073d33963a686a50c11338608280b699bf016c2108cdd86da0e5a66dc6630c3e15ea66cc62d0afd3356227811c99a31a3c3414ca38bba328a2e9c5db0ba5333e19483129997082c1654cc98bc21d3c3c485d2998f195c25c4cc58cae0bca661c6930a9132fe3a6878d0ba932f615982c899771e243a84cb98aae00da279c51909e51d6639d8758882b118c2f28414996f155c2aa8036994b14146524cb58f121d3a64fc4fb193d32ce397834a996307340e380ee84b30a6412c4caf8bb21a0a656c71d0dd532ae0f48240994f02440458ca6994702440478ca299531ecc3c94ca788c61052652c08d01160c840c84ca38a9e1752650c6930d050c5e158832f062d327e24684f4993b01a43a390511fe2415400682169937024c8c6461b8b1a1e2c30d4c9980b602d264bd1a1213e0db47b94c4b821e312a64ad06d0e81324e1b583c319230e9c3d3807a82d306e408781688f53019c25487a91f360532647c04101f20f3c03d4c8d87820f347774c8b809e02d22fdc4530bf5) (ReplayFast.packedGroup 6 0x414439d875b0702134c2344759878a104402380f70982131c1c0875908d121ae0468119034e4032433c4c1098e133460847c783aa32840e942018bd2158a013c5e91ea5008e0138023078201bc03686c9075e0ee41d98d871b06346c1008dcf0f8e349c6c4849f1da2334446a47c780de01b4364853a8f7b15d4393c2b305951a6e0ca80b4892b052436c8ff7027511fe2f1860487af43d43848d4e87330d4c1a141dd892a18c2011c1dd1b32008a100cf2701ce038c037852d0961077601383b3077201b40ee8dc11d02008c0af83af04021fe403680e701ca00a400c839b0b7217fc6e942018046057c26a87e483bb008c0af8027094601bc3f484b10a8220f2051c5ef1eb1018e0d784a90291009e0ee802300de009c736815d075e3b3c7f285411a4e3bcc783402783ba0ebc6e48867004e0f4c0518ef0804f0ebc433802303ba00f403686e5005200646ba815d004e018c3de88b50d361ab437987c71cb207841cd855f0401018e03686e5075e039c06a8d851cae3ad462640279aea04540ae80f9075e039c07180d500e2018c0138e5707320fe41eb8ed31e5a09e434d86ab0d5a40a48368c7b1e3a0d5423f8d491e690e661eb8e32804f35d40ae80f9007a0ebc05188b50d361aac356902920da1bcc3e38e59004e0f4c718402783c200a400c802704ae100c0ff855f0731028e68d8f28804f009c0518da90492093c43587271d4d35260d78d489aeb03e401e806d0dca0ebc0378019004e0f4c0b183d71cfe01dc74186ad20da1ef46fe8d790806028c12482571aea39823dec0e70f7921ae0378e611d5e045463d486783ba36bc0ee802310ce21ac6ccc15d0fb9228e14c831f06a121ae0378d991cfd219e6e483af01ce0354646902f0a82349c79784810be6370c43588a3097a219a451c4bd1145370e1808dc29e5f0ebc794c0e701aa121403686e50a890f3e79483c9079e3cc2794cf2507aa3ca275ac3af1cae346c6d74dc981ca3d926c2ce57085636ba0eec06d004636ac75a806d075e038c06a802900323cbc24c84d51b7e0e5c6c281dd0a1a07520eed02500da1b94341835d03ba150c3478d2711a936161d78f2f0052006403684991b7e0e5c812806f1b0a057c288806d0dca1a0c1ae8dc90a2a349c3f44dc981c603540368dc90a86076a797c06d00de36140af87e49d6b01b40378d85093a128475a8dc89dff010c0c381389d6b039c07185309cfb15cc2e44e5580e2194c2cd43b587760ed26e1c0e701aa3ad26d4c257014535d62ba82109ae7078410a48d184663cea3f1c32b1a8514fe3178623097108c61188dab079a3bfa118c3c1076636a2011c023075e00a400c82310a1a143c1cb802500320504036853f1aea0f3472a453f87820ecc6b942318a7e08c2011c2310046370c73e88d11d02145469383af093e1f8c6938f2e91a301b43cd85151a4e01bc6e38d851b9614dc25088d11e5f152433088d51da313843f44e7d8a2a349c03783c107a6400c73f40239e5e0f04797902f00460ebc0379005079a3b4473e50058462145469390029e5f3cbc11843cb877e0f2c6df4f2f8a2a349c037806d1e5e3614801c4a110653cbe28a8d27093e20ca793c3af0fc53bce25087e89da3346c2a24dc39b863b3e1e083d31e093a0603683c10f360ee46e84daf879a0f5c794453f875e145469387e2846308c41e0853e9b4707943dd453f846201bc29f83d3200a39fa6bbc27d20b1346e07380d5206514fe118883d0a8214fa464c84f05322082451c8a30532232229fc53f00460ebc07380d5079a0f4c7938f2f207a40d229fc0e50d2635dc1e08d1b0a7e3bca68dcff31a3535de1e080711aee3b4429f88b49aef09e46bb80f907ae05846d181ad22ed368e34786a910a535de0378e8107a614fc73f4231907a35dc1d7806d1b4608c46d790031b8e0f147678dbea00701b46d18231075e0ee41d98dc11d9f150c76746a98d52428a767c02900323b3a6e7c029003214341cb4dc380da36ac1dc8dac9b5f35dc41e85411b45234e6e583b31b8908c607380e300de08c2435c8d3114e0a644354da3875e039c07280d500da36bc6e48d2720060ee41d98dcf1b860b0c81e903b0cfa1a4c63088a70902234c6d1842b053209cc435503d805200642138396a07701b46e483b31b860ee46e786ff075e039c06a90358d0640ce2148480a063455436d5025805200641cd85ef072d3b3e1cd83970bde409275ac4810bde172245ac071116a3b3a72cc3d31d69395e1e983d71e6135de6bb806d1aea39641e98e569cb335dc72c8541205d35de1e08d769af3039c06a84809aef01b46bc883d00da15041dc8d76a05f0ebc7f243b5876a3702816c54f0bba1592815c5530af5409e315861f0969409601280191eb20502811c5c90b8e154c2bf459d850245da2ccc59d0c3e166280dc0e301aa076a809c3c11e111f1e01480190f8d401e31d8686a00317cc058843e992300540038c909fff010403c8fef87061cec3564d99879239f26bec6ab201e0e9264acc9501410bfe32882ff10dd35b62f88682916f194417e8fee916b01c403683b907a6366241ecfff10791fae6be815f1ad91f8e3f187eb11a2137445a47eb898e132c45b47e38fd61f8c26187e8907b40043ee84c7107940160b087dc9de73184779500380de01b46c484a31b91400603784b11065))) (q (q (ReplayFast.packedGroup 6 0x2c642ed85e10bba2c6a7e5cfcb228f153c2e846099f1e184a11dc23b0c113cf614c8f3d228b44cc1a45141828a39a2777c74d0a9e3bba825c45713ee427a238c471209544fe31a9066a26f1e1c2b450ff8526027a261c4c31762131c4b54bbba1fe2eec2608970a26b13745dc51338d4a1cc2898c4911eb944b60958156a257043c0ed80eb090544a614c8a5ca24b136448d511f89a22a7a88dc29914c126062698980a233193c88ac2fd0cd1444e22a91a0a21f12443184b0b889e468226dcb0b09a2136c5384b0b96162a62886c3eb06ee10d2883cff70e811e8e14c87a2a2030bf43bd44f18aba13c287fc4bd09ae264a261c4c309ba260a87dc13f041e0b2a87cc691060219aa87bd0d700b6068a87ac2990c0d43ce1c8857ca1df287414c8a62a1db079c2cd489b8ee6226a871c45507f5438614c90bea1bf1edc3c5858ca0e3154c83850dd85260892868c5530af92f7e5ef90d0a1b30a641a850d78346040405b50d3803e00d41cb50d1a1a2140c27c8bd2a1a32f5427e8c0299ff154c67f4bc19782433a585c4d509b225c2483c9070bb617845854bc189a6135c5e050cf934a25dc2678990a19715442e84269812a09a282cc55703f12c960d1810103b52c0e82c843c96032c042ef85e10bb62c0a587cb0f185e17845884b0f8bb6179c5874b23964617842ed8b24a19319f433150c58b7219a27fecffd0d11430e2ed85e1162942fe68e90a2a17b16a4302503d8bde40f285dd04906563ff285cc5cf0c221a2285ac7730e5a0d4284cd09907c92c8e62285e716452fce28084f9180d2c065808bf30bda2c8261ec36d07fd2c062f285e716012c6661e85e70bc62c6261ecc3d0bd62c82857c0570165280e28284f9140542b632a855b0c61427628e85191849426e31586210442167a7dbcfb7069534ae2ee8d2b0c2542562f58772814f1444053509389f614046144ef180c20e6a5efc4fb0a0e14045ef410982123bc2343c51b0d0d4246283874c8ef31de43d7508f8a9a18f48574cb98b0215ec1c98cb8a0f7195417a4fa78c7a41ea4fbc3731f4d27b622b859e93d327b484789e90a0627da847c5050a162f524f6c5070a0214244f6508d80b202d2844c9ff0a162f72843c32b0695421614b826ca103041405a507d889e0fea83dc5a50cb541c63298594a0df0f8402a83e88f831f043ec50678a9e1774832cf8f0ac93e062a785dd1f0141861ad8f770195417e2278484a0b3427c227843ea0af03ac1a1504f8066427a826c0310066091c076909ea08b03a40759044a09711e407750498c8a411e19586889ee311743024e838ca612ba3c3c7630f0d32fe65f860d0c1e17547b884f4997f1d3c65f855d1d0541161239043806a427a7d6c5a9201a1f4e7d687d2a08318ac30f84aea07b0e3c443503b821e121281ac5af0c0d40ce2a685a30bc63ce2817cfed204b1e7c302500d8c821a1a802c64d0b292fe628c851b17f13ca62698f288f37124c318478f8f361e3a663c493029e331a801c51d1df10a961528272a00303a40ed45d78aa2175a7f2c4770a913f867a18d429fb30e3c2bf4fcb8f1a1f54344420d872608342bf4fad8f66428a7d2c7730f62428a7b2c39f0ac93cd631d8f529e5f0a0c1564f2d9952174a783c6351e0d1e462d887909e53133c25d896c9e4f13144c14f1d8366076260ac5db0bba3052783c5dd0a9e32fa595c0fb1655004613d80108277012c09d48b58b4622d22c5c6410b153bfe07d8fd89dc7041c0424e238bba3b8a706ce231c1935160348d448f5306bc3d4407d81f601f22b3c5dd0acd370e22e8dc2831f0c740c74c6f821a31ba779c1171dfd36a60228da89de30a147f043b587860ed26d7c3c11b5d21a628688689da706ac7e547918bba1e425e4c5a517912d7e07b8b5e89e713e42794ca78bca329a62dc0f718b51eb613f87ac8f4b00ec3d24e5783e2395a6a4c4431a913b460df8c7a9d9f06fc0be4eb58a224002757c2891ec934c60da81549a1307046844caf8bb632ba669c5a31a6133361958fb2998302340488ccd011e33048c38cd283030604019900901d6427c0de804c80530394037802901ce427c038906f00993a9e34787429d0310941318e81016e007c010824101da0fea741c61709e93a0606c80db048200d41fd4e7f88b20a3c0774e6183ce089209dc4990275396600e80330735395e16c82289c67079c1144e318bc6158a648cc91043137f6316859a9b9f03e434c4bef86ca0ea25f6c45704691a66648869893bf07947d249d793ae0c6418e89de920713ec481456786fe159a584cb0917de17942f18bec97df2c2461e85e917e52c262ed85df0bba2fba483cb090bce3072481c5090a0e27aa480c903120213544834985930a13fc4814d858b62361261dc5b10b5616d461d4dc3877a0f3a6ccc6550aa616526c4ca810b5229ea3cdcd890f351e3e6c4878f1ba136261e08e569b0f29e46c2c5b5159534b61bf837d14dd2f2e2d185b10b5e2f2a5e1cbc71a5a2f0a625c03b1895360e0f082810429322e07f8c8a9af301447ba4d7583d208420c7c4ff031d353e2ad80369a930d9c20283f28e7f07bc39f4c4b81e6312c03b4d1b825e3f0a677c1b50202412263dc4550a5931361598fac8bf307041a145f78bee03b42fc48b58a9a33bc6984759878a104402380f7088a0d943ac8fd70e82) (ReplayFast.packedGroup 6 0x5f6287817c816f013c05b5225a3320db4026522388b2425a794c5ef0b0132ce04b828f1965086e140821a96e718847944b4796e60cbc5a3522186b601ca7f7c04106ce10347f780f300f51f3614782468c1b176c910878d0b9e42e430687cca4431f543a6860b0d11487e31b85090ee5487690e8acb15ae168c568521da43a2b242d48ac6a43b16942d78ace823304640a4521b823205d290cc1ef0b22089a90bc1810d8548561b58449074d484e01d807895ef179c2f18af6a4230ac41884e01811e0234700429f84ee0a7a907c73d0d8148362a985b90af5482e0f7828b044947968f2822b025603a40a95209836a2c92903c10703b548160b8920385660bec02e82c6801f003c00a87baa4030db48714d498c0a35248a351ff823e055a843c1c102b12c5e34784ea8cd3193c3344b078642421a497cb07125e13444954873961a21cc58b4b0789be136458351fd8b523d128fdd025205947e667891f50f02233e192879f119d473e3448325239d4746192821305e10cce0d8833323a147de24984b4a3eb350c8348cd2a3e70bec3bd51f1863a1dca8f7c633063a142c7d251ed85f6318a8e8c0fd088e3f723c2c54f0f0a1e348e88564a05f40bc2e751eb9f1a12ba8f4c061233d339e20e8ce69ddf18d47774dcf84f2373a243c645090e3eca8f3c19902f9414e0329052a3cb07cc11451e3812e024c1358812a3c306bc250919aa3bf11347eb51dd888a128c7eb51db88920dac1d24c59879a103462c51d9824e3b3a368c03d0da10d661ac8682966f06bc59b51d786ca0ecc24c8380a3ab03e403d51d39ff24632453c5030ee5220e453832b11053cae1db8f2a9f1f3e3c10042d385620c9c16951d19b5207ec117826ca39f0a5c1b051cd851e457e0fa82469fcb14347f248b58c8222d277fc4451dfd2ef60588bbca28f17748af4da98bba451a106c5f30419184e2ee861281eb03d46d44ca78a06329a8dbc5f1236d1a1608f8d3088730414342443788721a0421b404980920efc1b2856109320e128e5c3c9008201e284ac6352129472627e86969f5f017c7d78140a38f014404151c580be0e5a8e1c2b7058d32ce08790a0988b32cc32d434d863e0a641a64bf7851234e25facbf7188a17945fa4bf78bb6177c5fb42a384e609c41518246854b14647d940a5814a0a928e0c3291ff946fe0498099087945fe0a784b481ff433c8bf40b781fe02da008c0f5002146f6316861f05e524de1948936a37707141a051b98caa166a8dbc557040a15ea8dac0d9200146ce0d98fc2a21f195c8875189841e46228d8c2b31a012f5626f8bd49dab0b94318480f8dba203c362479b8ca61e6a752ce0d1daa385412b8ea4a35f034c06e81daa33f02648cf4ad986560ca456c51ad8dba013481886ca854f034c06f82a6a35304340ed51a780aa3e727f3c31f1ff9203e7f3880f049e1b6a5afc04716bd46960f48244a33f0db401b519d87fe15541b6857ea33704540a4428d851a091a818cfe72061466684f804ca32f0dcc1fd519385ea0bc40e08154a3231f5c898d17f226105ee1488226826305ec0da8130a31b0c64194834aa3170acc17b47d785661f5a17bc2f705dd46267ae913523112d2632a90cf0c612ce659c8b48a31304f41634b2986522ca28c2c03d00f1450e60891431455460e0958630a3030eec1ea8daaa2ff195c3cd517b8af618b42aa8557059645d609e8036a26b0ad415b8036a19f0ae48674b9980e203945cc50cf857600da608c32b065e2902601c023104d2fe6149822696932dd41978b4897832fe46014b9b9782433c89a8c108d170ca418c868b21d60c4a4b4cb9b12d145be16682cb05660c0a8b4c20b04e5216e058885aa25f3d8432b8f298c5e0bc26c4c329225d300e5fd851d1805130e79484c299cb146c28c8aa4833f067c3414b3f96d60cbc59f4b3986560ca459c4c858a1e3342092c123024a18c25dec51119092ea66c48a7e974b04a425a4b9f8652350a4b0c46112c12e6603780e306820bba4b0c5e519c925765cc895d09ae12f44b04b99973e2e64265895e92d325a45d24b9b975212fc5d484d912c125764ae84c11735125e31d86351a56125c7d24997a2de12fc26c899697532e7c266895e92ef45a44bb84d709822ef21fbc3f71f0525a65d484c112d12bd63478fbc87ef325c1fb8f8c92532bd426a84d912512bd657a84e1125545ce26a84e1130545be5ff84cd131945b67a19048a2d7123427d84f0a2d330044c884cb177125de4bb84bd1335459625a8c55095d41be1f4906f1eed175611785d4a2c3095c62545d587d617528afc54f0b9d310e2d38c42a2bb16cc2d78a7ea2b7122c55245978caa165a812c78120494566322832b22b113c6278874ea2b30a647fe515786060b128aacff90d113efe326868f1f7d454619587cd1a85453e2d1824c9a9f194c31885598ab2353a8a6c0350421452e2d787d38fa6401a8a4c501152d419e03086f89ecf137c48a487389a624d2128c7370d6d09362f58635049a1dcc3a790670f3e1e24303824b228d0936126879f0f023fb47b38251228d0f5e13b83d68f0f136425f89928acf1e1c2b3477590e61e72291c0bf0eea148a86cc2fd1ecb16f47be4bbb8efa334a4e6cbbb1531238e34883010e85095618f89cd11c509362a78607049a09547b2914696371dcc39690d89633)) (q (ReplayFast.packedGroup 6 0x37b46f390a104ea044c018814b048e377413f8de3068a342416790ad8f5237520ffd0a104ea00940158031029603bc1238ddd04fe378c11381ff204142866ed827d1bba09d484dc031048d3f6e0a581549dab0ae484d90ac9c9f09fc6ee4d839bc606b46ea81a91bae049c0a58fc298d711741f142bb857604ac76a486b82960e6236fc289214113a62748de0877f023c1258fda84bb03ec370414b9bce052c12e41f1808237920b6c3b1188d052e0a58deb088a07c46ed84a3077e06cc0db8d611bae378c07d816c8297052c3704401894637520a5c14b036e378a0a5c14b04bb06d46ea414b9c9e07c46ed82d1034a0974200814b1bae06fc435425d8dbe3fc40f88ddb05a20694074859d1b060ff407c8dd91bba377c12e8c6a9b8b03e4370c1091ac107c63708df503e1352e6e28de28dc31b846f84d058782379a370cdd501d2352c11282cf1bce04246b08de1036606e40db8dd71a0a37b46f186e1166d352e0f381ef1bba035c0d981b71bae378c6f0830b244232466ee8dd91bbe09ac1258a0e8dc31b64370905b222232440ef81e703de37646ee87ad0492092c6a58dde9923089c2c185911bce37bc22683c3192143963709111075543465f78de49efb16146f34e4f836a3462648c4a9075507c607481f1044931f6905808f1bb92fe6167822490d737b42548de68de704346ef45b787861614648411b877a397a084cde7077e046c6f7853100da393c6f58fc11bc20cd47bc9245003e00742748dd5094604242db8bf91be116de11190d102d212c455441099ef2007c08d8def1c9e37ac7e08335248a0efc90581090452434443543bf9be2376c3798ddf1bce046c6f78e4f1bd63f046f28365077e161413c81071eee0cd401c8dd9248a07842db46f38512041c0c1cee90559046e6f38df1249a046c22684451bda37ac1ef87108237041c63e8de51efa376c872811b1fae060c3a38dd51fe202e41678d730de549366f08eaf1bbd1bce19a8dd8843b0a4c6f8400d8016003410e46b39baa0a761758de283ff07fc0838d6083ff078c0fd8de70b2237bc2c180f101b600fc1e1807b19261ab43598de9021a1bcc3898ddf04ee092c0ff829d248a180c1b68deb08360fea8c1c1292305492e24e84a919e9400e0d781ab20051c0e8078dc50e06379c2c1859107560f0c6f750219bc240846ec5249811e09fc82a4d038dea340a923cde124330b846ea517783860552872c27504ee09e46ee8ddb243237c2801cdd5190e375a7f1c1071a1a35847c0c3b9007e397a67ac15b1ba907c60f381f1059521ae6ee8dd91bbe09ac1258a1e83073df46ed8279020e01ac63e8de506ca378419a8f79010a376401c83df03c237ac22280fd23ba21ac3a087471bae1bcc7f88215059e0b446f1818306aa33d46ee4f7d9be20a4c2c88227003e3de2774c35b1bc1046e24e84a31baa06d408d4e5f81f601ea727c5a1020e117472283e10109391602a8f789bf303f4301846c9beb0b846f04dc585ba37826d1c08f1b45366e6ea8d1922ed33266f0851f024e375c0d48fe31bc52e6e089851e8307078c0c14b718b7617c48114b4789b62e6a5a2c2c50ef62cd602e814096672d1c195832916692b6e56c8adb065e2b82594cb45065e2dc2497c92f04a6092c6fc492f9bea093c72f4873925e21ca4eac06107391c1e079870688d7439423549c580260e9249bc937127123be194832b1665230e28085051365230624c83b312d521461958b28909b0c8418c89d4908343c4521482d863e0c844e24813877a0ec46e247ef803e00d41cd45318a62204c47787ef09b2230a40fc6750e6a4632409c8410a6218cc41d884d10a2207c4098233118216d418d8829207a20b41f684fd199121066ad884111de14c26cac2fd1ef9364e129824f1c89347e31a8f8099e717cc7ac48898c4618b42ca48358bce347a40cc15d1c9d0f3e2d083c3079d14c629888568ffb194406f80d30126025c17e82ad1b361992298c8891ad2222429886510b420bf43fe86648a632224298881901ba209606981d29033206441280df01ba034c13482c30676207c19382ad19e6478a134c0dd01a6076c28782688a63037406f88890b420d0c3fe86650c9e0374070853101be0d0c4128819103e20ec41a832720051ff607080df01ba034c04980970cfa1a3c2fe852d055a09bc06980df055a209440f88130ffa2142444c5a105fe22226b4c0df01ba0d026b2cd931b2a35941258d689b2b093c1298d9499e7024c04b8ea48ffb0ca404b829919e61ff47744dfd8c4637f2922cdd90ac237926cdc67d04dd364e6b38d9304ae366a65cc5ef1971490e31182c4a48317bc2bc4793887e10ec1bb83eb0f2530a61388a09820602d2501ca03141213fc6145155865245548c6523f864614143b9523d86fe184a81ac5e3206948ee8078764a4731e9c8ed4ff59fea158a39cd00f0e7148de2158c98992b03dc8ed84091929466e0d6919aa46b178c2a68f38a39703ec8e546098bba1822622c63f1889303660684df131548ce26884d91345475e02591d6a463195417c50698d1241a4816508586320c9c79d8349045e4212917c3191ebd1e1614b8784974b2e948b240bb80ae02ea916c2b5058948ae2f8820b205548a62f8857a81ff03fc01b4bf788b22fda8d6c67904da46b214fc0f90c060a7a913c519200d) (q (ReplayFast.packedGroup 6 0x11140848d6104ba01946f083531bc6360c16892492116277a0c1c0ed030507fe1ab8de28227160c2fb8df0807f04246b0802b029614c4089858303fe376c1a28d530742376401f8de7078637c403d845708b21aac6f48ded201e476c6f084a92432492a0ffcf7d02270ba442182e900e201bc2d08dfd022619546e482f482273784174811301ca21aa089c1091ac201c46ed806f0226378c14081fe874304246b0802b09d2044a0f9c1f3044d0ba61748df086130f0c34c42e98a6204246b0814b017e0a246f580ef04ba110422b84591bce37a46f6816f01221d1c8288ff105d2324c01f8dd91aa60c246ed42e9829614c405f8deb0212358422b8de91bce05bc88886b50e8e3fc4828809108b237b422083d504ba0a241848ddb0b26397c0848d61005631dc0028041007e37946ec90c103ce340c16782e921590c260848d61029635142db8de3059e0e82183c0551eed0a760158fda83e311141d88ae282d3379c6ed827900d609742208df108ae11646f48ded01220dac1dc816920aa414424f83a482d300ac0a581af1baa04240b48d6123b61d1c8888ff10d6a0c1c0f842139be2115c6f484591bda0ee41b5809103be01ac12e84410056052c63a821303ce07bc6ec8ddd04ee092c1db83bf219a41541eb86030e12414467b83a5074e173492584a7094a12a430d8dd506120a721dbd003073306bc0d886b2868b052c8ca430d807e03c403d415b8056052c24e84a31baa0bac0ad4307859e054a0ffcdd5035a366a01ccdef1bc207fc01c8dde85170a4c2c88f6880733714229828b0072377435583071bb60a4c8934039821235840158c771a0a44ec03d8d190072010401f851f1bca376417282db07b215d45c84307805640746bb83fd0b060b3c28f8dd505a20bb65978de2851704246b0810f08a6052c04b828f19660fc40118dd51bce3464251913b0f4e476c6f48bed0b060fe486841ff9d5e37820b4c02b0296307a089cd191baa14c412e8deb02960bb46f383c301e2044c62e81db1bda12c425487e908f625b2089cdc51dd2377a05fc1110dbd00ae6f3802b00cf11342228ded1ec637aa015c0250056052c1458ded022637c422c80ef1a1a379c0b48ddb077200ac0128df1051637b45fb8ddf021235846e78583017e37540ff8067061a044c1838345234606b45c38de282270bb40898df085db37146ef82891be1044e18681691bb602fc6ea81ff02260a541478de31bba06b41688cfc82d3087418681691bce02fc6ea8113006204246b083bd05da160c1d587451f3208941678f9f1a950c366f380bf080105a61458ded004a00ac0b48dea860f0094015814b01e2097407784511bd50a2e018830d1bb60a2c1488bf9061a376c1458291017e37540d78de7095207fc089830720fe023c8828ddc860f00c4183428b861a376c0188399051637146ef8285060f0c1c2c182268517378c6f38113017e37541cc8b37206e0c346ed81af0952019c0ff907f24923774145834487330c346ed82cf00620874112430d9be20e646ef80bf1baa06bc6f384a903fe044c0a582891a120d1483f82cf06190e861ab833a868b00c4047834487331b846e280311be20e6404787cd1bb90e6605f8dd503fe06bc6f384a902263464357400f993a003c1d64383970e37b2186c2d11bc60e646f043079bce02fc6ea8113004a00ac0a580f104ba03bc6f58451089e37b43d48de884ff16446f841f183e201ea11ed1d503e3001c10a4179821234646b041759a3244ea05fcde702ea37c41498ddb060e0a3c6ee83fd059e052c0ac81751be20a4c6ed8307051e37740f281ff003a0a246ef82170b0a37bc03481271bae0a546f1830b1b8a04a413f808d0256044c0188c77192207c40bc86e90dce1c2405f87ad089a09246f68211095a2dba0f8c01d02ea03646f882931bb60a246ef828f1bba0c1c0f281ff042e3ddc6b080691b8a09fc0938dd7011a08f4356910b089211141d08de91bd647541fc81f0847b05d46f88289052a049c1478dd71bc63774185801d01b20a4c6ed8c91060e07940ff82170b0a37bc7bb8d6101da00cc018905b0e761eb411e82490422427c2af85751bd237941b583ed076e01041c1430782ea37c41498ddb00d2049c6eb82891bbe371413f80ed011a07fc019908b2142415213fc17501b2049c6eb8025005606ac0d48ded1bc62e046f841759be217f46f386a11bd609fc6ed8df5213637740f2844100d2049c6eb808d03fe044c63a8df108b2115c6f68de9035613b41dc836b017e415436687bb0dce414406885870b123b4c0ba91db07ea0fcc183830d094a172c29346a181b6368c6f1802b0d4237c26facd091be1368e0938dd7022600c46f88df50dce368c22c84571bda37a4769830b0689368e6f88d09024e375c13f8ddb0062393c2c18de7068a06a40ff80331b464286224909f1bd1393e2ff8df09beb37c40938dd7035202340ff827f1bb601a468480bf08821bf401885ff0b0635dc1a24d09804a00ac0a580f104ba03bc2298dea868b091c6ee427f9bea09fa176c031044d09fe018822483ff07fc6f8414d868a05320ffd0a104ea044c01881ff08a6116422b8deb1bce37b46f4827f045a0b3c1dc82ed1baa12a459b83459f36476a176c031214209d413f822d18ee04ac17682eb1bc64734727427f83fe160c22b8de908b2) (ReplayFast.packedGroup 6 0xff606c8c5287eb00c401a90d319720e6a1bdc37b077e0de453c43f3827e04f42ac43c980be2e421dfcd2d06f50ede3a086ad074a030403c43b1822e1b421d4c44b1a15046e08d84451af90e9e02e805903450e861198108873317447a8830e870732dc10580ce86af015c840435382020d3602b80b4868b0adc0ab433f967a1992186d135233218c2185cd8916810c2618485a30b5629e2184ca7b0b622b1a176c5a71591001e0038c3b05da16cc2d68c3885db30ec61f855f1876310a174c031003a0842171c0531f390b66231860485431774777429f956e153c559429d864e3112145d13505950a0647a857c84030dfc100427f8aa616ec879425da40647b211ec209027e0b2a116c2b3058a3314104814f006d087677d8edb06163a7210dd1450c0d085e1b6909e842b0a641a691330c0d084e28489e48307219c0c184d909be2fea0ffd233181907be04c84551a6d003e0078e251c1e092c70f418390ce060c61241ad88ee3dca0c1c86709a630020bac175134a264425d899a82f305e471d81631afd05e60b0815f1add05d60ba8787130d05d62688f2682df03a41134169836607520adc5f30901052e911833e828f178c2d1854d0c0a1e842b1403980e200e2089c2b7027a332a084c5db2195033e2f8857e80fb0ddc1f58bbc80f708cc158832f06360c3a03ac63722d501ce2f9885a80cf0a546a0403f884230f2015c12123cd005649b832b065e253a007c00f1dae094c756400f84ae093c754400797862f245e58bce800b001c002810d1bbe09ec6f182771bba37c413c8ddb019e04246b08de7001e1aac0ad8702801f00140868ddf1bce001c13d8de304f2376c7f19020800f001c0338de6800f001c00783551bc1003e003800501b2052c1a04007800a1bcc00280f10212358403280071baa378c0d6801520aa422c3a586ab001e376c168859d047a01ec03a811b1bcd003e00780071baa378c0d681091ac2019400280f1002a1d2c35580d91cc200fc6ec4015801e001c6ea8de3002a376c1688816802b31f4007cde3002a376c00780731bca00ac0478ddd03de02446f4800501aa47a46ec800b059e001c6ea81ad01e204246b08d1900f900fe01f800480fb051c7fd913880e70014379800f011e37740028d0d00e6403c03e8d5480e704246b086ab191e37bc13f8d54801f001c6ea81ad000a03c40848d6100ca1d2c355807b00e6003c6f2407d9bce160c0f8407b9a1a0012039c0071baa06b40848d6100ca0014078874b0d560354069802b18ee378416c82e30072376401fcfe31bcd00e60f38d02802b001c6ea8de3035a001407881091ac216740bc8007800a04346f38ddf0072376c13c829d093a001c355900f203a01f401f8113042e00541d4403f853a127400386ab201e01f46ef80391bb609e480e802b1bd611141d28015042a0b3c28f40078056052c0a981091ac2377c01c8ddb053a127400280f101aa034c0158c77059e195c01f8ded09560f04186807b1bb2010400381ed1a06379201fc27902123584002844d1a1a0ee408d823d001231943804039805613a2002c0051bcd003e02083c91cbd001e015814b02a60b6c6f040058056052c00380cd0009001e0398ddb000e37ac08981091ac200fc13c8dc507821a62002c005183e0014037800f089200e46f4400f800e37ac01f80731bb609e46e2800f022716140894039800e37ac0848d61029640e41e080071bd600fc0398ddb021235846f88039051e16146ee8d770e02407488886ab075200248ea4005800e37ac01f80731bb609e40848d611b8a37546f081690b0637c401c853107860c242268ded0a82128c0028de317020d5480d400585a2086c37e901d1f321aac7cf800523a905a66f880071bd600fc0398ddb04f204246b08dc5007216141e187b51bd22fb46ee8d77203a1aac0ba4007807e01cc6ed8279021235846e2814b02d20ef42228df10d32160c0b78ddd012e0a3c077806f1baa060c3ed80650e96415482991a30d56422c003913b028a08520c1c1ad0306378a0b7c0731bb604246b0803f04f211146e283bd0d32160c6f8816902de0bb20c1c1af070505be0398ddb03ca023c22281091ac20ef401f82791b8a0194015814b02de41548d1908b093a0d4c10a416f888a04246b083bd007e01cc6ed82790056052c0d68dd502de0854380901d0d5647540048155093a31920b7c1ad06ad01ce10e8072829b0af4681407380e637ac0388113029614c407784531be101ce038803f021235840a580731bde14c41ea80ef02de379c6f8821308b2115c1168ded1bd20b3c1cc9247095205348ed800522221ad408d416f9bde379c2c18441021235841ea803f0c0637140a58df108ae37a40b7874720a21c4c3ad8df90a66076c1a3829f05423774124873e80e709fc6f3803f0296089c1098f68807f377c01f8073022700e46f8407d82120f046b040738306379c089814b1bd60ba46f480731bba025c8d590751bb60d140378dd50212358412e807d050207fa12ec1ad03fd01ce6f38113021235846f582e91bd205bc3a38ff100e60a2c6ed827d13be097403e8357859e33246ea428b830600fc6f7814b051637c2174cdeb05d201ce0398df086a70b3c1688cf4868b052c7f991aa85d3060c0a5809920ea376c6f381131be20a24077806f1baa09748be8ddc84bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284a11dc8a32266204a0bcc019027e45d2086c10d1e5d039e110859681c7047c0aa4023a306055200cc02301c60c0400c40258b4647e200cc83d0046038c34880250032199c31181cf10ed039610585f11001038e42987dd09b220ba06ac5ef0a8d01c62f491c880df0c74278406d9aca058423d4029888a0e92011c023005201b4421807100de01b40118029108601c426687dc80e3214c2de882680df20cc0378d27204e145461f406d80da0394038859901ce17f2036c8430053220441f802902f20354036823a81ab038c06a8651091e076a036c02902f203942c180e70bfe01b42d1884e80db038c06a806f03b62c5c13e8e8701ca038c1a1806d02c2128c4418dba84fb01bc0368dcb02c23a1211dc0e501c60d0c2c180e70bfe20843fa87e10b460cac79141798b82214a014c5c110a6300c2d0888102f200a407180d50cc220fc2a6823b102209f467981d28477213c2f1882100da0c7c46487f904761cb422e878107c60ddc718427d980620ac440883f109e20842d0884904fa0c6440d427d8bc618d4036827d0f3e181422e83e306ee48d4203839e910317040118881104e16fc42948818b82214c601806d07ce0e3c1f480d501ce120c58b87dd105e130441948159e463b342c28f1e8b833fcc31e884f0b52196c3dc87350f623fb43fc85c11022082c2f8826d045e042442445c18b8220fa3fcc8a3104117064278023104e3e9c3d887810a9a169471883770abe19642c1806d0b820f9a3f8cbd51cf11fa605885f304e51f962f88c848a8717a42a68f8e82f305e43f28179102a1fe40bc882100e201bc2a1832505de0cac3f045438a8612fc3f4454380de349c8138515187e1aa43f885a90fe905e660188150052038c06a806f00da076c0e9850f02f204cc44088cd116e23545718d27058a237c497854303f613ec24683e307d21a0c1bb85770b42176424d913711e122de40a888109822332440c8b7110218fc41080d5180601b46938515125e0fa42d0865b0f5e3d0c66648819732136444048b789b2133445f417980de01b40bc4815916e20546014c538c9a199a40ac8151042314c2de80e501c60d0c07385ff06563bf2629cfa9107931362a690de988713fc8f84c3f9caa16843e94c3d8a9a168c2b14c3b8c6a40ca4e5c31b063a272a1ddc3bb1ba23cac79848898c5a188c314862f0b3643fc44443bb9b860eec6e54c25871e490260fc6630c3e15f2202c4050c091fce2f287f2873f184c1cf9146982f305c8ae8d871591305e56b8d851501303604580911c113006872814897f7195c25a90270c4e18bc07f4bf98c6a18dc60b4bf7811e022c0488e1a97db19640ba40ffa21e03fa5eac4a109463c6a1c2c49900960e125e5c49f1cd90dce2688aa083070dcc8d84175830605d20d6c5f303592f2619583210f851b8656b8a27053229b22e8c1b90a91052e0a5804c8817196c3d88fed0dc2092c2e8427d8f023fb43b98613081632ba11cc431193107960f2827d0471206640c8da6978716fc3344bb18c6643525c3c5bb1b312d7622b83fa96b3025c73f45cf89420462207c0d701d61212202c40f080a173a5a8c37b1e0127ce285850713c5253684485090a0e27ca4a0cb5116b2253425f894096b3130426c8b5c96a324fc5a884cd16b12dbe6c9800496830adc28f4b3da0c60b3259bcf9b02312cbe047808b1c312b8e311862f09691f063e08d428ed7127c2508e748c3318d42f191f08c1318d430443118e3e1dac18886191e911a862f186a08e5f0ca439749e59ae2058471e472f86961cbc85149d38bb63d524e6c32b1f6d05de4e681768a470234276844b0a45273e0c38010939b0ca419789ce938714143e149c1864e1f0a156c2ad04d5269626c8bd4890f14540a1848685af0b5c19e49878c4618a4317915e92ef0cbc7d948138bce43d2359c10f0d650bb62d582ec8d0f190c3434269860209a21ddc3bb102524de2ed85d0925f06e462e4011835200420b6c44502d923d61308fb4901f4054407486b81e6484a433c44f19cd216e0af91e08fb7127c8ef47bb8d1e3f921a9c19b06a51ed60458e008f5b1874312859b0bed041608292368f530acc89844978bba125a3d3c65718991e862ee8fca8f0f0c7c79e47478bb642e2264c4c912ed105628184148e5314dc77b469b82021a6a389c05d1f7104660d381188e131c241e083b907663702384c709079a0f146e347099e4a0f4c6df47038d1e152221ac50d0bde11dc1c784348b4f1a442d346fda1b615a234cc51b0d311bce0f487cc85b3179416c46e98aa63fa48b885948dcf08840fc42d585620b52278c4ff02d613c2370cd1d0cb51b7e3198fa48d67114c03346af85621ca2350c3210d2d1a666668ff9160d1a3631a86371769186e2f190250c2517363ba86048993172c26491728b97172c26684d91761172e4b584bf12d9130e26189cc88f711ec4978df68b6f12d408f916483e70bcc17a829103e516ce17e8c628b6315c42e145a7860216720c7c16b063a0c9c0c78cad2421167616286230ccd164e7f0877e840315341004591856646422c4c0470702483c0504587865242da293cfc70d1913a6283906a894f0e3c79444a5894a270c18c89c0894b0c7c18d89d2877f0c8c18e8aec842f115410b437b877e0dec545447b813624bc72e82571cc9100600f80310281) (ReplayFast.packedGroup 6 0x7ec1bb85d4907f43ec41f4ae58bc248fa3d4c0f315c90fd631387a885ab0c6416a40c5805a0fd2006c0c5001920ae5a6882a918716ec46140e78ab6039a61ec5e3187924be087892e969b15545a64c0d811a30325fcc63317f1312633c8c4184e62dae3878270968b178c6a447fd85662d1217fc2ff0ff92bc62ed902e95cb011c62c47a98c561ea208dc3bd02350fd600f83f48763058c1d8400d818600324aac5e323f51b460b186d08707356c1c1483390662f3a2eac39f0baa2ef24a9c05f1891253e8ff91c302ad23fe47f8af106362daa47fc31f06322b9247ec8ff06420c6447e48ff91fe0c744a744cd899a12fc26c8954899b254c2668b84987f1bd4601c05f07392ff685183430f6d2fee37a91c482cb1c540b24217842e12e25f6d09317d91246019849097e70a648784bed97e6303a5eac79f0fa2473c3034b5b89aa1b7a1f0c3e716b60f825e8c9b30646285a4d4c9a9135a0c8c5074af789b22a8226ac4d515ed2efe46190dd20e12cee59d8f67153125e64bc84cd17a1135657785a909aa16845dc82af17aa2efa5f2c8f3194623b2157d0710526320c837426584ca0aba3c2c12f0fba00d43c24aef95de2a824a5cb5709b2252a5ebd129142d09fe107827e928b251426884df127d0a4e83888c305264292478c31d11e12dde73581611b4d039618180e493df27bc5bb4b53865e292a4a2c94509b22d4a5eac4d9123d2dde5bb89f8892312448b24ba58c5e2e925e7c2c5059a04fc4174bcd82f20b2a5dbc179105e0b1a4f7c5090a0e27ba59ac2c5058e0ba459a48b7856a22da57dd0ed0f092be64818bb69187194c7f44501951e142c4dc43cf8a02230c54c43c7878e27c427e8a04878f142c27f8be4876b0f3c1da8dbf078e371a2dad1811b5a0f0c78244d589aa29c426a85b51541135626a84d9122126de4db8bcd0bc22bea4dbc5db0bce2be2280c5090a0226da188cac114a626e41888ab693530c7418d89a8978f10a41ca4bc5841616025d7c11f22ed2d361c69240820709c413681030699089e6aa8226963f04940a04b1d806e21248874ae1863e0c6450746e98dd22c7a449c4931125280606d80b28dd3176c2f38b1c8b97269c2f0893289b7136c5d784d9177d136e2e58af709b619f434085a10caa2df45c086e90a91172e57b84db0b962d345dc45cb95ee168481585310aa648ac5708bc50b2228042da85ca978b469436d8bc50b6a284c53e823314852f1681f8a24969b19542d08b4d1b323fa423a9178977f2a742d48aa097732ee454a84cd12292ee625f84d9122d2ede541850b13652ed62f8916889b7136c5d9c3730b5207fa5d7c91f0b52248a142c0d91931089e113828504d92e6679f8a24963f31042f08b1e96ff036407684828b5b16b432c8ba88b5b16d42d68ace89b72bdc5bf84db17da2d362a986550a6216847f48221169a209c3748cc6969b2d342be4b7d8caa36645be8fe896ff2dfc57b4b8188a636625bfc6550b4236647f4845316fb088c2fe480f901e013259dc4d12249224e32b917e837b06f44494ae185c6469c2c049958fba15542c8436986d204924c5c99517fa13344c5499589b212fc4ca48a78bd2229a252c4a516760c741918ae096f700d4010821096ef142c5eb4b698d0a0bba5acc2b305f647b490282f0901f02044074b4d866a0f925a5c0211a652d2615982df223a055259dc32109492bde4f985af154227cc2d78aef89b2248a1b9c3731585280655684cd124527ce48e89e789b22a6a4f1c50909f628024f0cabd09be24724eec11f05e925d6190921e91071244441412182420502203c40713e62eba188c31d065e0a9428c816b06221f424b9c323212924ee18d909491e305ac27f8f6c8d5f08cc6d446958d2a3d62109c8f104262d345bf89e7065e0c743574213982e277447882130d1a278449d897312ea2edc5d989e30bc605ac7b6497589b225d419782130bc61d3c38e921112de05ac4804973976a13644b949e196f62df42f186de93bb23c44ee831d13c6136448049dd96ee13644a8493b9696136449d48f191e2073c5a342138426239c4f146af8d1a2ee45e38bcf169a2dfc5df89e70426178c35748f191be0cf460b85c906063bea278c4f115ee2f12473c50909fe2eca46fc851167621441978b6883eb07d412248d58c6a3ce2426c76909e911ee426847b16d123360da81588e2b036c07581d2864f46cc0d142d5864e1c5416a48c984da317c13848bf990e482245bc4010595006600c8b58914700645fd40ff803203fa389c0190e251ace00c86b285170064145438380320e0a0f7c01903dd0fd600c83f4845b0064116455980321562441c0191a9d0fce00c83f2861b00641864881803240e243bc0191a05053600c814c90a700648f440bf803202fa033c01900cd213e00c8b489093006465b4843803232ca41fc01922f520f600c919e8f5300643d44833803246222c8c0190b2120be00c9134905b00648674471803211c2415c0191971209e00c88e6904300648d5481b803234e2408c0191a0d1fe600c8c9a8feb006465847e180322e023eec0191eb903be00c80ee806f006401b478580323d022e0c5dd0bc62f322cbc82d13ba0c8c57744f18bd6178c57d447b86320c744ee44078a12141c4f0421389f6084a1cfc5f3016209c21a1c6a50bc61e14303427d8532)) (q (ReplayFast.packedGroup 6 0xecc6db4951a0be10f24a6c31b063e2dd249ac0ed20ad24c6576831915e50f0e7918f1f078636f2494ce2d1e42104478b430b86160cbc6c48b6c920b24141dc83d31b9924166e983c11e652406614826c91bb281c60584ff13fd227e59f832906562cb243dc87b0466227a469c6350c6e262240cc5e322a11fee34786668f8b18d4832479b9866134460c46db97d213445ed45cd89b225e22dbc9850a1213ec48245ad8c821732217c62907770b8c83982ca80233b8c00842cd9f762d1a008c011039e10ba160cbcf040608245db42ab92aa26320e4c8191cd5004600881c90c520b14163805d12da18743138f7509690726008896d0392195c15987fd177e47da0e4c42f0d2600444b68ea7059a07247a7820b0b92305c2db41c9885e00444b681c907760aac57182c68557004421781c907760aac166896d0582017459a80d50b5a3ebc5448ea70b8e266a2dbc39516a10b3600882cd058a188c31785b712d91b1e2e488dc8d8b0acc59a43bf93960efc4ed44958aea1712217c01112da2d1c348874287771a7c59343b5857e0f22008c011039e2ea210bc04d0427459401991ea80b7332c105862d245100461ad830100b60b0c0088217042618940c086c30dba1b1c1aa804d0d7e23741059241234a337c36d89cf0d89084e008830107760c041ae82170022016c17d8213085e151c7a78495076a15f60308238892b10a41e5442f97421e3a1ddc0d5168d085e008805b05f625b424a820f041615d42b982170c4e187433d835522ca00cc8cc8a01160500461aa80110f360eec33c862519ba01321ddc05b0f36082c103820f00222ea44b681c9057a1fec180842f0afa1f142bb83bb079736bc1e588d291bb305c35c479b872a004418082fb182e234c109401180b62ea40e8908d06aa0b0c24a820b042e060436186dd0d8e1afc36291a5030e004436d421780b61254103820f12da0af43fd82168c1b319456b4217885e085a2d6c207085f154c217457d8f1e0eea24ac3010b9110be3cd8883006d0eee54085ad13f1085e18085c680df045424a405b92da2ea41dd805b01aa17bc313861d0c4a18a445b857f05960e4c0a0811f042e013414691ac80b70eec5d4830105f601bc21782cb050222dc31486230c5a016c580824511ba271c49884d5129a26a41f68a3f15ae295c197860c885f0eec03782fb12da1a7c8138faf0af901be18082fb12da171c329806f174a0b2a037cba912da0bec1dd88b70602171c2a98653057e3ebc2bf8b710bb219e43408631163e091424480570d3e2a2466185150e1201bc036892915f901be480896b12de254431b806e87772ea418085c9182e1ae43498b0d1e9e151c17d88b7042624d4219842f077524d61098245001e24d2586c301182e172417d896d19360b2c1ca82b70426147c5864c9b8602305c2e482fb12da0e5434f8213161b0eec544c711096124d64948b0d09ae24d222fca8908be11945484a89958611845444c9398ba0b2a5d4c301168d271e0078a27138e2ea2648c57d0502155c2aa8178991f14441ca4ba993521b7a547c4d5150127e64db8a6f14262a044d8850b06461b7a4d0c9f9151d0ef61de8d96933717dc1da8ba91e2514764cd851d1341314e3488c529907058473145859d92161478543bd9d7e0ef47614c7d922e245425d891a98ef0a3c1204c758602490c4374a3b80be2c7a504c05f07351f162a287c4930f15d411c42539d4638441298eb686230c4451d42d19df239bc1688ec49263135456a4431934e179c4984239a29a0e6a02dc0cf0be23284151805b086208e45048c6701b2261a3f3c47d0fce20aa1dac3b50775234e6d788d298b3404c6d847fb85f61fea57dc62b0c422bea2dac5b51b623c3c1de8f0892db130c34984c91f7a0c044a786670c46193416385f720e631647398f0b1b66128c0b0896c98b331646d943ed95260fb455d4c658b562b42503c50909f6281a62cc3c11e1531160769076980b043c2414bbf858a0b1c02e8f7497473c2c76485851e252e867d0903a93f326e418e8a5292a7336410589530599272660484ff13f91de63bc865a938f271c28584fd1391271e4e384ff15fd278e4da84fb136525963c08fed0c2644348a3484f93c6301427f89f88ab334042ac884e92bf1fa45a18eb500e607a482688529297257c26f84d91741252604b80931abd158e3c0875f0ac6185c24d4947812e024c13849438a9e34ac62c902c927f16ec5df493d8c5a0adc15a857f071a0e4c01b493981b2091a493c0fb00f123ee7c38c7f04e50a2e101828a90572d343ee882a892f17bc8118f28853b125c14e894909b22d5214ec497053a13544b3832b188a0a7424b89670632256214ec4d9092e13545d1829d1711125e26a8c6512ca125c4a3893f0cb2250447d892712961b7a493c4fb128523ee49c831f18ea249a24bc96518ca24fc49c84d5127a23ec1908496927b2594632893f1272135431d854f0bba34ac32d84971ea60ddc1bf87b1063e07ec49e8fed0baa249a4b2c4d912c9252e2ed894a92cb319451748d191a224324afc95f09a2259263ac20b18ba455a632c63f18ca135432d87af1e86411a632c90f09b2297214ec31905392a3e54791c9156d317e171907322dd04363f4810d073d261e4c3826c86d30da40a04c5d8c462e9241fcd5b0be215ec316883e98b3) (ReplayFast.packedGroup 6 0xebc2af8b1908062894291c63b1a56428c3db86a50f623fb48a590bf0c0a2d1407e84470e6e1f3a262ca230863116c85187b10f0225cc27f84310a9e40b42628ab88863116c85187b112e613fc19180270862280c27b801108ee2d8c19786a90a2a330a262c63b078d116e85187b10e3e26b422d89b900f626aa22dcf45137d10c685187b10e3e27e427f90950dbe177457540278abe009a143c4c517fd009e013845b004e0a4c0fd8b090c763d4c2a78bd909b225fa013c4d5086218fc2f4829303f6009c32d854f0f621e042b4837f0a020a1c4fd831d171110c614981fb08610e5e0198396886317a431d90a3004e1ec42a787810ad20dfc5aa42938a46035421889ef03e60a7426d82930dbd040e0818c40886310c4291c1f311fa13644eb44cd86fe126a218c431099a07cc26d8a5b0e5e2912266c4cd09fa142c4da44cd886217a4259c4db0dbd116e2d78a90886307cc14e440b8bd2178c36d428b803e0a2a151c2b318b907060e082a2846f156c11b4405841620fa1e3c5e108150e8631a8ff4804b178c0124397805e220a182c4ff10990ae60d5852285472d2484341f389aa0a8c06a81f3039e0ae485187b10f02184c2a78b090f5e3d0c3db86a51fda18ec5ef86df06e636a43448405060a291215cc1f3039e0ae20f9c1f305450ae688f8ac083ff30dc2688c1c83e707cc14b80d51612428c3db86a5206a0ae20f9c1f301aa2c2485187b70d4a1ec47f687810f6647b415c839704d60e844cb854f0c2610140ff43a186a6324a1cbc0d516123fb4319822f1b52268215cd0a30f621e0431983c705720e5c8f78b97247a2e2a1cbca0b247a27f216ccb8b09b2256a15cc9f123e22e0a151c4d523da0a8c06a89e085470a8c06a8a8a8547073c14980d5054627447a289d8854747bc527429381aa2c22143c7c517610a1618d8ae283e72cec0e78430829f053c0f9410380ae040a13fc0ed0e35091e11082f8847f176c85f423785721b9a113c245046e3b5210fd19d009907fe4bc85cd097e25ea0fcc5350c09044e18588df07462cca06ac4d504fe356c06a8a07019e044c00891ed14120e3c31d81cf12da1edc352894506e607fc8fe82d8822709fc6ad80d5140e033c41f8659053a0acc63190fb021a044c2dd865518ce0e5c264862706da089a089c65904fe035414e810d05660b2c0998c631ab6281c0678377022620fc2f884d50b8e209c1ec85f721461ec43d7875f1fda3d0c149919d044e122410f81f9047e08bc1b981ff12962f7c0848b9f09362e2210fcd55043e232211fc65703f208fc12384ab23760be2123c45b0fe9089e32b8631096a0b7c02641039272240206ac27f048e033c2ab862d059619642f885530c3e189431584d5044e47b415180570706040c06a8285128a0dcc0ff84d923fa2432142c11f0fa614542598bc0844f17c411382cb12a6040c14382f9023e050402b8b6b1769091e13f83a1002222dc2f88391071e24041518285048d0e8632c827f22de017c2f883a10c4a18b430f8553138e155c08f829d044e040c17c8287885a0a3414385168743196413f9229074216ec8b7907312a622dc7d7865515e6312466f804d051a020428b43a184fe19648b7805f1ab613544a988b70282047c451863b0cb61ebc7a182938cb213344c58b9f12d109fe13f91ed09aa1c3c14984d91212248c870890e85272a8452e90e1142d09fe1d0865909aa0a74008827f1ef20a4c4a08f4509990a4e2dd829307d10e8632c89a90dd213541d091ed120e14442f78aed237e281e31685550aae2f324fcca33156e286c03d8a4a93531ba41d082b3059604f487d91ed0cb2135415489a915da241e4fc84d91226243448485070636241a4fcca8311fe2a5c27e8906935315ac00788488743135431d865b0f621c7c7f683a109b228bc50b8a4700f62a7a374c6e923da129426a89e3120f1c3c36f43a19242242448f892307422432387c36909b2241a374c65909aa10c414e8011207a18ec576862501aa196c3d8863313520f3c50386df17321ba42f391fd1419172e1978d5888632c0431d84d515f227e20c1c13d0566080c0bc887703062ef21b4c5cb0bb610c210ac5e70429003e04b85310126003a081c5f108020da4387810286d310045da8369127324e41a6447188e20fa2579c5ef0aa628ec2bf436984da09ac2f8805706d10ab604b809301a6037c156400f801e478a576c5ef15da15ea198c467066209ba544c6f51511079682e81e493870c844e14aed9fb2171a1d3c3a721ad0996145803680b301641324ae5981e118c5ec4ae3948e1344526495992b213645c4498197d626045ee4a89980627541654a5397e217a461c4a098b7648aa150c2330541281e5078a4d14a62b944d642d994aa293416c8a44940312348ad49538606254a114c2291c6648b24ffc5e917b5150e1bf854293f326a45d849e393c6276e27f8509152d273e23b907c8f47179c3d1443d93ee10f24e5cbbb0d2d272620e83e2905f17bc316882f072615fa3e5c6350f95271e6ad884893372dbc72141dd8dea077245ad1f523a222d23e2c6110f8926364e4850909f628124c4c5e90ce923be4778b28930b487c396496f86321dcc33a872d0e4a42124b6cbb30cb51e8e18f87a2929b02c41c481ac92632534498496b969628224aac9551e2a0f046da4955879a))) (q (q (ReplayFast.packedGroup 6 0xc0c23d840689e3155c0d1447b8b86469c23d82cb0c4600443c786630d1e0e0a23dcc8f057e0f241ca865d19da10a43c74407802218fa184c06d0b860c2417183cb00da0c2400881fb080d11ce89191a8880f29e453f8a2d14b229ec19591f4871b057c0b18d8a82b703b40ad430986123b8c2e183ca86130044181830911be0cf426183930bee0dec78c430992220044154838d05960adc0ab8308871b244400882a923fe0c2650985c314fe28b452c8a7306120a648a0435794b21f0453d40bb80da0d5c1c680ba87271a3c7a7438da34e170c008878f03ae1c542a2842902390d5e00889b1145a296453d832106561f02176c9f707f5092e31a8637153503161768309159d02ee0368011060602ec1ab85c3018a0b8c1e5838d09863d3c008847b11be1a34584824a871b0b8c2e1801105d2055c1e589110e2a0ff42ff833d11be394c73d815d1b79092e203810282570d5c33140c580220c0c26185c30d1e198c31182ca817701b4008830301760d5c83985c30796130c34680111e9e101c58489b1145a296453d832122a102ee00890730b860f2c346859709e226c45388a2d14b229ec284915080db031403680bb00220c0c12583690aee04aa1c1cfd320750da650382cb0af6188c864424b80220c0c2d8812b990a130a062c06d0176004418182c3061a10148d380c5048a04ac125430d80be0afc32f86610146319a125c33d055217dc46f8a131d663b841258eec80db02ec8d38011070601b410585f1116e310408286e70db501b605d8011060601b42ba85770022469c261868f0d9a33443318b0109ee18e4252812b067a17dc46f8d3d1ab101b600880bb0706469c36d806d02570cf42fb9143078501b605d801107060c0c2d0865f0ad600448d382a90db61b9c082845d067a130c3748393071a11cc417830d0256482c8f2806d002a1b2a095c95d05521b6c19e84a50bee1c3c1228037025601b400a83690b6e34f43e1406d80da135c2658b048e1f41641fe82428dd3469c36d86e70e2a0472373c5f712091b6e19e85f711be394c68a8dbc8707004405d830306ae017c161801106063ebc2f78cdb0cbe15ac58f43578d1e130a05dc01101760cf477186db0bee0cf446f8e531e32126453841038f86257205dc01106060b0c83981030176028c09e8c91027e16841c181f519c20d5c19e86db92aa100600a84d7113d0d5e15485f714260cf446f8eed1d66095c71741f5a0e61c2411d41038cfa19842c040bb898647fc161801106061a3c60f865f02061b3405d83570be22ed4138828318c102ee34786cd002241cc15480bb08022d2c7c281f5067a255456d806d0029100634786cd0bee100450946cd8bde3d32200c0bb0d99040e008830305861a3c60f907308021c2436d85f11e9e040a36dc5a1002208ea366cb4b1f0a07d419e88df1c1a3b82365c909121e1e1c491463f8c7e2442354c98f097a2662067cccb041618b40674647925612f4496423b94fe296411d8a128c7f28b452c8a4305aa29ca035c06500d636aa30fc67f034606cc903461b9d7e1134762460589b62de2238c87b11ed053e3bd805d040e053c2c841cb839630fc1f041cb83963ddc23845cd8b7219922c9ca1f05322b222b3c92312120a64487455b8416318a2aac65102dd053e31586250aaa195c416814f006d155e0d991a88aa3194434786648a8719443fd453588ee17bc1c790991ee5148e2a88cb481a303443654521937a0c7452b42c98c6a229a0b7c2b305921dec0b7820318c513e627c8a9909f62ac227cc4f9229101f630d807d15e1146e320864315550b2615984d102f60b241748155a3263f246a682f301d20552268c2b318c61dec09f813d02e2464a0bdc40102df05bc0bd89dd232505be17982f102de038a262c95108f911e68fa8a9c88b700145b782571c9110c6489837f1229102e2d18f5487af0ca4188439b8ace13321cbc6350a0e150a1b9c59318790c463ba881285b3191c28d889a84df025c049826e8217042c21f42ab8c5233ca116c65705660b14101877b16962efc1168fc905e9085e1109192805f0a3488282f08037006c017839b237d07fe31780fe83c70a740bfc4d5004e073c0bf81f303f6102c31d90a31ea61ec42a7878103f6102c2b481ff03c6303c57284df0555078e268837f17cd05fe32c802703c6073c85187b10f020dcc0ba85e3042e19dc1ae835f0fd22d0c0fd82030412025c0bf8bb718ba0e5a10bc0b10be614446798f5b19da406410b41e3804e073c0f140a788f2029a0f1d0a30f621c7c32c8873128a2b8c49d807b17d906c68278fc282ff33c4816879a81a340c436e40bfa27a02fc8c78072804f0a7426a802701a205fc85187b70be60d0c0d890a30f62177431a898d23e20b620d8c02701a205fc85187b70be60d0c4dd417f804e03444dc831121461ec43498f4f02fe06c40b58958836330bc5c98c070a121862068d0a30f5e3d0c3d88027080618d42af8b1908b600441d78431098a078c51280d11886489c57440d1a296428c3db86a50c0a111c31d87af1e861a240d890bf04f603f43d88fed194634ac31a8523168a141406891f110ba1b320f1d0a30f621e04262902d0a9e10c4008845b0abe2c643d78f430f6e1a947f6863b0c6a14d46218f4b144a452c85f89370c0a148407e885d03c60f5a29ac0270a66) (ReplayFast.packedGroup 6 0x18a401480e30c5a188c06b8ceb020e365c01180f11d7a034c06d80d910363ae406b87f91c22041c6cb810f1d861a34308886b0d5a41b407180d90e0e03d4124824f1d463adc0f5824081e3034c06d80d910363ae406b87f91c22041c6cb80e30c4618bc308810f1d8603c4675841102363a2c0968c5b0e0e061c12482571c8e3a8c091805d0e261be41b1855f1ffd04b606b81071b2e00a4071862d0c4633ac011c0231905046e06b80d901b61fe4708810f1d861044069881b1d72041c6cb861102361b24383411b8492093c09640419b2e472c355900f02da3afa014c107093a00a475e810f1d86365c75f804106ca046a014c10f1d860e64014412da1663ada014c02901c6188c31784b501c6188c31782e702524592014c49d01c618b4311862f0c22043c76180db01b2034c6758ebb02023844083881b1b2e3ae413d86a903523a2c75f86c910d61aac807802923b60d8c76090e3025a100c33746c982c631e472346a99b2e00ec045861101e2414a071c0e3020238421ccc4451d7d038e0878ec301c63af41cc86898eb23afa1ccc6a901a6036c34480d910363ae40838d970c220e62071c6a901a6036c34480d910363ae40838d970c22038c1ccc3990e0d12b62218ec081c71aa406980db0d12036440d81071b2e043c76180d719d6320c0b18e4701c6047c25684ab0dea1c4c3378ebe8d531a240878ec3080610242088ec124023af2346c40308124804760466f9d723a8c33790fd01e91a260878ec30c533b1429b8ec50202384408386890c523b02344c1071b2e00ec0878ec3088e1844595810f1d86036c201841102e63af2337cd971f023a8a32ecb5d1d9118a66cb803b021e3b0c223861108122caa1ccc24904ae093c1cc8ea28c23043c2bfcec30a2f0ee475f443f9aea3ada1ccccab1d6d0c3e7688e8a851b18d42f1874e80fb153c058879308ba01f2138c64906563ff2130c66f0ce60c3c1cc87250c221f6434441f98cde07e4803425f8602314a106c5f30d2908162a7866f0ce61e8430a8398817f081414480be840b1fa43798b4283570bf47bc80ca82df0a5c28b40a98ca20bf43a1816e81031934331403f8c4a00fc1059228807f19ec2f8820d007e08142ba82610f9a10fc382809c807f08340868181198218a4312861d0c4e17c432e838f11f6485c01f82730102461c04e403fa20a1b5c0348097080600fc054842b04be013437b86fb0dba110c07e8279013a1f8437286ff06d60ea40d58d46841b1894106810d0be2082c1388cf90a2e00fc63f8080821b0a34105810c890b41147e1428d851a026406980e1039e01cc5de838f09090a362f8820b140e15fc1c78011021907a6689922e805f441415991f305f647b40f4802f051a195c5b4465f89762a6a32ec57f0cf218c2323cef9093e3bd231fc4af0962124c28f425186ce10341d482510141188623b83e88b9b18f46268fa688b7116c4cd45b18dca0ecc371459b8f5a02722cbc0110679164e32690c48b0f19342e6456ba3a6161a2abc20b01a913a617e800e82f705ec3bd41f383f607ca265c4d51e6912962ed84d5217d11ee0078664889b164c53242478c5e1884123443ba4020fe42a4440780220c0a096c63103da04b4429440194da0ca452b436984f235ca19fcfa309610c361658889059616f4151800e8617133c48a42bf8126026421d42bd8bc6272a15bc5dd0c6a182489f874d06ee07ec3c685d484d3282400842158c6e13a20fac6372121056e19e804c82b312ac25681ec82af134c53841318c9a1fea095d029201e12a422689c500c504767e9846f200217fa081c4bb122d03767aa892280db1dac3f8400f8022003c19e862900da0cf48ff90730d921afc37284a3061501b616582e30d7e100446f400f80220c0c007864d01ba01b4134811d0aa616e409582bd0206166c318867f0d1e3f343c28b24825716e41b4411d80220c0c007864d02b60af4690815b057a0374036811d02ae05648968130823b004419e82e302560b8c08e415b8022003c0fa80dd00da0b2c15b81571dc6004418185a10cc2056c1ca82ab057e11ec00a86a912ba085432342bf91be244416b830882b7004406e82cb056e055c771811d05ae04ae4aa847b0029040e3268afb067d01b60088303001e1934095806d057d02ee50c8a5f05322ab2036c0110606003c2dc810305c6037419e80bb05d22dec0ab8ef100da047619e88df02b502ee0088303001e16e408182bd05c6193410483931722004405d8715023a1c22081c0110606003c326812b02060afe00881d682073b8c0088303057e037415b8157001e16e416b830d094a02ec58c847b11a600542db810287771514384430d8b7200441c9839500da02ea15fc0dd0595056e184891081bb0044181800f0c9a0374095411185523184088815a83eb0c0c326812a81bb0044181800f057e0372089c0ed22cd03762dc864d01760f248398011067a01b64aa84070029003e008800f0c520eec19e86bf02261b92007c011060601b406e826905863574007806d00220c0c06e8269058614c407080d30cc20ab42e1830d014612040fa40dd80da0374008882488f70cf4184840789960c2a184c9e50473058c0af8d80817729c448884c114e501b60368011060602ec184840700c208e415e8061072a33cc32e8b90880f02ec03683090022)) (q (ReplayFast.packedGroup 6 0x3b0c760844f0a821a7c3428657232e12ba020c7831b2d005e0f5800100821d1400b8ebe808300a40784017a3ba1f6c76180098a823b12000c029004600241d7800100823af40288017030a0484201841d1c22011c0b38d970f063afc73184a30182028435d86b7206e04ac08c830f1d890306004800100520ebc00b81850242100c028841d1c22010475e804702ce365c75f80230f06398c25180c11fae1d14078c1931f3203c20b3c86b01e6315a090c0010342014200bc0510002008c00b841d0699005e01181b7001200041d78e11005221ac356906d00a2113c011812100823af400480011d7e0d941d7802910d61aac80787db00a2113c011848300ba3b1400483af005221ac356906d0d5603cc03280411d7a011c045800108ba13e467484030e0e02847ff82490646157c2f582e904223b3c0ef8e8b002e059c29c8a4c82433a8c24184030e0e03d412482531d72458c4104051804601443c18d971d82000400483af00523afc0908e110092127424f8ec508a2070c29441218336015c7ba80519d82000400483af0052398c02883df1d7e365c251804923b638443a28f99023242ac74540519d82010475e8009075e3b1c090805700a201747088d971d4615847f741219cc607ac7318ec100120ebc0148ebf23b61d147cc81191d16064c0148009075e3afc8ed87451f3204640908e8a82b3066c7084041800200241d7802907b6365c75f80411cc6128c0ac8ec10092476c7088745020a3e640cc80f082b3365c75f8e6309460dc40d0404199d6008c004800107b23b1c298811f00be06d47ba869f0d0a076c32b82b318c60bdc4ca83370395000667580411d7a017c0b48ec50372000408f869f0d0a195c1598c6302b21bd47ca852c8003398c0008ec284ef11640774001873200040f5c4a31d7d000675f8001034e09da000cec300120ebc014800102921aac87489271b2d05268079029074a004c0a4419d893a07aa0b4c02302d2398c08f827b1d8614dc0208ebd00be00a46758193033a1a7c0da86851d161fb41598c63025a265417b81db133a0e741ac84ed083e3b020b4c4a102863b0c29b8515005205a213dcec30a6e14540208ebd00be00a47ba8e63094205a625889928083008c0b4827b1d8a3b0c0208e63094200a40ec8ebe8083008c0da8783008109ee874802303723b0c020cd97008207520eccb3702d9065e011840308220d347084041805206140cd804082d33a2c0c981688083316c7084009968e130c0cb80091d7a00a4011849d1ed63b0c15c8040832f008c26187430cfa19fc348827b1d8a00240118ceb032e14dc76184c5081e015c0cd8438832f00a40048ebd079a25c2004c4c3093a3afc014802306ce365c1e0819708060b9c7cc83711d86111407d800920a244443ad86b508d221ac29b8e111d8a066c0dc801103b100262018ebf00be00a401191db074a3b040048cdf00f2384435682cd20da3a2c0508119030a0ea67ba8e6286e300a4215841b1c22048c76041979d7e00a48e2836d032e3b021b3c05f0046020a173c6b100520f0477f886b1d8610ac70842cd8326004478e42b98046471a13dd1c71b2d09de63c8e8a84a30ffc76041eb893e128c7628baf1cc506de3df8d96834b008c3df41a18046113c241419782460d4c708415da4761392091c3c1009103c608c8e8a809348e44354029804600a46cb8c8302c606d4723869f009203c416681da81e3008c0148d97190606d40b18e47023e1a7c02480f11d86048c0e7918b1ad21acc76440498052365c64181631c8e047c0da8c7300923ae40148d97190606d40788ec3034211d4011819710223adc13b85411d8a14cc0b18e470d0a127434f815d1c2203cc0328ceb1d160ae476087a7139d065e0788ec3032e06860148d97190606d40b18e470d3e047c8c580291b2e058c7238023190606d40ea81931d1606740c281db0d0a1a7c32b815d1c2200ec07980f11d8633ac19b82e706b222047608f631d8a094475e8429187e15dc63140498092402c0788ec3032f15040148d971906058c7238685225e1a7a024c0291b2e320c0b18e470d3e047c0da8c6f231500a60788ec3032e15047628fc11d7a00a41ef8ec71d7e1f6c3a0873b21d20cd472380491d45065e0cb90e91c8d065e0788ec31f823af4011815f0932398c0da8f7b034219fc28881971d1606947608b7f110106960ae8e11081a2f4c4d284ed13023b147c58666834304cc0af8e631ef605740d18127064d05760ae819b1c8e058c0f5415d81e23b0c01184671b2e05740ea8c8302c6391c1a9847706e105762338d9700ca03c476181051d7a33ac0d281b3037206dc0da8e8b1d8a3aec731808d02ba391c0d083531d72100c20e80f904f63b041b3844b1a8e0ea20f5c4671b2d03c6078846703d50dc60088cee83d703c40f58e4700ae066c7ba8c831b2d0dbe144845707e107ae0b18d96825b33ac1b783710fad03c60788ebd1c22008c1838d97007604b40c28c8307a6058c72386850d3e07ac24e8ceb0f4e3b0412bcc951d7d07ae096802301e23af41838d9702c6391c64186850d3e195c24e805f07a60614708803b19d63afc64a8ec1013220b48258ec8825b008c0788ebd060e365c64181631c8e017c7ba41238022074a08dc0f708d60282078c6891c21038e208858880530214011c10f1d86) (ReplayFast.packedGroup 6 0xae00b8ec51d7e000472380511d16045c0048e110052061401580471d7900ee00b8ec500a23a2c0048e1107d6365c02b806501f23b0c75c841d00b23afc1e0804b030a00ea025c49f0002391c014810505263af424c815d0fb5005e0048e11004633ac8898423084a005c05881b90f8d005e0008e470012384488984211d7a1264025841d1d860f1420180511d16045c0148023002e02cc0c28b310daa1cf41c3855f18e200040048e112226108475e80231c8e01447458117080610747618017016606140148b3100960f1424c86d50e7a0e041b18099179d005e0008e470052013c00b405180a23b140df8055030a402202ac0551d86002470880511d8a115435e8ebd0002391c0148fdf1cc6045459886cf201e477475f4051801238440ca8051001238441f580551d8601940008e471916108475e8499136501460048e1107d6015476180650a6e111c0c28c8b0806108475e83c500de11a4028875a80df015476180091c22061400080fd167a3ae2032cd9701f6015a02ac0230012384420e844f00aa02d401083fa80ab00240ca8e108013000472380091b2e03cc02a8e8b030e0ec400983f91d7901560048d9700523afc1e0886b0d621d9c356873b0d56403c1f580651d8a0004723805507f20fbc75e849d09320d945f784e5070a16942e6405587d600240328ec51b2e3afc1e0845501e600047238ec3002606140c5818d23b23e5c0438e6280133afc00480438002391c0148023010601544608ebc80133afc0008e4700520ebc03b845d07f20f7c75e8ec70932010c73180091d8a127c3ed87410e8a3fdc3b38ef309ca3a2c26d8c86801324bc7bf800880873afc1b280011c8e1264021802919d20454251807f01423f5c066806e8143126402187410e8a1cec7fb876707022cc427185030826062c29c407f90b63e6c3ed40779d7e000472380291d86004c07b8185030e062c0c68e8b00ee398c0438ed11d8a14dc03f40878002391c014853300fe3b1476780331f1901fe2518115088a06bc0958c010eae1d94236846909ce16a42f286de80ef06cc8ec8f891ef6049c0be8cc280a3414402840659b2e03cc02bcec10002391c6cb803d0052019476183d300f21aac807807f00ee015a03fcec108ae3b2203bc0651d8614dc6cb83d3088e00a40008e47007a01e435a875d08d2100c0b940658002391c6cb803d005201dc355900f07f2015e75e80518fb63afa020c1371d15004e0008e4700523b0c0098041022e3a2c04a805100c2015c6cb80651d7201fc76383d50c06312c4dd8a7f049231c41c5883280ff019475c80571b2e004c0288061005215d41de87a50492093c21f406580ae0ef402b8d970002391c02081171d16025408a8e631d86010c014802302ce1024760836f1d91015e009805100c23de2028c0131c8a01446cb8029077a1e92020cec30002391c02180290a2e01046cb910910d50146124809b0046014469a82528083015c009836d0082100c32e40419d863afc222801300ae145c07b80011c8e010c01480230142046c35d86c120a21b4c3ae813908d214dc25d8ec5075607bc02083dd1d8e180c2c282891d71015e0098ec301ee000472380430052008c760840901421aec369813900ae365c03283af010d01960008e4700863b0c760840901ee0284360875d088611a425d825680af0f4c0b340139d863af41e28ec31d7a00a40008e4716be1aec36980f709322cc400980e280a3365c751802922c23ae2023c0230842326404c836d05823542020c023010d00ee0008e47022e00a41fc8ebd00571f6c8838b30802f365c8e586ad1fee04ea004c4d51321000675f80170012384402b83a9008e008c000803b1d7a0ecc251802b14e611dc3df83e28057128c0a180470046005c0048e11215e17cc01d8ebd000200a467584b10a4a00ac29d8e8b03b23b0a004c04700763af41d9800100823b0c23b80091cc6128c53985410961011e0118017069a38440208ec30002002473180470a82186a004c0411d8600ec75e83b3002e00040148d791b2e21ac355900f0fb60022023c023002e0d3470880411d8600ec75e83b3000214cc01484a3188e1d1488887670d6a139c43582931b2e1c1426a8ec6808300ec75e83b3002e00042998023088a065c07b804708d2365c3ad878320a24774731403b802e00a475f803b1d86041470880511d8201046cb819d0245010601d804080a300ec1fc8ec280773afc00b802900460ee401d875b2106014476080651c2221ac0db406588420d3201dcebf00ca0ee4222845d00be005c0008533005206946cb80fb007611a4708840310d647141ce86b107d21d9c2ba8293033a139a032c017169501461dc9051033a476a01dc017020a3b0c011834d000214cc07d83d30075011e00b80010a6600a40cb91cb22a61eaa00bc01702b100ee2018421095a11a200bd0e91b2e00ec00b8ebd030a00040148193038e073c74580471cc61a7c342849d00a23b0c09683bd02ce100c204825080a300a41fc8ec102463afa023c029034e011c2a08ec50b9e1b6480b921b09da0fe476040479b2e03cc032808b1d8601441cc804680a33b0c6cb80290d560f4c4354047834e00a4814807f0e961d246288275065a0b3c19d8eba80833f047614017830a008c00b8e630082011c0008029079a059c62d87a90806)))) (q (q (q (ReplayFast.packedGroup 6 0x190444d40dd81ee2c5c2d080dc81ef246c48a8103123603dc004830b005503de59d892481e7155c48440f18602243a071c2fd0aa902160a785530b210206042808115850166347805881c317bc49e40c5875e031206bc5070999034e2d7847e816b0c7c05a402d805a0a2a066c5db17a902d62f38258816701844c34085814229ac0598aa11246021451e8aef0a862b5a059c0b3147a028453580b5124502ce17e8aef15ad028649180a115ee2b5a050c0b31541021604280a08193135c01540b5816a2ab4550808589b22b5c26b8085005502d616a8a548167238c050c4c11559021e03c8664810b02045618aa120923efc567864f091e16840048ac906561f443ec87810e6a0804548850d08ee34a45698a250be62592040c92309a62a8203cc2fd1f7e2c5c007402b810e004452c807914f202040fd8085145a214432280a1001e00ac58b85a120d229f2015c02b12210286488802b010e02040fd807914fe29e40088a59010a21448fa813114f5021653f808103f601e453c80a1010e20a432882fd056644041718a71116a04cc09f813d019629ec2ac8489010a13440c18a6f0a0e0e6c53e4085810e0bf44888ea70055020653f80870b660214537808100f229e42f18a2d0c8a004452c88510166356418c8a42810b021450980790142021c2d98a2d0c8a004452c885114f20e7c11787a114f9021604385b3145a004452c831f22b102062838a7080f3004452c8087010216cc516808514f602d4509807901830c7c13840b5810e028404085b3145a29fc538801114b202cc08685f114de141c2f2896f1485020604380a100222964059820b1426020405a85a10ae629fc03c82a91a22321427c87a2816b20a410380a1041e02045db801114b2082c509831f14e202cc5a68a6f0a0e17b433a873500f22102040c20b1426021c17e800f01022c5c27c8a7f0022296405988511069020604382fd010a29ec516820b1426004452c85a1010229fa059c63714e102860598a2d014216cc04340b394e2004452c89b1016629dc28286371792004452c832b059e26c4190808714fe0d5c2f1808514f102ce4888a71002226c452c813514ea02cc516818f148502ce57a80868143028405985c114f102ce10589b6814329c40088a59014216844d889750e5a021c5838041145902860088a5913620c840fd823b041629e453e88e7227d021e0438a6f14fa177c54084d500220a7405081fb01061ec43c0902d14f2155c03c90bf14fd02860438a7d1502135406a8a790c760dec695408780222a040438a8f142629fc03c80a0810f296405989b106422a042ab808714f102ce54080b30be6043453c81e309b6020c3db8a7f068629f2059ca13150201e426a8a7f0143179c85f40998bba250a043c0110abe305c5408a430e5e2962042c5b9010a483433e84eb0b721934042920d0cfa11ea042ca2d0c8a00441058a5900f2284c1958fe68107136c85140818c920cac188407f865e011a03ec38b110d01e653f827d14b101de0898c4e80df3e1c04291a7021501ae2dc922a80cb30f43c0879f0efe3d0c2f18d43028e40343f183330c0d018e303916d0f39016634888ee80af16a485f40558a9e1f2a029c7d10d0d00262df800880a316e4040404f802245ba025c5e10dbd012628885f300f9011e119826103ed010e11982048083194488a403d8c7a1de42c6403b8a1a3342015c15714ed00a68618b130bce30da011c0231186007400980cb029e008c46188471746038406f802311861802011c01d002612741d781e70046160c49f82cf00d600a404a8097012602642988e291b623b6c7868f091d3a03cc90a84490e8a41447cc8fc51ce20bac77d81a9249100a60118553003a079c49f801301961642011c01d002638cc6a680df0196053a00ec4a701aa00245fa801d15aa2b5c5498a27055e2b4455183ed195e1e3452b831b03e9007600484a701aa3fac91485f106ee0e442a98ad1003a008c20289008047026c5fa822f15aa2b5c5498aa30212141c3cb875507da105a00ec5f1236e3102009c01307223de2009c335020e1efc140400989d6193c33b8009003a124c8fb811f025218c4165856f07c1002658b84eb0cfa00240099027067e0c1c2bc40138cd213ac33e80090026014c7bb80d705fa054a009c5810af60e4418380d31091002658b864f09d619f433b800907ce0e441c783e908a2120c069833f104e212425581ed0af500261f3838b09d619f43349041096215ec17e8d570fb900060048ec10002391c0148ebf089200ac01d8023030a004c01e8fc11d7a010c24c8fd707be260c3a08ec70cd23fdc4c88b3109b62e6a01ecebf1b2e0f040008e47007a008c0c2803b00123b0475f836b005201241db8e111fee065402040138afe008c0c280131c223b0c015804b01f6011a025c0091d8200ec75f91db22221ad401181850026384401580011c8e00a48c280478192365a011c02b004606d40008b268047008c01581b503a600048f9403b893a00ac00087c91a6100ae75f8e6309463afc0048ec106d61124731802b075a3b242c185f68057000472381150052008c3a28f9900c604648cd8ec51d163aec04a87e11d91005e1e084a300f2052435540098012384401d804f002e3b140008e4700463afc24f802b016a100c20e84211d863af40b6873923ad) (ReplayFast.packedGroup 6 0x17dc061c091011638da05ec0c30729005e001850f002e02f487b8117032a02440458005039a0c1c6b581630fbd045e347843a817b005c0019101190a143c045811703460014643808b017a37ec0af87de817b1264418400b817a002c045808f1ace1b4470b4117830a02f4005808d011e02dc0ca80c71d0238fc74886d11b1d031e05e800b011a024408b40179f7e000c6428185017a002c046809108ee1eec00b80c7032a109423381179b2239043688ea0818f10dc08b8f8c802f17dc048808b083e10cc71b4003990a005c001819b083e064c60640c38d1e15c42bb8b1709d2490c3324017802e3b8c0cd8193011a022c7028d63079a00aa00bd0e9000611dc1f140038d1e3ef48748353032602f400180c7018602340458d630d3e37cc0b080171c0d04e642c86450d1504de826848482630604660412d804a2152095c0910116023c20a8cbb0ba504a679d879505a5049e18c8a468247049c0bf82850245049e0f18123063e252a091c4db09f217ac36f4095800e171417186b8812714c40498097012a087432588608243194c248411b837209da08cc5bf19b5045e1c480330a220c9c23389c8819b036488b402586020092050c5751a410096348866b002216fc33386230232073c59a8c530bee1a443a180cd0cd600442df85a703f60284012811702322aa43338623058e073c5a583350b4218747a789d51612046c1928c6b0b59046e34887431f76253c0e785a718a608a4333861d06c239cc0e88267094214ac16841198b4e07ec06686910142009433580110b7e1d0c55485a703f6033434880a1004a19ac00885bf0cbe2af208bc5a703f6033434880a1004a19ac00885bf1f7628da06bcd590ee6233a066c6910cd6168462980d70022169c2df81fb182603348168c18819b314c06b86910cd6306c2d086670c721e040668c1881af035c348874318a62aaa06bc1170d2219ac2d08c53091600442d385bf03f612ec08d8c351872046452980d717e1046e629811b0d2219ac00885bf158d046e3488c530cd6168408b85a703f6122c2f1811b01ae13044be40d786fe44dc06b411b98a612ec08c84c113450466348866b002216fc33386230c3a073c1c98b34822f1a443338623218d04566878f5e8217082c162410986322702082ca150532296a081c635112d03ee2df840481f31b7401f82a880f3141c4b0406f841616ca021c06f123a03ec040805301f2040c492810500860c04348825f058a248448f82ab0231010e07d8103124a04142d9890b01f2010c040805300de24742f180790c6a243c490854f056e19d4484872511a1041607c804300de247403c81fb227e2482081c0f9020a0202021c08100de24742d789250b46247c12f890f0b42010c48d85e300f218d427c87730fa21a1c82489172232242a021c08100de247408180430b460424326891e808702040818115121e014c037891d01f62434490804906522424021824c820701bc48e89210a9e014c04085e301f624942d7863b0092132c1e3890880a70204489810b1242014c48d810300f201bc48e85e30c6a1a5c3be891508621e4461d802b1f7e247a029c913022e243c085807900de247416487d100a60bf4824890a80a701e4037891d0102178c31a89131242140c34b877d0216014c48b8915247a1684334405380f201bc48e89130592014a08bc10b010204544718c7c821701bc48e80810bc601e431a89250b5e428c3d991c91231040e27e891881f7245404080fb0216246c08b88e3020504668a78908822f0204037891d0bc623e403c8915243e1cb4487918d1219042e04080fb0216045448740fb80de24742f185b700f203ec49241158d2601bc48e830104be247c2d381fb0049042e037891d0102178c2db891500f20414492868f021619347df802b06fa12f448b8ea71f7a042431a87770ec63e4446a81fb0c2e2194186410b8b6e0204082892500de24742f180790c6a247c0549151121504262d0848e820b01bc48e85e300f203ee2d786de81e3178c0404079922a01e4037891d01e2247c2d1808081e301e407d892504be03c207dc06f123a03de2d7808080f319cc338806f123a01e449280f7086212fc48b90a30f621e042b1813305461bf207bc0f712120c6c48640f780f224942f9806f123a02045fe892080f303c4338806f123a238c3488fbb04be0c0448b890b123e146c245854d121a0c6c18e82b1121223e433683a103f610c415582c480df01e4037801101e3243c18c890c80f301bc07b8079124a155c4848323063e23e40e7890e81bb143c6b640798b7e01bc87c890f06420c7c47c8405121101be06e891700de249425f891480df03c448985ef01ee143407d806f0056037448b86430d1e01e42d085b9123e0e8c37280f70bde02047a785471212243c1eb890c80f303dc07d868f020a01e42c34105922e00ac040891f074616ac2fb8f3681f716fc25383350c4103c607b80810d1e037448b85e5122a18dc25e850700561dcc2df87d11f52198c328890b209203c2079c64d0b72123a06ec0dd122a03cc07d89130a0e2d6c49240fb9242037449284d501ee03cc04086df094a16dc08681cf0acd03ce49280810bce03ca06ec9150c6e020407c80dd0bb6248207cc91509f6246206ec0f7162e16e448f80090056020406e845d08c2244c28687030a2a)) (q (ReplayFast.packedGroup 6 0x143c2a440b58dc213842b340ad8be200fc10f4091926a14ba047c33518e9023648c84dd1561022e543837f152d022688d8a1a80cb2d4c519401985b62d0200bc00300c9003631b8b8c800b17848654003801a000c00b8347053a00140018017068e0a74046808f01061ec438f8018801b000c00b8347053a003447480830f621c34056855710e900360018017068e0a740068003002e0d1c14e80830f621c7c04440518bb61dca00bc003002e014432d84d50005014631d8002802f208c3d88fed002e2f9444e80030f620144386808b011e155c8f681fb10f20c6c12d85e111e5014600185570e3e2274048805110b10246046808f06360c54158888a80a302340478316802f1ec47f68091011e174c425400d800602440478f2d010500160418ca91945000e09688230006001400b8321011a022c0068859160e1cb4376819109fe21b2006c0050006215417e800d0a8621c2006c0050006005c046808f194a1bac38e8ccf10bd000e00b8321011a022c001819109fe20e2001c6ef0e66000c40b8b07002d000e00b8321000a2154001812d011a022c047865101020a6405a82a90d3a1cc41a4832505fa0acc74c81bb05e5002e17e86c4800b003400b80051532235c09688ad06420234048808b091a0c12002c017011a0244047800b0f321e5c392876f01d2001402884ff193e02dc1908cbf1e0e176c47640b7825a2292028c12d011a023c05b4005802e2154347800b0f321bc40018131025a014445580050d9a22e2028c01700161e5c3b780e90f1204b4046809109fe327c27a860f114a232c19085db0e9d002e42a868f0122023c00580e90bae031c028884481d3023404888db193e2312063c091011e03a2005c091011e157400580c701d3174c5f240c7825a22c446d88e9064213fc14688f280171dc4392812d011a023c00588550122023c2eb80c6802f000c048808f002e1db43c6880b0ba6203200bc003100e02340488c9f10090036001812d011a02440068803100e13cc00b876d0ffe1e3442a800300de2024651880a801b04b40468091001a0c8445584f30eda1e344588855025a02440478ca30bae22bc063c06b10890036282812d011a0244045800d11561da4279400d8a0a21540468091011e329437586ef0aba1ccc279800d00de236478388da801b00341a540c38c6a2622044c08d011e227466788b28033333c44c4005811a022c190850b0321000e42a812d0006001200bc32b011a02442798cd7054900361958884800b001417e8005001a0234048808b1c4e03a474d4005801a0014048808b011e0cf400b801910be21f41958edf1c56227414c8ee50506440a00cc005001a005c19e808d0122022c1948e9f032a38aa00bc08d0122218c44688ad10fe0c6c85487230ede13cc455400d800a023400b8515001a0064431888d10fe0c6c85490eb12ed006600680170a2a0014046808b011e006440e8ccf0d161c84322869d016a222a00cc08d011e04e442f400d801a005c768865119820224046808b220204f417e82b30b66380c4fb87dd11e9003600b8ed1011a023c006801905fa3a3200cc88d011a023c19e887f065e3a3a006c0171da2207428a808d011e1a2c19486410c8a190c747833d038a0d041488e8d1d120b7c0068e5a802f0014046808f002e218c42f8ccf0e3e1cb48c64017802e0244045808f0032223444e80b50e163d0c3c487471131006600b808d011e0c6c189871f0e5a1c843c68018815b022c04788f3016a22c200cc091011e0d2c45985d31161005e00c8017018e02b406180e983324402056c0c7015a030a063c32b2241030e43f832910f902b6045808f05fa384a00cc137002f001400b8243048a03b48214017811a023c74b87b5000a219c74a8537011a022c04788ad149a21c466787210d3a02d447240058122006404580051c6e001400c8c0d1fbe030c25880050116024400c8c0d037a38ac7ef8dff018638d42508016803302b422b80c7003102b6061800501d600643da80e90116023c0de8e15015a439c5a140ad811e022c3da8fdf1bee387464080ad165e12a400b40e981d206c200cc005003103ae8c380c7826e0014046808b1c15030e0dc800518f614b4045809108b238da00cc08b011e388200bc8a906522242002c08d0122023c00c80b1000a005c459889d011a023c66787210ea6030c65388cb09a61fda061c0b1000902de4558ccf112902b67ef864f0a7e12e417680eb1a35006645688e111ca174c3cc8725199e293200bc08d0122022c04784150ea21c74095800b9132333c4584005811a024404788a1117a22ec2e987990e4a333c4474003811a02440478003000a32140058263002e06547494017800a1a3c679850f002d002e347800519e6143c0058bf70d1e005a005c00b0d1e143c00c8549038e210c0614019811602440058c0d037e073400c8e36801702340458137038e073400580191c15002e347800519e6143c0054017a226002e5858548800b0244045808f198200146408137191100168588cc08007022c0478003198242cc8588c8080071a3c0c28c850006005c05b80bd000a10947c38433015a3ec40634005830a022c0028ee3001502f68d28245056a0b2a005cbf71a76002a05bcc85000600ac2fa80bd0d1e014405b8ee319aa1c2205bc185022e02dc0ca80c6822f) (ReplayFast.packedGroup 6 0xec03584068077023c03c803f0be2026c01d808d0055026e00880070b8e039203cc08f01f203ac01580070022026c07e8079152d026e2d085ab24562ad203cc63701be1dcc3e8808f021601ac03c8be1169e1f8c5ce40798c6e11841bc807908320a5c04d8bb48217009c55d40eb804e03ac0048aba81d703f40758a9681fb176c2f28be281d7023c50480f9004e037c31b87730d2e1f443b080eb0b7e2b44611900d09821472075c5f100b62f1409983771402126a047c027157603ac06f85bf0012023c81e8535161e13e407e8637152d03f655287730fa203f43438c2681fb0b64558408f81d6002404780fd18123084260899e811f16fc180869118ea21bc7d4808f0c3a144c34185771f4230141f240fd81d6002407e8a5d174e13044b140fd8112037c07e8aff13d62f4c2f3898506a103f604480df0bca2a5c0c4800c81f3240c5e9850b13e903ae06f80378022001c0408a3314c2022485d402793c6009c06f80811436179c5ad4027804e03e401b85e301061ee439a8b95231a03aa07cc02701be278c2594037804e155c06f8037109e12ca01bc557171e009c04187b90e6a00da013c557004e2aca01bd18d006e2eaa075c5e3006e2eb206fc9b5063a292a025c4d50636012a01bd1ed041623ac8f6820304ba037c01b8b4b23e5037e8f6820b1f76080c17d91f304ba1764159811f161200bc67d83310196151c06f80e981fe05d206fd1bd0672075206cc6371545034686c8006819f073c05885f308ee01cc64b811312bd031e18c881e818b189c109815a816b10bc35f40ad85324702050c011000e0a7200dc50d003611dc15f409588be00aa049c6f50879015e0368815155500f60f289de8007168c2a685e3059e020c01e8fad00ae423c30287b706d21e2c352908b0b1642f422280fd0005004e2dd80128007000c6a2407780063f72030cc630b762e1c030845316f901862dd833507d1017e2608042809f16ec0118bb8807304f40aa4007805600e417e801118be024c01c82fd000e1c241e5809500be013c73e800700c2024c1dd404f809e0b0c81180110cfa1a0408880771b3d017e00383cb0e12024c01c82fd0022017c16190230cfa1a040888c8d00ef172406a8d6d0dc1017e01c805f000e0bf41e0807680bf001c1e5809300c200e417e850d015a017a04ac0070796024c030803905fa0ecc050804f012a1434056c5c90ae615b48df85910991025601c800705fa0ecc050807787961c2400885c900ee033c05a809481430f2c38480110586017c81185c900ee17c406a86e1012b32346d04093800e10bc2d8406180720bf45a3405f892e172201cc00704620b8c6314007800e0acc00891a700be195401c855300c20bf416f82e11fd202842ba86f501aa024c5fd8a3b021a215c0bc8227046d024e01c805f0caa001c00891a700c20b843de8fe880c3154c32a80cb0ef60acc37a855b1476318c41985751ad20a9c049403980be19548d382b30072018404a80cb079232f204ac09500710286312922513da0132030c061012b0bf42e440618caa469c15980cb014100e602f8d950caa469c00382b3182e1b1c62c82e123720f2401c8d2101b100e631582b30071017e159806105960acc02f85c3234e031435c8007012a0b9469040958ef6018602f85c3018a469c62c800700be170c8d380c50d720acc17283c880bf469c003801100be018404a82df015a0b0c06340ada34e017c0038061012a0b7c00880d1015a1e3a068c56f018f03542fb8401078502b602f809505660b2c8d3800705c2166c15d87e70aee151204ad1a700be001c03080c718b1018617e85510b6a1f9c08f910080bf171c2ba85b28073419c1654007800e0bf404a85c7012a00e400382fd0566004432a806122de034491882210b1e017c15980110b920ab40568125163a0772068c2fd0022195416e85c904fe154c84b859e80c300441548061000e00e404a80e9027a0acc02f86550b420bf48d3801101a21bd41e48cff01aa215c4988179048e0c94370808114da2c8c10d40d18566189c06880df246103a602f865505fa469c008896b1f5e050406a8553024a1b8407c40df8caa0acc110873f0b1e20f48d6863081b3004491583c922dd025600382fd234e00443c784c9125e12c2030c7270073001c17e91a70072187432a849500c21e3c0088383178e1512030c577000e0bf401c8655092a18748d380110f1e01842a2869508f901860088c690f1d00e600382fd234e0acc01c8495012a15bc03082dd01b2025400880611ad2001c17e83f50991018600891a7000e00e417e8495012a081c2b7806105860acc17c8d4d01be03b49128631029a319c097878f084e10ac0d183fc81b3166c3184095856600e400382fd012a348201cc061000e0bf48d382b300721b1c5c840398ade15d42ca856f0aea46e411191a70f1e2e042fe4007a34e0acc00880cb000e195483d82f31ad20b1401c80d90b26396206cc655234e032c15980391cb202142644007a34e0acc00880eb05e60bbc328924300c212546a681e70b6a037c06c80ed000e05c40748033176e0ff2075c0eb0b8e0acc08540eb856603ac085c65105ea3f242d940eb85660b141598061234e16d40088d69085a09fc003857d040e03a40198bb712ad001e8d3810b000e3162074c82b0901031e26d860c816f))) (q (q (ReplayFast.packedGroup 6 0x2ec426c8bd08003078c00d800109b2014a000c00100362a0a000c021003600cc1598001047a002c04187b10f02136c01e81cf003e47b454c81fb040640b42b2854b118e03fc143403d824e2972019c0830f6618cc03880028043006c00580830f621e0426d8633052607ec81680210a021dca010c01b0526136c04187b10f0207ec816867300ed006e0f1803d0142196400084db0036022c0108b4b23e6020c3d887811fda0acc1c480790f66000c03589b880430e2401985f30a2202c44a68bbd014e2b9c03d8375004200d415980cb01d1022e01a82b30be60b2c5a580b1188101e62ee854f205a07ec16585d5169501ae27f806b09b22a7a035c96700f2269a01ec0a1000219640f1801b011601ac057803d000101ae00080a10cb2078c00d808b00d617cc6208001041200f601e8bb881170b0406782fb056608f4058808b073e1fa47d5820d101e41148d4408b8162144416184f1236a40445a1401b8002020c3d8878109b617cc2af8947003607ec8168eaa80ef2e244fd8619183900f6449814104c9000603b817f01061ec43c084db000202348164001811e178c045807702fe020c3d8878109b60b3c2af91ed04ba0bec0fd9205042235d466985690002077c01e80930e02444404187b70d4a034c0f88ed88127020c3d8878119a60b3c10c408f811601dc0bf80830f621e0426d808d205a2c82046c1fb23d9022e091807702fe157c8f682e905f6073c3fe407780ee022c07b81e301061edc35288130101022e03b81e301061ec47f68a690d5e290203bc0771421021e8778b1480ef01dc50780f70e5d01fe58c877280ef23fc26c804280d3155c510401f80fe19e400f827308ce01fc33c801f04da441413980ab0fd2092436e80cb0dae01a413c834706aa1a6c02686c32342444c83c8d25088201da00fc67900fe02940438c41003e4182043c467053501fe19a80cb06aa01341ad807f2342115c04e407f8cf602c45a1904d00f70b0c193402d806a00b203cc6350d4101ae10188b6809f1c241f1802a807f2aac5548a85072e2a5201dcfbf155500de31581fe8017178c4ff40058ca21992001c003000a00945304005800a002c55940178c9a1a3c043400b802e000c005806b14360c7c01b40178006005c1958645001603cc2a985b900d600246128a1b007e2a5c5438b01063e085200bc04f1465002e0278a33002e0d1c55a80810fc61f54352800b0076030450d400b8006002c086840501f62a1c2d087f30055013e00182fd000e013c5e18016809f002c0019101027a0bf400382b30b6619440aa8061002f2acc002c00b000601e4328855f0566005c2d9820903560d1c00382fd000a2a2454b8a8705fa0dfc06885f71e05005e00b8a330016000c2af83470ca216cc88082fd027e13440d5804f055200ec37c81711d4e2dcc27c8325022a0c7c50d40058a2217cc0588005012646bc16040799466005e00b86351436292c55b82b100fd005e04080170bc60cac32286351ab20c64525401789ee005c001832b059e0d1c00584f90d1e2a1c002833d016a3dba00bc0170a0e2a5a00bc4030006020400b8aa5011601e42d085a3156a19342478ab109762a5a03cc5e90abe292c18c829f11a9005e41b80810bd2100c1248645011601e400b8a4b0c6a0c643b9874f0c121c5c38e812880f32a5c00185a1162e2ac4032c4d30085013e2f585e31621012e26e802a800b02c42f987bb08ee0fda001cabb000a155c559804b156e2aec001829d01061ec43c084d50116184a025cabb0c76000c002829d01061ec47f6878109aa002c04c8ab6800b2aec040800309aa00ec11f8ab6800700140258abb02fe000c04187b10f02136c027404b957600140bf80830f621e0426d804b009f47b40fd902d185d012e55d800502fe157c005883b156a013c8f983f30095013e55d800500162adc0bf80830f621e0426d902d009207ca025c65504ba47b45ac8171064a3d1a002cab31496012c55d84d521461ec47f6871f00ca2c44617823300f600440028b65009e30b2025c00b039e2adc55d84d521461ebc7a187b70d4a01945588a1b03f2012a027c2fb009d01962ab8aba801f001c007405188c200aa020c37d0055009e31a88188017042c012802700a2042c4da800b00ca01e431a8fbf008228cc5308a1b15620cac2f589c280f302345b04065804e2acc00580df13c601e2005c0410216009c00540418216010412f809b00ca28145b280891759019604785e30216010412f80511f7e026c047863501be29841e780650f85010608580250216026c04780410be6014406f807909ee0f3c34787bb072633b406281648137023c02085f30216009c7dd82fd0ca216cc4a481fb01362a5c054868f018630ac25d822d1841030e15988b51569026e068810a811f009c5594041804e0104559408d84be2eac044cb0722da1caa020c08913d2010406f80810bc618d45588a87156a118c20540898082042c3478fbd004a037c57c80798c6a02045308a3310322ad2020c10b00a23efc4f48a87021601442de80df01861cd403c89b500822c1c519407984be2982028c02b152e135c021403f99ca2ac201dc0891571009e040808f0416009c06f80790076282425385a10b7e23746058ad1186218dc02885db0a461e7c117816f0c0d00ee047820b1ab601e407082c5000e) (ReplayFast.packedGroup 6 0xcc19e4055803e010c019833d2286015473b803301721a7c6dc81631ca101560af81611ca243a46dc405398aa3964027404d8866067a024c0c900962a62007c00f000900f600f8a2a800f007c52e8007006600f454c8699145d00f60198a2f003e000401e863514ba0cac003849d0642001400780f1139a1f0c28a87bb15f100f6000801f000e127452e832115360204079803917ae09c454e4039800217c43478005001e082c08c403787fa439a003c9db000d00ce00082fd0009001e54a8001006e00cc54d8009000e28ba01bc01f01122972019c01f0002297431a855f000a0bf40198b57006e2f22019c01f14ba18d42f18032806f305460e4033979228ba017ca170bd62a6a011c0010456027c31590048037149c49940058002008c003801b0cd216f42d98005008600bc04081fb0012134c010c4791535006e0008023056600cc2d9877b00ba06ac09e8021000e194400d8155042e01842de86a3066a0bfc0c1887722560f92019c001004603440198001004600842ad80a90cfa252411680e2806700040118007056619440198037178605ea01bc6c5004500ce00080d1004500be00080230102006c0178abd000a16cc0fd91f501a22afa017c0010036008c0108a630102001403782a9143a43bc27c8d0f1069009653391f514c9008e012802300362afc02184d3153900960008f65000a165c77a8597000a3b8c0678da68047000401188e3067a160c2fb80051df9008e0008583004600140198025005e17fc49a84590c8d00be0198001004a008c002801b1dfa17e4048802e8067160c01980010046001400d80250bfe2a9c2fd893508b21ca477c4033804600147e88efc805f3c442508bca8047007c00d91b4800b0004012800480433eec00040058002450c068800122860acc192865105e60bc400080050036038c0a885b303ce35348d7910101da01742968036800b000400382b30ca201845e185bf000a19f4400910100722efa00ec01f2285006e00d801f003a450a00dc01b003f0094000401b803a0cf400d801d95ea000200dc00100363a9c021801d058e0d1400f401d8002010c75391ff0039007e19a81c8803b43a45bb401b80021a3c2ce4015802a227c0bb8adb026a116a008c2c304e5002e000802503ad0006052801b0102012401e801105f6002c03080a10c820acc12e91f3003e00040468055009a356444d80d7064a1a4c7ba8cc500e5006e024803d00220bec00585a10042008c02f400b807a012415982fb003e2cd4000c06900e2015400f801b001600740298000803b00f401782fb23da004400f80610bee3b7469780990109002e034803d002200cc050806b0002002c00e406b803601c402a801f00a701ac02940338c8201c402a801f009a014c0108033063618dc2e5407380f6000a035c31b054101a60ba81cf0079017e02f806880ab00f427c81cf0155007e00f80498066029401e804d01b201dc0e7800300f223c4038401f8042007c035803d23da082c000837f03f60374026804300aa024c26981cf00ed007e052800300920fac00f85f3007a004403984b708ee06040a5853d08ce3e0a039c01f009a01c403c802102d60c7403b851900e90126040801f015600f40268049003601c418e874d1a3e1e340008caf015d012603c801f8be600f40088081039e007c679835d00920b040018389177a0fac00d84ef00ed01261af826e808f3a0c2438f56807b00840238079007a01344ba872d01360c841a54047808e037401e804d004218dc0638070808f01c40408083003601cc023810d0002487402440738036001c81e8001011617cc05880491292168405f809b01ce34fc620869503f611dc0d6807306ee0fac711408b8036011e047803d008e014a041c071007a00cc045808301bb01ac283802081070c6419e8083009a0c0c69187c281170cf4041804d01ba037c04582a903d1037e18c804d021a2fe43228d5881bb0cf404184f901ba17cc086894906060b044a685c9182e3bea06ec08b063242ea026c0810bb6006a015c6250b7a1934372802b0df60fe4026901f214e167a02ac05500350366032802081ab168490e848f0ca2034e51c80810b4628da015c3b90055033e1e0802a81970f4401540c588ca00aa061c3b3005503061e9802a816b133c01540379ec2189c01b40ad8c6a0af2023c0ad0652182c30a8046815f09a405040ab80f2142401040a78f1e00aa000c0011595029600080d881430004568409b8002100204cc00108e1024e0008520811f0004498408d80020efa045c0010dc1020e0008b3880f7000484e4079800226f203bc001158901c60008a5680d70004549406980022aba029c001144d00f60008a6c8067000451f402180022a8a00ec5bb0039006e0008ad48027037454c400b927e079c46140018002137c02140018002002c0098abd0aae020487784a51581004e14e80a1003602042ab863301061ec47f68013142229042f3831b14ba1dcc2838a5b086a40f453483eb195e299a009c0830f721cd43db86a509b602840408557004200cc81e85bb00262c047b883e8806701a45f98a508043020c3d78f430f6e1a9426d8b9f1026283a00dc00113e5002e59d800b0002155c4f9400b89aa010c00089e701aa028400d81cf0015006e34986cd207a17dc19a809c801718ec0218b0115f2)) (q (ReplayFast.packedGroup 6 0x19c43e0400f801201bc0088003065602042d085ad00c60254028800f01d9000e00882cf0102002401585a10006020c054807b002e006403780791dc601c435f85ad0146014404240198086022400f80770191000e044863700d2005c4788002802f010c04485e3002e0232008c011006628bc27d8002802302040048033008628bc0088a37002f01bc0644011806600f400883191451004651785a1015a3e4c51c80770081003e004807900de035c2fb809d05c6338a004c0430012005c01b80af005900260408033001204cc00880250532008400c8467066a391403d801d004e01543018e2d1d963ac449481e1001d009e019800902660cd403d8467052e00440008f63096201b402b80bb004609aa00cc0210102009414c800100660024099838d0c0601540878019004e0cac506805b01a5006629880330266311403381630031009e0108239001100860198020804b0004019801d069e1cac7a18d43209228e2010c029013e2332008c0010066004471982ca802f0024099801700b600cc040824b1536178c0448a2f148e0b540848a95015e13e200bc009026601d40188017015e02c431180251a2e0082012c033119900860998020802f00c403a8033001204cc00b80910c460b2c19a88cd0043058c3f54017800e0024099801708ce038404d4017806201d401980090266058c3f580290135003e02281fd01e9002600780330102009400480af002e02c401c861d01ca0074013803b0982008454e8a9b0ac20dca013c0af004e1304045803f06322922013c07b014a17dc7914009809200cc0048a4d01be00940408027153213045534027953218dc18c84f90066027c33e8a3500c20ac401385e3157e25bc57d8046801313e404084d3005e00245238319231a1cb40818a9a805f00bc2638b84805f15ac54a402581020094007803300ea00bc05780a1006a013406a803b028a130403a8033009e38e40e080a51c95013e04480a101aa01d401991ff00ba0cac733403b815e00ec2d18aa8809b39348ff8e6902c243a46d24035805e02bc01a8030805f00bc024c089006f134c039402f89f2009401786370092178c0268299006d013601784d31439012631b80e9143e13e42f38037863e42d2017c4f9006600bc012c025001f003c0578048804b0094004802d81161304044402580660204570802d004a45640048a30804b02040168075006600942608a2e804b0a6400488cd004900b60048081005a03cc01ac4c1017500b65708009006600d456e8645005900d60198ae10c8600b60638ffc804b01ec0a28e6709820292011c097000211bc147823501c6046c2fd80dd012602da00dc08d22aa293a00ccd7b02be3632002c0190009005606880048023395c00240018002008c00880771dc601e41ca804e801700cc2cb4001802201dc7718001000a008c00880771dc601e404c801b0066003c2cb800b01ba00dc06781210a1a21a42a485d101ca03bc3fc8053004a409c1208077011e427c21b80b3147600b402a80150182367200dc005002201dc03c80351cb200cc28f8099009a33cc05980751dc6168404783b5001e165c7ac82cb017a176429f8515003a0c2475280eb003500d600880771dc6013c011c01100ee1c440478023006618fa016c0eb019200c2011c01100ee003a000c00500ee000437180c30dc900460028023011e026c049867d0016039c016819b002100b6019808f0136024c07b8023005a089405585fd0b3100a6049800b0cfe017a011c029004601940444023811e026c0118093001602fc01a803309f20164017ca17145e00bc125825480b3023c04d80230126002c01984f915c2023c04d8093017e00d402c8b190c6e2b643e140598c6e029c1a8807f0e5900d6002867f0cee19f404780b90aa602d403e87dd058600d41d34029811e026c049803309f22a6431b80c501960164043808f0136024c0148254810f021c85d40cb863e2872062c08f0136024c039405996ce2b7c2f38b1a806302240538a16804700cc047809b012619dc018903b019a114c0118598806300cc047809b00ea024c02c80c500623bac0658ee6818b015404080c501e102d60378c24814f0a64040405f8d3e036202ccfcf00bd00d609787188063016405a80a4805702640024025820e043c053800f004a00c419f80330a3d009606d810f020e013c3f7857121a6040401a909f1f05007e00f8024802b007c00a4001803e00ac0004087803e021a00bc017000102ee00f80ba81ef007c8da40f3803e2f5a078c01f21dd03b600f810480b3016400040eb803e159a004c009000103a600f844c81cf007c23940e587260002071c01f0239038600f861e81bf007c47740dd803e1c5206cc01f117d035e3f2800081a3007c16b40cf803e0ff2063c01f15b502fe00f91ae8173483400040b1891e0002057cb17000102ae00f8fd28153007c60840a5803e227a050cfbf0001027e27580008137198c00040998cc20002049c68f000102463278000811f1934000408d803e2992045c01f14bd022600f8a5c810b007c52d4083803e26ba03dc01f067901e62dc800080ef16f40004075803e0aa2039c01f14c501c600f8a6680df16fc000406b803e2842034c01f148101860008009162e2af201dc001162e00ea01bc01f006d001e00389b280bf007c636405d803e) (q (ReplayFast.packedGroup 3 0x1ec15a82a30a3631dc752806b22aa283a000c0430066000c0fd8009000201dc2fb8007001e0b2c00a801d002339ec0af8e52801f010c019805d003a003673d816121d236f2003c033000b1a7c00282ca800300047718033003a165c35f8043001200ac2e180c90096004c00340038022000c195864501020024006800f002e47d400d4017865601dc32285a1158e41a4566400f801200042e1400d80860024037800d0192001a006c01100060cac167807b001201bc77186bf00f21914040802b0b42028c0078a9d14a22a3431b83190a0e17940068051106a1a9c39289d30251003e004802b01460044001832b001e) (ReplayFast.packedGroup 2 0x8033000607ec0024001806600740218001000e0174006400180660024000800b188a0a5403b85fe8003001c00080750066000c0fd80231faa3a940358a0d141e19148aa4007800201d40218033000607ec004807b003a0c242338ee300ee00441658033003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30951 : (runProg 6 (evenMask 217) (s30951,get4 s30951 0) p30951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h55 h63 h64 h76 h80 h84 h90 h93 h94 h99 h106 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5030 u109 109),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5759 u106 106),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6920,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4330 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R (R Z5136 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),Z6056,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3207 126),(R Z7275 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4739 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u90 Z1433 90),(R Z5264 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2360 62),Z6464,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3506,(R Z7746 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4857 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1734,(R (R Z5534 u93 93) u109 109),Z1734,Z1734⟩,⟨(R Z2612 u122 122),Z6755,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4138 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5068 u20 20) u84 84),Z958,Z958⟩,⟨Z1957,(R (R Z5793 u109 109) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6981 u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z269,Z4427,Z269,Z269⟩,⟨(R Z1208 u20 20),(R (R (R (R Z5154 u20 20) u84 84) u106 106) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u44 Z2196 44),Z6152,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3328,Z7371,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),(R (R Z5307 u117 117) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2417 63),(R Z6532 u55 55),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3594,Z7789,Z3594,Z3594⟩⟩,⟨⟨Z696,(R (R Z4881 u76 76) u109 109),Z696,Z696⟩,⟨Z1771,(R Z5610 u106 106),Z1771,Z1771⟩,⟨Z2666,(R Z6832 u99 99),Z2666,Z2666⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4168 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5102 u20 20) u84 84) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R (R Z5863 u117 117) u120 120),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7062,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4564 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2246 44),Z6248,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4804 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5434,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2489 80),(R Z6604 u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1827 44),Z5691,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6858,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4200 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1108,Z1108⟩,⟨Z2042,Z5988,Z2042,Z2042⟩,⟨Z3115,(R Z7208 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z326 71),(R Z4659 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5222 u93 93),Z1375,Z1375⟩,⟨(R u44 Z2262 44),Z6392,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3430,(R Z7659 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u44 Z555 44),(R Z4829 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1654 u94 94),(R Z5482 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2576,Z6713,Z2576,Z2576⟩,Z3710⟩,⟨⟨(R u1 Z814 1),Z4991,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5727 u109 109),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2781 62),(R Z6891 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4099,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),(R Z5038 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R (R (R Z5765 u106 106) u109 109) u120 120),Z1928,Z1928⟩,⟨(R Z2904 u64 64),Z6926,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z194,(R Z4356 u117 117),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5141 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7320,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1458,(R (R Z5273 u106 106) u117 117),Z1458,Z1458⟩,⟨(R u62 Z2367 62),Z6484,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,(R (R Z7752 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z661,(R (R Z4862 u76 76) u106 106),Z661,Z661⟩,⟨Z1739,(R (R (R Z5547 u93 93) u106 106) u117 117),Z1739,Z1739⟩,⟨Z2633,Z6761,Z2633,Z2633⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4144 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5088 u20 20) u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,(R (R Z5819 u109 109) u117 117),Z1962,Z1962⟩,⟨(R u121 Z2960 121),(R Z6999 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,Z4435,Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5159 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,Z6184,Z2207,Z2207⟩,⟨Z3341,Z7510,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1557 63),(R Z5419 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2449 u109 109),(R Z6548 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3613,(R Z7801 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4904 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1789,Z5623,Z1789,Z1789⟩,⟨Z2671,(R Z6840 u28 28),Z2671,Z2671⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5878,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7107,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4578 u106 106) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5180 u20 20) u84 84) u120 120),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2250 44),Z6264,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3386,(R (R Z7596 u28 28) u55 55),Z3386,Z3386⟩⟩,⟨⟨Z515,(R (R Z4809 u76 76) u117 117),Z515,Z515⟩,⟨(R (R Z1628 u28 28) u64 64),Z5441,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6632 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3651⟩,⟨⟨(R u80 Z794 80),(R Z4929 u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1831,(R Z5699 u120 120),Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6866 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z2052,(R Z6004 u99 99),Z2052,Z2052⟩,⟨(R (R Z3121 u108 108) u122 122),Z7246,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4679 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1381,(R Z5228 u93 93),Z1381,Z1381⟩,⟨Z2297,(R Z6409 u28 28),Z2297,Z2297⟩,⟨Z3447,Z7702,Z3447,Z3447⟩⟩,⟨⟨Z606,(R Z4836 u76 76),Z606,Z606⟩,⟨(R u1 Z1668 1),(R Z5509 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z6720,Z2586,Z2586⟩,Z3733⟩,⟨⟨(R u65 Z843 65),(R Z5002 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5735 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4122 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5060 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5772 u106 106),Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4387 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6104,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z7335,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u61 61),(R (R Z5289 u109 109) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),(R Z6496 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,(R (R Z7767 u28 28) u55 55),Z3545,Z3545⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4866 u76 76) u106 106),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1754,(R (R Z5561 u93 93) u109 109),Z1754,Z1754⟩,⟨Z2646,Z6773,Z2646,Z2646⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z5093 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1968,(R (R Z5833 u109 109) u117 117),Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7017 u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z293,(R Z4455 u117 117),Z293,Z293⟩,⟨(R u57 Z1248 57),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6200,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3355,Z7537,Z3355,Z3355⟩⟩,⟨⟨Z436,(R (R Z4780 u76 76) u117 117),Z436,Z436⟩,⟨(R u63 Z1568 63),(R (R Z5423 u93 93) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6572,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3617,(R Z7825 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4909 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z5663 u106 106),Z1819,Z1819⟩,⟨Z2678,(R Z6846 u28 28),Z2678,Z2678⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1081,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1081,Z1081⟩,⟨(R u71 Z2012 71),(R Z5950 u55 55),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z7140,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4594,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,(R (R Z5185 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u44 Z2254 44),Z6284,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3413,(R Z7615 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z538,(R (R Z4814 u76 76) u93 93),Z538,Z538⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5464 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z6656,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨(R u80 Z804 80),Z4960,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u44 Z1835 44),(R Z5708 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2741 u55 55) u61 61),Z6876,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4227,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5128 u20 20) u84 84) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,Z6024,Z2057,Z2057⟩,⟨(R u62 Z3192 62),(R Z7255 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z334,Z4686,Z334,Z334⟩,⟨Z1389,(R Z5237 u106 106),Z1389,Z1389⟩,⟨(R Z2318 u61 61),(R Z6424 u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3458,(R Z7713 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z4842 u76 76),Z618,Z618⟩,⟨(R u65 Z1695 65),(R Z5514 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z6739,Z2598,Z2598⟩,Z3741⟩,⟨⟨(R u65 Z851 65),(R Z5009 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R Z5744 u120 120),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z6900 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4132 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),(R (R Z5064 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1950,(R (R Z5779 u106 106) u117 117),Z1950,Z1950⟩,⟨(R u57 Z2947 57),(R Z6975 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4407 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1197,Z1197⟩,⟨(R u44 Z2151 44),(R Z6132 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3318,(R Z7343 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1504 62),(R Z5299 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2404 63),(R Z6508 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3575,(R Z7775 u55 55),Z3575,Z3575⟩⟩,⟨⟨Z683,(R (R Z4873 u76 76) u120 120),Z683,Z683⟩,⟨Z1761,(R Z5588 u106 106),Z1761,Z1761⟩,⟨(R Z2662 u99 99),(R Z6811 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3809⟩⟩,⟨⟨⟨Z35,(R (R (R Z4159 u20 20) u84 84) u109 109),Z35,Z35⟩,⟨Z1046,(R (R Z5097 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1973,(R Z5854 u120 120),Z1973,Z1973⟩,⟨Z3018,Z7042,Z3018,Z3018⟩⟩,⟨⟨Z297,(R Z4523 u109 109),Z297,Z297⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2241 u99 99),Z6224,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z462,(R Z4800 u76 76),Z462,Z462⟩,⟨Z1585,(R Z5429 u93 93),Z1585,Z1585⟩,⟨(R (R Z2478 u16 16) u64 64),Z6592,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3632⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u44 Z1823 44),(R Z5670 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2694,Z6851,Z2694,Z2694⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4195,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1100,(R (R Z5115 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z5968,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7155 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4627 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5208 u93 93),Z1369,Z1369⟩,⟨(R u44 Z2258 44),Z6360,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3424,(R (R Z7645 u28 28) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u80 Z1642 80),(R Z5471 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2547 121),Z6684,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R u80 Z808 80),(R Z4973 u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1856,(R (R Z5713 u106 106) u117 117),Z1856,Z1856⟩,⟨Z2772,Z6887,Z2772,Z2772⟩,Z3886⟩⟩,⟨⟨⟨Z163,(R Z4243 u120 120),Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5132 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,Z6036,Z2069,Z2069⟩,⟨(R u126 Z3197 126),Z7262,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,(R Z5254 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R Z6448 u55 55),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,(R (R Z4849 u76 76) u106 106),Z625,Z625⟩,⟨Z1723,(R (R Z5524 u93 93) u109 109),Z1723,Z1723⟩,⟨(R Z2607 u122 122),Z6745,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3756⟩,⟨⟨Z859,(R Z5015 u106 106),Z859,Z859⟩,⟨(R Z1919 u109 109),(R (R Z5753 u106 106) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6906,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4071,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),(R (R Z5032 u109 109) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1924,(R (R Z5761 u106 106) u109 109),Z1924,Z1924⟩,⟨Z2897,(R Z6922 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R Z190 u84 84),Z4334,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6060,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7276 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4741 u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5265 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2362 62),(R Z6468 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3517,(R (R Z7747 u28 28) u55 55),Z3517,Z3517⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4859 u76 76) u106 106),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1735,(R (R Z5539 u93 93) u120 120),Z1735,Z1735⟩,⟨Z2613,Z6756,Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4139 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R (R Z5069 u20 20) u84 84) u117 117),Z961,Z961⟩,⟨Z1959,(R Z5794 u109 109),Z1959,Z1959⟩,⟨(R u121 Z2957 121),Z6983,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z270,(R Z4430 u106 106),Z270,Z270⟩,⟨Z1210,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1210,Z1210⟩,⟨(R u44 Z2198 44),Z6160,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1520 62),(R Z5308 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2423,(R Z6533 u28 28),Z2423,Z2423⟩,⟨Z3595,(R Z7796 u55 55),Z3595,Z3595⟩⟩,⟨⟨(R Z703 u94 94),(R Z4884 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,(R (R Z5613 u106 106) u117 117),Z1773,Z1773⟩,⟨Z2667,Z6836,Z2667,Z2667⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4170 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5103 u20 20) u84 84) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5866 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7083,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4568 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2247 44),Z6252,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3382,(R Z7592 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4805 u76 76) u109 109),Z493,Z493⟩,⟨(R Z1604 u127 127),(R Z5435 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2490 80),Z6612,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3645⟩,⟨⟨(R u71 Z749 71),Z4924,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨(R (R Z2715 u84 84) u120 120),Z6860,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4203,Z88,Z88⟩,⟨Z1112,(R (R Z5120 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2044,(R Z5992 u28 28),Z2044,Z2044⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7217 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4660 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R Z5224 u93 93),Z1376,Z1376⟩,⟨(R u44 Z2264 44),(R Z6400 u55 55),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3441,(R Z7695 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4830 u76 76) u109 109),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1659,(R (R Z5484 u109 109) u117 117),Z1659,Z1659⟩,⟨Z2581,Z6715,Z2581,Z2581⟩,Z3713⟩,⟨⟨(R u1 Z817 1),(R Z4992 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5728 u109 109) u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2783 62),Z6892,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4107 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R (R Z5051 u117 117) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1929,(R (R Z5766 u106 106) u109 109),Z1929,Z1929⟩,⟨(R u57 Z2933 57),(R Z6931 u55 55),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4359 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5142 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z6084,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R (R Z5274 u106 106) u120 120),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6488,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3527,(R (R (R Z7753 u28 28) u55 55) u99 99),Z3527,Z3527⟩⟩,⟨⟨Z669,(R (R Z4863 u76 76) u106 106),Z669,Z669⟩,⟨Z1741,(R (R (R Z5548 u93 93) u106 106) u120 120),Z1741,Z1741⟩,⟨(R Z2634 u55 55),Z6762,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4146 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z5089 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R (R Z5820 u109 109) u120 120),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7003,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,(R Z4439 u109 109),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5160 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2228,Z6188,Z2228,Z2228⟩,⟨Z3351,Z7513,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4774 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R Z5420 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6552 u28 28),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3614,Z7810,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4906 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,(R Z5626 u109 109),Z1790,Z1790⟩,⟨Z2672,(R (R Z6841 u28 28) u99 99),Z2672,Z2672⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7119,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4579 u106 106) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5181 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2251 44),(R Z6268 u99 99),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3388,Z7603,Z3388,Z3388⟩⟩,⟨⟨Z518,(R (R Z4810 u76 76) u120 120),Z518,Z518⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5444 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2507,(R Z6636 u99 99),Z2507,Z2507⟩,Z3661⟩,⟨⟨(R u80 Z798 80),Z4935,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u44 Z1832 44),Z5700,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2729,(R Z6867 u99 99),Z2729,Z2729⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4218,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5124 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7248 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4680 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1384,(R (R Z5231 u93 93) u117 117),Z1384,Z1384⟩,⟨Z2306,(R Z6412 u28 28),Z2306,Z2306⟩,⟨Z3451,Z7703,Z3451,Z3451⟩⟩,⟨⟨Z609,(R (R Z4839 u76 76) u106 106),Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R Z5511 u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z6725,Z2589,Z2589⟩,Z3735⟩,⟨⟨(R u65 Z845 65),(R Z5004 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4124 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5061 u20 20) u84 84),Z917,Z917⟩,⟨Z1943,(R Z5774 u106 106),Z1943,Z1943⟩,⟨(R u57 Z2940 57),(R Z6972 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4390 u93 93) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5146 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),Z6120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3306 126),Z7337,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R (R (R Z4757 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨(R Z1471 u61 61),(R Z5294 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2396 u106 106) u109 109),Z6497,(R (R Z2396 u106 106) u109 109),(R (R Z2396 u106 106) u109 109)⟩,⟨Z3550,(R (R Z7768 u28 28) u55 55),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z679 80),(R Z4869 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1757,Z1757⟩,⟨Z2657,Z6794,Z2657,Z2657⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4154 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1032,Z1032⟩,⟨Z1969,(R Z5843 u117 117),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7020 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R Z4459 u120 120),Z294,Z294⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2238 u108 108),(R Z6208 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7538 u55 55),Z3357,Z3357⟩⟩,⟨⟨Z440,(R (R Z4781 u76 76) u120 120),Z440,Z440⟩,⟨(R u63 Z1571 63),(R Z5424 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2454,(R Z6576 u99 99),Z2454,Z2454⟩,⟨Z3618,(R (R Z7826 u55 55) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u44 Z1820 44),(R (R Z5664 u106 106) u109 109),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2680,(R (R Z6847 u28 28) u55 55),Z2680,Z2680⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4182 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5956,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R Z7144 u55 55),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4610 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2255 44),(R Z6292 u55 55),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3415,(R Z7616 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1637,(R Z5466 u106 106),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4966 u93 93),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u44 Z1836 44),(R (R Z5709 u106 106) u109 109),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z6877 u55 55),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R Z1128 u94 94),(R (R Z5129 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2058,(R Z6028 u55 55),Z2058,Z2058⟩,⟨(R u62 Z3193 62),(R (R Z7256 u28 28) u55 55),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4711 u117 117) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,Z5245,Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z6428,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3489,(R Z7715 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z4843 u76 76),Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6740,Z2599,Z2599⟩,Z3752⟩,⟨⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R (R Z5747 u117 117) u120 120),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4134 u20 20) u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,(R (R Z5780 u106 106) u120 120),Z1951,Z1951⟩,⟨(R (R u57 Z2948 57) u61 61),Z6976,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z247,(R (R Z4408 u93 93) u117 117),Z247,Z247⟩,⟨(R Z1203 u20 20),(R (R (R Z5151 u20 20) u84 84) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2161,Z6136,Z2161,Z2161⟩,⟨Z3319,(R Z7356 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1509 62),(R Z5300 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2407 63),Z6512,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3579,(R Z7779 u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u80 Z689 80),(R Z4874 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1762 u106 106),Z5589,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2663 u99 99),Z6818,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1047,Z1047⟩,⟨Z1974,Z5855,Z1974,Z1974⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7043 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z298,(R Z4539 u117 117),Z298,Z298⟩,⟨(R u121 Z1277 121),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2243 44),(R Z6232 u55 55),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z464 u26 26),(R Z4801 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1600 u93 93),Z5431,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2482,Z6596,Z2482,Z2482⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,Z5673,Z1824,Z1824⟩,⟨Z2695,Z6854,Z2695,Z2695⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R (R Z5116 u20 20) u84 84),Z1101,Z1101⟩,⟨(R Z2024 u99 99),Z5976,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7176,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4635 u109 109) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,Z5209,Z1370,Z1370⟩,⟨(R u44 Z2259 44),Z6368,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3425,(R Z7650 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z545,(R (R (R Z4823 u76 76) u93 93) u120 120),Z545,Z545⟩,⟨(R u80 Z1649 80),(R Z5473 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),(R Z6688 u55 55),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4977 u93 93),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1857,(R (R Z5714 u106 106) u120 120),Z1857,Z1857⟩,⟨(R u62 Z2774 62),Z6888,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4248,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5133 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z6040,Z2074,Z2074⟩,⟨(R u126 Z3198 126),(R Z7264 u55 55),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4736 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1421 90),(R Z5255 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),Z6452,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3501,(R Z7739 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z626,(R Z4850 u76 76),Z626,Z626⟩,⟨Z1724,(R Z5526 u93 93),Z1724,Z1724⟩,⟨(R Z2608 u122 122),(R Z6747 u55 55),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3759⟩,⟨⟨Z864,(R (R Z5017 u106 106) u117 117),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5754 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6909,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4083 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R Z5033 u109 109) u120 120),Z897,Z897⟩,⟨Z1925,(R (R Z5762 u106 106) u109 109),Z1925,Z1925⟩,⟨(R (R Z2899 u55 55) u64 64),Z6924,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4339 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5139 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2081 u120 120),Z6068,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z3230 63),(R (R Z7277 u55 55) u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4743 u76 76) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1449,(R Z5268 u106 106),Z1449,Z1449⟩,⟨(R u62 Z2364 62),Z6472,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,(R (R Z7749 u28 28) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z652,(R (R (R Z4860 u76 76) u106 106) u109 109),Z652,Z652⟩,⟨Z1736,(R (R Z5542 u93 93) u106 106),Z1736,Z1736⟩,⟨Z2623,(R Z6757 u99 99),Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4140 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1960,Z5800,Z1960,Z1960⟩,⟨(R u121 Z2958 121),Z6990,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,(R Z4431 u106 106),Z287,Z287⟩,⟨Z1222,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1222,Z1222⟩,⟨Z2200,(R Z6168 u55 55),Z2200,Z2200⟩,⟨Z3335,Z7503,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5310 u120 120),Z1553,Z1553⟩,⟨Z2434,(R Z6536 u28 28),Z2434,Z2434⟩,⟨Z3596,(R Z7798 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z705,(R Z4887 u76 76),Z705,Z705⟩,⟨Z1787,(R Z5615 u106 106),Z1787,Z1787⟩,⟨Z2668,Z6837,Z2668,Z2668⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4171 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z5869 u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7084,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4575 u106 106) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5176 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2248 44),(R Z6256 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4806 u76 76),Z503,Z503⟩,⟨(R (R Z1605 u93 93) u127 127),Z5436,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2495 80),Z6620,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3647⟩,⟨⟨(R u71 Z751 71),Z4925,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1829 44),(R Z5695 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2716 u84 84),Z6861,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4212,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R (R Z5121 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨(R Z3119 u122 122),Z7227,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4663 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1377,(R (R Z5225 u93 93) u106 106),Z1377,Z1377⟩,⟨(R u44 Z2266 44),Z6404,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3443,Z7699,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4831 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z5485 u109 109) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6717,Z2582,Z2582⟩,Z3725⟩,⟨⟨(R u1 Z823 1),(R Z4994 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1867 u99 99),(R (R Z5729 u109 109) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2786 62),Z6893,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4111 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R (R Z5058 u20 20) u84 84),Z909,Z909⟩,⟨Z1931,(R Z5769 u106 106),Z1931,Z1931⟩,⟨(R u57 Z2935 57),Z6950,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5143 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7333 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1464,(R Z5275 u106 106),Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z6492 u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,(R Z7757 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z670,(R (R (R Z4864 u76 76) u106 106) u117 117),Z670,Z670⟩,⟨Z1744,(R (R Z5551 u93 93) u109 109),Z1744,Z1744⟩,⟨(R Z2635 u55 55),(R Z6763 u55 55),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4148 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R (R Z5090 u20 20) u84 84),Z969,Z969⟩,⟨Z1965,(R (R Z5829 u109 109) u120 120),Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z7007,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,Z4443,Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2234,Z6192,Z2234,Z2234⟩,⟨Z3352,Z7520,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z4775 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R (R Z5421 u93 93) u106 106),Z1564,Z1564⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6560 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3615,(R Z7821 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R (R Z5629 u109 109) u120 120),Z1791,Z1791⟩,⟨Z2674,(R Z6843 u28 28),Z2674,Z2674⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R Z5926 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7126,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4582 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u44 Z2252 44),Z6272,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3390,(R Z7604 u55 55),Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z4811 u76 76),Z519,Z519⟩,⟨(R (R Z1630 u16 16) u64 64),Z5452,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6644 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨(R u80 Z799 80),(R Z4952 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u44 Z1833 44),(R (R Z5702 u117 117) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2738,(R (R Z6868 u55 55) u99 99),Z2738,Z2738⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5125 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨(R u62 Z3190 62),(R (R Z7250 u28 28) u99 99),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4683 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1387,(R Z5233 u93 93),Z1387,Z1387⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3452,(R Z7704 u55 55),Z3452,Z3452⟩⟩,⟨⟨Z612,(R Z4840 u76 76),Z612,Z612⟩,⟨(R u65 Z1692 65),(R Z5512 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z6737,Z2590,Z2590⟩,Z3738⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z5739 u117 117),Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z6898,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4130 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5062 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1948,(R (R Z5776 u106 106) u120 120),Z1948,Z1948⟩,⟨(R u57 Z2941 57),Z6973,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4391 u93 93) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5148 u20 20) u84 84) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6124,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7338,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u61 61),(R Z5295 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3572,(R Z7769 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R Z4871 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1759 u106 106),(R (R (R Z5563 u93 93) u109 109) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2660 u99 99),Z6795,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4156 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5095 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1971,(R Z5844 u120 120),Z1971,Z1971⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7024,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,Z4478,Z295,Z295⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6212,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3359,(R Z7547 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z453,(R Z4782 u76 76),Z453,Z453⟩,⟨Z1574,(R Z5426 u93 93),Z1574,Z1574⟩,⟨Z2456,Z6580,Z2456,Z2456⟩,⟨Z3619,(R Z7830 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1821,(R Z5666 u106 106),Z1821,Z1821⟩,⟨Z2683,Z6848,Z2683,Z2683⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4183 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1087,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1087,Z1087⟩,⟨(R u71 Z2018 71),Z5960,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z7145 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2256 44),Z6352,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3420,Z7634,Z3420,Z3420⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4817 u76 76) u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u80 Z1638 80),(R (R Z5469 u106 106) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),(R Z6672 u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4967 u93 93),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1837,(R Z5710 u106 106),Z1837,Z1837⟩,⟨(R Z2744 u61 61),Z6884,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3884⟩⟩,⟨⟨⟨Z156,(R Z4239 u117 117),Z156,Z156⟩,⟨Z1129,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1129,Z1129⟩,⟨Z2061,Z6029,Z2061,Z2061⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7258 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4712 u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R Z5248 u106 106),Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6432,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3491,(R (R Z7734 u28 28) u99 99),Z3491,Z3491⟩⟩,⟨⟨Z621,(R (R Z4846 u76 76) u120 120),Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5519 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z6741 u99 99),Z2602,Z2602⟩,Z3754⟩,⟨⟨(R u65 Z854 65),(R (R Z5013 u106 106) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨(R (R Z2821 u117 117) u120 120),Z6903,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R Z5066 u20 20) u84 84),Z943,Z943⟩,⟨Z1954,(R (R (R Z5783 u106 106) u117 117) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2954 121),Z6979,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z267,(R (R Z4411 u93 93) u120 120),Z267,Z267⟩,⟨(R Z1205 u20 20),(R (R (R Z5152 u20 20) u84 84) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,(R Z6144 u99 99),Z2189,Z2189⟩,⟨Z3322,(R Z7360 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1510 62),(R Z5303 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2413 63),Z6516,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3589,(R Z7780 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4876 u76 76) u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1763 u106 106),(R Z5600 u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2664 u99 99),Z6830,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4162 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1049,Z1049⟩,⟨Z1975,(R (R Z5857 u117 117) u120 120),Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z7044,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4543 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u90 Z1316 90),(R (R Z5172 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2244 44),Z6240,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z472 90),(R Z4802 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5432,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),(R Z6597 u55 55),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3641⟩,⟨⟨(R u71 Z745 71),(R (R Z4919 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z5678,Z1825,Z1825⟩,⟨Z2700,(R Z6855 u55 55),Z2700,Z2700⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4197 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1103,Z1103⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z3104,Z7203,Z3104,Z3104⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4636 u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,Z5213,Z1372,Z1372⟩,⟨(R u44 Z2260 44),Z6380,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3427,(R (R Z7651 u28 28) u55 55),Z3427,Z3427⟩⟩,⟨⟨Z548,(R Z4826 u76 76),Z548,Z548⟩,⟨(R u80 Z1651 80),Z5479,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2556 u117 117),(R Z6708 u55 55),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3696⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4979,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1860,(R Z5715 u106 106),Z1860,Z1860⟩,⟨(R u62 Z2777 62),Z6889,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4315 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u120 120),Z6048,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7265 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4737 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1424 90),Z5256,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),(R Z6456 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3503,(R (R Z7740 u28 28) u55 55),Z3503,Z3503⟩⟩,⟨⟨(R Z646 u93 93),(R Z4854 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1726,(R (R Z5529 u93 93) u120 120),Z1726,Z1726⟩,⟨(R Z2610 u122 122),Z6753,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3763⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5018 u106 106) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5756 u106 106),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6910 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4091 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z899 90),(R Z5034 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1926,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1926,Z1926⟩,⟨(R (R Z2900 u55 55) u64 64),(R Z6925 u99 99),(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4340 u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),(R Z6076 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R Z7292 u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4749 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1455,(R Z5270 u106 106),Z1455,Z1455⟩,⟨(R u62 Z2365 62),Z6476,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3521,(R (R Z7751 u28 28) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R Z4861 u76 76) u106 106),Z657,Z657⟩,⟨Z1738,(R (R (R Z5543 u93 93) u106 106) u109 109),Z1738,Z1738⟩,⟨Z2629,Z6759,Z2629,Z2629⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R (R Z5071 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,(R Z5818 u109 109),Z1961,Z1961⟩,⟨(R u121 Z2959 121),(R Z6995 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,Z4434,Z288,Z288⟩,⟨(R Z1229 u84 84),(R (R Z5158 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,Z6172,Z2206,Z2206⟩,⟨Z3339,(R Z7505 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4769 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,(R Z5418 u93 93),Z1554,Z1554⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6544 u28 28) u99 99),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3610,(R Z7800 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5617 u109 109),Z1788,Z1788⟩,⟨Z2669,(R Z6839 u28 28),Z2669,Z2669⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4172 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R (R Z5105 u20 20) u84 84) u93 93) u106 106),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5874,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4576 u106 106) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5178 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2249 44),Z6260,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3385,(R Z7595 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z514,(R Z4807 u76 76),Z514,Z514⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u80 Z2500 80),(R Z6628 u55 55),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3649⟩,⟨⟨(R u80 Z788 80),Z4926,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1830,Z5696,Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6864 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4214 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R (R Z5122 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2048,Z6000,Z2048,Z2048⟩,⟨(R (R Z3120 u108 108) u122 122),Z7239,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4668,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R (R Z5227 u93 93) u109 109),Z1379,Z1379⟩,⟨(R u44 Z2267 44),Z6408,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3446,Z7700,Z3446,Z3446⟩⟩,⟨⟨Z605,(R (R Z4834 u76 76) u117 117),Z605,Z605⟩,⟨(R u1 Z1666 1),(R Z5491 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z6719,Z2585,Z2585⟩,Z3729⟩,⟨⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5734 u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2787 62),(R Z6894 u99 99),(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4121 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1936,(R (R Z5770 u106 106) u117 117),Z1936,Z1936⟩,⟨(R u57 Z2936 57),Z6957,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4379 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z6100 u55 55),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3302 126),Z7334,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1469 u61 61),(R (R Z5288 u109 109) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2390 126),(R Z6493 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z7761 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z4865 u76 76) u106 106) u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1750,(R (R Z5560 u93 93) u109 109),Z1750,Z1750⟩,⟨Z2643,Z6767,Z2643,Z2643⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1023,Z1023⟩,⟨Z1966,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z7008 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,Z4447,Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5163 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6196 u28 28),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3353,(R Z7532 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R Z4777 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R Z5422 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2452 u127 127),(R (R Z6568 u28 28) u55 55),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3616,(R Z7824 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4908 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5653 u106 106),Z1818,Z1818⟩,⟨Z2677,(R Z6845 u28 28),Z2677,Z2677⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z5934,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3047 121),(R Z7128 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4584 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2253 44),Z6276,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3412,(R Z7613 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z535,(R (R Z4813 u76 76) u93 93),Z535,Z535⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5456 u109 109),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R (R Z6652 u55 55) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u80 Z800 80),Z4953,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1834,(R Z5705 u120 120),Z1834,Z1834⟩,⟨(R (R Z2740 u55 55) u61 61),Z6875,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2056,Z6020,Z2056,Z2056⟩,⟨(R u62 Z3191 62),(R Z7254 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4684 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,Z5235,Z1388,Z1388⟩,⟨(R Z2316 u61 61),Z6420,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3456,(R Z7705 u99 99),Z3456,Z3456⟩⟩,⟨⟨Z615,(R (R Z4841 u76 76) u109 109),Z615,Z615⟩,⟨(R u65 Z1694 65),(R (R Z5513 u93 93) u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6738 u28 28),Z2596,Z2596⟩,Z3739⟩,⟨⟨(R u65 Z849 65),Z5006,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R Z5740 u120 120),Z1885,Z1885⟩,⟨(R u126 Z2815 126),Z6899,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4131 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1949,(R Z5777 u106 106),Z1949,Z1949⟩,⟨(R u57 Z2945 57),Z6974,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z1182,Z1182⟩,⟨(R u44 Z2147 44),Z6128,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3317,Z7340,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1473 u61 61),Z5296,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z6504,Z2402,Z2402⟩,⟨Z3574,Z7774,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4872 u76 76) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1760 u106 106),(R (R (R Z5581 u93 93) u117 117) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R Z6808 u28 28),Z2661,Z2661⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4157 u20 20) u84 84) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5096 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1972,(R (R Z5847 u117 117) u120 120),Z1972,Z1972⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7026 u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,Z4486,Z296,Z296⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6216,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4799 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1584,(R (R Z5427 u93 93) u117 117),Z1584,Z1584⟩,⟨(R u44 Z2459 44),Z6584,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3620,(R (R Z7832 u55 55) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4914 u20 20) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1822,(R (R Z5669 u106 106) u120 120),Z1822,Z1822⟩,⟨(R Z2690 u20 20),(R Z6849 u99 99),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4184 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5964,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),(R Z7153 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4623 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1368,Z1368⟩,⟨(R u44 Z2257 44),Z6356,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3422,Z7641,Z3422,Z3422⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u80 Z1640 80),(R (R Z5470 u106 106) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2542 121),Z6680,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4969 u93 93) u106 106),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u44 Z1838 44),(R Z5711 u106 106),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6885,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4240 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5131 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z6032,Z2067,Z2067⟩,⟨(R u126 Z3195 126),Z7260,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,Z5252,Z1392,Z1392⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3498,(R Z7736 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z623,(R Z4847 u76 76),Z623,Z623⟩,⟨Z1712,(R (R Z5522 u93 93) u106 106),Z1712,Z1712⟩,⟨Z2605,Z6743,Z2605,Z2605⟩,Z3755⟩,⟨⟨(R u65 Z856 65),(R Z5014 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,(R Z5750 u120 120),Z1898,Z1898⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6905,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z5067 u20 20) u84 84),Z954,Z954⟩,⟨Z1956,(R (R Z5792 u109 109) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z6980,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z268,(R Z4416 u93 93),Z268,Z268⟩,⟨(R Z1207 u20 20),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2194 44),Z6148,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),(R Z5304 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2415 63),Z6524,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3591,(R (R Z7781 u55 55) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1764 u106 106),(R Z5608 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2665 u99 99),Z6831,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4166 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,(R (R Z5100 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1976,(R Z5860 u120 120),Z1976,Z1976⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4554 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 Z1317 90),(R (R Z5173 u20 20) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2245 44),Z6244,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3378,(R (R Z7590 u28 28) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4803 u76 76) u106 106),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5433 u106 106),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2488,(R Z6600 u55 55),Z2488,Z2488⟩,Z3642⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1826 44),(R Z5685 u109 109),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2706,(R Z6856 u99 99),Z2706,Z2706⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4199 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5118 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨Z3106,Z7204,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z325 71),(R Z4642 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,Z5215,Z1373,Z1373⟩,⟨(R u44 Z2261 44),Z6384,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3428,Z7654,Z3428,Z3428⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4828 u76 76) u106 106),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u80 Z1652 80),(R Z5481 u109 109),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2560,(R Z6712 u55 55),Z2560,Z2560⟩,Z3708⟩,⟨⟨Z811,(R Z4981 u106 106),Z811,Z811⟩,⟨Z1863,(R Z5725 u109 109),Z1863,Z1863⟩,⟨(R u62 Z2780 62),Z6890,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4319,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2078,Z6052,Z2078,Z2078⟩,⟨(R u126 Z3202 126),(R Z7273 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4738 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R Z5260 u109 109),Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z6460,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3505,(R (R Z7741 u28 28) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4855 u76 76) u117 117),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1729,(R Z5530 u93 93),Z1729,Z1729⟩,⟨(R Z2611 u122 122),(R Z6754 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3775⟩,⟨⟨(R Z887 u20 20),(R Z5019 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5757 u106 106) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6911,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30951 ok30951)
