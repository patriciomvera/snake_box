import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35454 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 6493974572352735019030) (lf 90117)) (node (lf 15235080355) (lf 119853881704472) (lf 1044957173300052048) (lf 15235080355)) (node (lf 58829979639883) (lf 8486457142587358347328) (lf 58829979639883) (lf 58829979639883)) (node (lf 127008828350631) (lf 693635708220506120) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 900814488306286603) (lf 891797394520850458) (lf 42334217805837)) (node (lf 95119232770189) (lf 7822338307344378200092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 8486529206778466173004) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 11408850952) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1117002667811340360) (lf 127554355396644) (lf 10403111059)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 138003608223752) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 6125012663782550487052) (lf 3514795) (lf 3514795))) (node (node (lf 85835946946058649289785356) (lf 1035913683047514136) (lf 999895880608448560) (lf 85835946946058649289785356)) (node (lf 46734412128261) (lf 1035927976967716918) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690051105) (lf 1130525563401519142) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522875) (lf 82473304375316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597575) (lf 3383707) (lf 792716003695263766) (lf 1597575)) (node (lf 1026915284114751620) (lf 774704901707366428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 12885770304) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108541542600) (lf 10066509832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7527046286980775231620) (lf 100059450884107) (lf 12349341728) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1008922871877861460) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974903) (lf 15570763784) (lf 974903) (lf 974903))) (node (node (lf 14295474325) (lf 116557561544788) (lf 1071957877524906022) (lf 14295474325)) (node (lf 1414163272303001642) (lf 1008900881645305900) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 12765561280206010400794) (lf 16845537300) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 900819985864507416) (lf 936857586492899398) (lf 1302559)) (node (lf 125907840311429) (lf 1008916274136809530) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942032) (lf 1130517867491098672) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162443) (lf 6051252713483388846100) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 109960491499544) (lf 6272613645666841002010) (lf 4630683653)) (node (lf 3288653833) (lf 8043600157037493141532) (lf 3288653833) (lf 3288653833)) (node (lf 121510062301325) (lf 9150539933640156676168) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315742765) (lf 747685501624123400) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 105557411708939) (lf 882793493800976416) (lf 1302663)) (node (lf 864788446912544912) (lf 819749694074175532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369477) (lf 125358956118106) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956185273) (lf 909835981346619400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 48929945346069) (lf 123154631311456) (lf 1071984265803972646) (lf 48929945346069)) (node (lf 106115288670369) (lf 8043645207327418089526) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241869853) (lf 1130496975293464602) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 7231889365801174908940) (lf 3326235) (lf 3326235))) (node (node (lf 53328528777241) (lf 900825483422728216) (lf 13959364688) (lf 53328528777241)) (node (lf 127007083520195) (lf 14227767354) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 747678907909849108) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 136348770959384) (lf 7231889373497756303386) (lf 1630343)) (node (lf 94569476931722) (lf 7822284264148849655836) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 16040902830) (lf 90165859352584) (lf 16040902830) (lf 16040902830))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 1044928583044513828) (lf 5436219409)) (node (lf 12416606373) (lf 1116987273641410604) (lf 12416606373) (lf 12416606373)) (node (lf 120960574849172) (lf 1117018059967381604) (lf 120960574849172) (lf 120960574849172)) (node (lf 2105565) (lf 6124985642184786214924) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 868363) (lf 12349472816) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 918834386655871030) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130514567882424352) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 114358605185036) (lf 3195179) (lf 3195179))) (node (node (lf 1008894837821505680) (lf 1117002666804314136) (lf 127556502880324) (lf 1008894837821505680)) (node (lf 48933166948361) (lf 7822320312737077985344) (lf 48933166948361) (lf 48933166948361)) (node (lf 1044961022799544484) (lf 666609712007053320) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408231) (lf 7674728321559367811092) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 1044923084546768918) (lf 286739)) (node (lf 1351717) (lf 1035951066443415576) (lf 1071984269562069086) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266394310) (lf 792714901499052040) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136196747268) (lf 954857688331354156) (lf 6125057710773940551712) (lf 81000834017453136196747268)) (node (lf 130304007577765) (lf 8486421093999130017820) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396576851988690042896) (lf 1035940071595622476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 101166881308680) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 6494019617145101828134) (lf 14161240211)) (node (lf 1107986675685277862) (lf 8486421102795223040044) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332287234073) (lf 1130493675819008012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 84671790792716) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 94561892663320) (lf 13289062470) (lf 88521223397525)) (node (lf 125907571876035) (lf 136351656640566) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332555800609) (lf 1130514568553513002) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440961) (lf 5903651739295679725588) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506559) (lf 108861718052886) (lf 1335443)) (node (lf 6912663591) (lf 7822194192156302082076) (lf 6912663591) (lf 6912663591)) (node (lf 44535388872717) (lf 8043699260418551283784) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084363) (lf 82469277843464) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253963) (lf 954863185621057590) (lf 936849888300892192) (lf 253963)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9150611997831264501844) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 13959299080) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 1117009264881107028) (lf 7305793449980110340134) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 125355869110316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1130491477466808342) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 90169349013516) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1008906378532012056) (lf 127556906319946) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 981896874993221690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564843680) (lf 16846225592) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178833) (lf 87970862596116) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 119855827861528) (lf 7305631313796454940698) (lf 13221601413)) (node (lf 162730942431240) (lf 900805692213379100) (lf 162730942431240) (lf 162730942431240)) (node (lf 8707854109071898132676) (lf 9150566955237920948296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 882793492458504200) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 119855827861562) (lf 1044949473497317408) (lf 1695903)) (node (lf 105564995944592) (lf 8043600165833586163756) (lf 105564995944592) (lf 105564995944592)) (node (lf 48933972254741) (lf 14630600794) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708339384) (lf 127556636950536) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143619751945) (lf 1117015862219309152) (lf 1044931881982099498) (lf 18143619751945)) (node (lf 106115221553312) (lf 864791191127326774) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241820749) (lf 1130512368456482842) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 96766418878476) (lf 3490077) (lf 3490077))) (node (node (lf 87045020344130017658339344) (lf 1008911876090232856) (lf 1900632) (lf 87045020344130017658339344)) (node (lf 15503777987) (lf 119853881704506) (lf 15503777987) (lf 15503777987)) (node (lf 13134604253569890156580) (lf 1130525565549002822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342687) (lf 828755799856988180) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899151881) (lf 918820095219302428) (lf 7305703371390492999706) (lf 4899151881)) (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 116561923440716) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 765703198936973320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 12886007872) (lf 1044931881579446308) (lf 11879587985)) (node (lf 12349489316) (lf 8265006130714777223212) (lf 12349489316) (lf 12349489316)) (node (lf 16577716423) (lf 16643981418) (lf 16577716423) (lf 16577716423)) (node (lf 210014640652382) (lf 7305577262904345001996) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 16643981323) (lf 111062486171696) (lf 120407060603027)) (node (lf 14161600707) (lf 8486457137089800208438) (lf 14161600707) (lf 14161600707)) (node (lf 6510338127) (lf 1130500274499485732) (lf 6510338127) (lf 6510338127)) (node (lf 3391789) (lf 7453367388276404027404) (lf 3391789) (lf 3391789))) (node (node (lf 1008911880453062800) (lf 112157300195352) (lf 8191291226307494019142) (lf 1008911880453062800)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808136231) (lf 747674506507681800) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 7674737328758622568468) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 738672808166719510) (lf 1106053)) (node (lf 10773348923200854310916) (lf 125351439925272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 8486511185782886891584) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266164902) (lf 936830091722391560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 1008900883859898412) (lf 6494001599448057430048) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 8043735265026314502172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 136353133035596) (lf 123709085573325) (lf 123709085573325)) (node (lf 991349) (lf 936845484885409800) (lf 991349) (lf 991349))) (node (node (lf 10182728842672787832836) (lf 13691347020) (lf 7674638259462424887334) (lf 10182728842672787832836)) (node (lf 1107986125593821334) (lf 8043735273822407524396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103972048137830297449857048) (lf 16845471756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178765) (lf 7674539165976971395084) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 954857684640038936) (lf 14899675230) (lf 88521223348365)) (node (lf 117111747322053) (lf 981890277923356730) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944727638820388896) (lf 1130534359763107882) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 94560952975371) (lf 130851950936086) (lf 1089541)) (node (lf 127005875364007) (lf 8486276978811053899804) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 918844282260521032) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076604459) (lf 747682203089190920) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1008906378532012043) (lf 107762877497376) (lf 1187979)) (node (lf 16040452263) (lf 9150593952646429409308) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1117009263874359380) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 15972810760) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856673923078) (lf 1035947770123173978) (lf 891803991590617126) (lf 10256632915856673923078)) (node (lf 4362575917) (lf 1116987273641803820) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029675162) (lf 16845553686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 6272640659568023879692) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 105557411708952) (lf 130857454469230) (lf 10805829783)) (node (lf 1630279) (lf 112157300195386) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 16845979722) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 720657310145576980) (lf 3424597) (lf 3424597)))) (node (node (node (lf 882795696851353733) (lf 125353654517784) (lf 6493992588950267789338) (lf 882795696851353733)) (node (lf 58827831894059) (lf 1008892084880883740) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 9150611991234194735176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 747687700647411720) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 9329000506) (lf 828753601907441700) (lf 1140957193)) (node (lf 3691405331) (lf 918828887084318764) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 125359358771296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 127557308121096) (lf 893021) (lf 893021))) (node (node (lf 10330573015638421438472) (lf 1117018060974129252) (lf 111062083518506) (lf 10330573015638421438472)) (node (lf 1153027619828400288) (lf 8412616117599299239990) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853205) (lf 1130494776672829472) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 792710506137124876) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 12885426200) (lf 891820484265033796) (lf 106113677910173)) (node (lf 44535120453701) (lf 15033172026) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 138002265997386) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 12349243412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 10470088732) (lf 101165405241370) (lf 221195)) (node (lf 26941055082509) (lf 7527172387765978988572) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 981896876067078220) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 882796790993436680) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 954873077803057163) (lf 107763145932836) (lf 1543675923)) (node (lf 12349374612) (lf 9150449846254446313516) (lf 12349374612) (lf 12349374612)) (node (lf 122059885166742) (lf 137999446966280) (lf 122059885166742) (lf 122059885166742)) (node (lf 17249018049) (lf 5682272791614206427148) (lf 17249018049) (lf 17249018049))) (node (node (lf 981870491076804746) (lf 85765799510040) (lf 15570698288) (lf 981870491076804746)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 1130534359360454692) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424567) (lf 909804096448970764) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 1008922871206674456) (lf 1071965570348023878) (lf 2886000675)) (node (lf 1044949476249747652) (lf 8265060184905422045248) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407277777123) (lf 9395339272) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457387) (lf 1044949472692011028) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 7305658333195195957270) (lf 1597573)) (node (lf 11611185285) (lf 868376) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 1026926275271098432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 738672804676943880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6346382602072256233604) (lf 11543830572) (lf 7453250305681208459296) (lf 6346382602072256233604)) (node (lf 1433647) (lf 954848890023739420) (lf 1433647) (lf 1433647)) (node (lf 123709085524113) (lf 119860995244116) (lf 123709085524113) (lf 123709085524113)) (node (lf 991351) (lf 107764488110088) (lf 991351) (lf 991351))) (node (node (lf 117108525670547) (lf 981901276328181844) (lf 12349390886) (lf 117108525670547)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1130517865075179532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 6272613637970259607564) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084564) (lf 94565113888792) (lf 936856486981271620) (lf 990879889489084564)) (node (lf 117111478853765) (lf 12885426234) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025113761) (lf 16845766704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260743) (lf 7453178241490100633620) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 100064886702104) (lf 936831191771381782) (lf 4630585349)) (node (lf 1035927981531652230) (lf 819740897981153308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 13355938164155175485482) (lf 882790193923571720) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695889) (lf 12214919222) (lf 10738139168) (lf 1695889)) (node (lf 4362477613) (lf 126454307012636) (lf 4362477613) (lf 4362477613)) (node (lf 1728659) (lf 123159932829786) (lf 1728659) (lf 1728659)) (node (lf 206716307144792) (lf 107758045659144) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12282224791) (lf 1117012563415990362) (lf 1044949473899970598) (lf 12282224791)) (node (lf 175926223011888) (lf 100062672142390) (lf 175926223011888) (lf 175926223011888)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 1044926382410612748) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 125351036928024) (lf 114362497499206) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1008922871206674490) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789603) (lf 16846143582) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 8191093040436098662420) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 1105944) (lf 7305658335394219212826) (lf 319495)) (node (lf 90068884532267569981440010) (lf 10469457948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 13422641224) (lf 5436465223) (lf 5436465223)) (node (lf 7449927759) (lf 11006148616) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731785) (lf 136348770959418) (lf 1044926384021225508) (lf 2214731785)) (node (lf 1466531) (lf 1026915279751823404) (lf 1466531) (lf 1466531)) (node (lf 120960574963908) (lf 15033253984) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105595) (lf 127558247759880) (lf 2105595) (lf 2105595))) (node (node (lf 50029725442067) (lf 15436177510) (lf 1044942877098541098) (lf 50029725442067)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 10738376736) (lf 15101305037) (lf 15101305037)) (node (lf 3424553) (lf 909828289194442764) (lf 3424553) (lf 3424553))) (node (node (lf 123705863938193) (lf 1026930672914726936) (lf 1044946177378304068) (lf 123705863938193)) (node (lf 44535120453641) (lf 868410) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474179749) (lf 1130534362313244752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457381) (lf 114359142055956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 819749693805658123) (lf 10335485978) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 8412616103305648078876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 8486511192379956658252) (lf 14966972615) (lf 14966972615)) (node (lf 13651122103079349665842) (lf 999890383049900040) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10134659219) (lf 13422362631) (lf 7674737337554715590692) (lf 10134659219)) (node (lf 1396180759362289686) (lf 8265042159511796252716) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108007568218308758) (lf 2056200) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 7231799293808627335180) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 7674737344151785357360) (lf 18143888236557)) (node (lf 55530505183301) (lf 123157516910646) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 1130512369261789222) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 5903633724897170210836) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 14227767320) (lf 1044957172897398858) (lf 12013838499)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 936825693675814920) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359091) (lf 6272586621870053474326) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 828750302432985110) (lf 548869)) (node (lf 12013887651) (lf 14630469656) (lf 1071984268622544976) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 954868681233039424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 720657306387382280) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 909811793030365210) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8043699236229295472668) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 1026932872340865100) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 882798990016725000) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 954875280517398604) (lf 1071946878650351652) (lf 12013723795)) (node (lf 135802102669479) (lf 8043699245025388494892) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 16846225416) (lf 48933972287513) (lf 48933972287513)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280084) (lf 85769020735512) (lf 127555160703024) (lf 85837127663781805736280084)) (node (lf 55531042021381) (lf 126456051843126) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 1130500274902138922) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 7305586274501646270484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3408255) (lf 1044931880639922198) (lf 1204363)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1116998268758081600) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 882787994900283400) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139275) (lf 100064886734902) (lf 882806692772347936) (lf 139275)) (node (lf 7449468971) (lf 981870487788011548) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 123159530176596) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 13153894408) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 14228185172) (lf 114360350015526) (lf 14295408773)) (node (lf 1414163272303001626) (lf 123156845821996) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12765570287405265141786) (lf 1130514567077117972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 918834384642424856) (lf 108863999901766) (lf 2214846491)) (node (lf 125908377182341) (lf 109958276907066) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714698912) (lf 138004279984176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195211) (lf 6125039689778361270292) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 112159514787864) (lf 828750302701420570) (lf 4630814725)) (node (lf 3288637449) (lf 8264961085922410414108) (lf 3288637449) (lf 3288637449)) (node (lf 130306155323533) (lf 8412697192288196706376) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 792721498568917000) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 112159514787898) (lf 1044942876427452448) (lf 1433735)) (node (lf 105564995961004) (lf 7379517379178834346028) (lf 105564995961004) (lf 105564995961004)) (node (lf 51132995625029) (lf 9150612001129799385178) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754200477928) (lf 936857579513495560) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 18143619768329) (lf 15033491552) (lf 828759099868315690) (lf 18143619768329)) (node (lf 141300197695665) (lf 8265006136212335362102) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321749) (lf 1130500273828397082) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 7453250294686092181516) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293661) (lf 918839882200645656) (lf 122059750096976) (lf 53330676293661)) (node (lf 13893181639) (lf 1117009263874179130) (lf 13893181639) (lf 13893181639)) (node (lf 59930162520133) (lf 1130514570432561222) (lf 59930162520133) (lf 59930162520133)) (node (lf 3490139) (lf 8191102047635353419796) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899020805) (lf 774704907143184412) (lf 7453250302382673575962) (lf 4899020805)) (node (lf 95668988559498) (lf 8043645193033766928412) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 999889283538255880) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 981890281211904064) (lf 828759099465662500) (lf 10805715085)) (node (lf 12416606357) (lf 7379562415175108132908) (lf 12416606357) (lf 12416606357)) (node (lf 14967005383) (lf 136354743648356) (lf 14967005383) (lf 14967005383)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 1138794) (lf 101166881636400) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 112162400469046) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 1130517866417356832) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244331) (lf 9395961868) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079196) (lf 981896874993221656) (lf 1071984267817238596) (lf 1008911880453079196)) (node (lf 48933703852041) (lf 8265042170506912530496) (lf 48933703852041) (lf 48933703852041)) (node (lf 1062975421309026468) (lf 693631310173929480) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424615) (lf 882786896731209748) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 6125057705276382412822) (lf 548883)) (node (lf 6778298403) (lf 123152416636952) (lf 6778298403) (lf 6778298403)) (node (lf 113813212455107) (lf 981890278997311552) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394278) (lf 101165002031112) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 6493992592248802672672) (lf 95118293082253)) (node (lf 130304007577741) (lf 918820093004709916) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 126457528238156) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 11811553288) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 828755801064947750) (lf 7748434236364146507923)) (node (lf 1107986675685277846) (lf 918828889097732140) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 66526963769369) (lf 1130494775330652172) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 7231817308207136849932) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 864785690750451736) (lf 13557497930) (lf 88521223397517)) (node (lf 117111747289283) (lf 900825483422728250) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1130517867088445482) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473729) (lf 6051225691885624573972) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3539327) (lf 114359276273686) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8043555121041219354652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 8265060189303468556360) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030211084331) (lf 127553415331848) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 647179) (lf 954863185889493046) (lf 101165807894560) (lf 647179)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 1035944469642133588) (lf 5704933395) (lf 5704933395)) (node (lf 2023655) (lf 720904) (lf 2023655) (lf 2023655))) (node (node (lf 30238650343447) (lf 1117009265149542484) (lf 882796792335859750) (lf 30238650343447)) (node (lf 4362575931) (lf 9150611975841031946284) (lf 4362575931) (lf 4362575931)) (node (lf 122610245001371) (lf 1130493676490096662) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 7453223273088327909388) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 114361558040656) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1008918473160097850) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214430625952) (lf 16845930564) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244369) (lf 7231844334202947633172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 119856096296984) (lf 7674566195271317061658) (lf 11074183301)) (node (lf 1400875) (lf 918820090991296540) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 123158724870216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 891800691847462920) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 119856096297018) (lf 127554086961184) (lf 1695919)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1117012562409242714) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200363192) (lf 111056580591624) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 48930482233365) (lf 15301927012) (lf 909828291207708714) (lf 48930482233365)) (node (lf 140750441873584) (lf 105565330604086) (lf 140750441873584) (lf 140750441873584)) (node (lf 6241820701) (lf 1130514567479771162) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 7231916387398939181068) (lf 3178785) (lf 3178785))) (node (node (lf 87046200935750735069642768) (lf 1026926274868150296) (lf 15972810840) (lf 87046200935750735069642768)) (node (lf 15503843527) (lf 14630469690) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076771388835266596) (lf 138004280164422) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408225) (lf 7453250299084138692628) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 981870490002604060) (lf 12349292570) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 864776897476165660) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 9150539935839179931724) (lf 14027448523) (lf 14027448523)) (node (lf 958563) (lf 792724797103849480) (lf 958563) (lf 958563))) (node (node (lf 14027071633) (lf 12885426187) (lf 12349374500) (lf 14027071633)) (node (lf 12349489300) (lf 8412580083304722071596) (lf 12349489300) (lf 12349489300)) (node (lf 14966907031) (lf 2056309) (lf 14966907031) (lf 14966907031)) (node (lf 25636552814) (lf 7453151215494289850380) (lf 25636552814) (lf 25636552814))) (node (node (lf 711654513434574986) (lf 16644137080) (lf 114361021104176) (lf 711654513434574986)) (node (lf 15235342531) (lf 954863183674900534) (lf 15235342531) (lf 15235342531)) (node (lf 6510338079) (lf 16845668388) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 882782498684698636) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 13690830872) (lf 1044949476047454278) (lf 1335331)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 65427854647335) (lf 765688905285599240) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359083) (lf 891794095985967124) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1044925283570057238) (lf 1138821)) (node (lf 11611185315) (lf 15301640216) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1008911876761583680) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 81369766199304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 1035922481355735084) (lf 747685504979615776) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 8265096193911231774748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085573321) (lf 8265123246295321624660) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 96762929217544) (lf 958565) (lf 958565))) (node (node (lf 83418980732527781374738436) (lf 1117004865827602439) (lf 792724799788285990) (lf 83418980732527781374738436)) (node (lf 12953526455) (lf 8265096202707324796972) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 1130511268005314572) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 693631314334793740) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 1008900880973791256) (lf 1900728) (lf 121506840682645)) (node (lf 125907840344261) (lf 1008911876090232890) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212113) (lf 101166881873968) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 84672327663636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 94567328481304) (lf 882787996242837526) (lf 872488965)) (node (lf 819750800901554310) (lf 774704904928591900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 112163608428616) (lf 121509793849541) (lf 121509793849541)) (node (lf 13355938164705535475786) (lf 765696601867108360) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187975) (lf 1008906381418037302) (lf 108862389141536) (lf 1187975)) (node (lf 1071953480082866342) (lf 1026906484061798428) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 891820483057057800) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 8191246172719034187814) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 136350985551916) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029609626) (lf 1130514567211335702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 7231871351402665394188) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 109955995090968) (lf 108864805060676) (lf 14966595743)) (node (lf 56629748359235) (lf 13690830906) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181492323) (lf 13959602256) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 1044923084412551188) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 126452897726488) (lf 7231862351899992031258) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1026906483658801180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 1035937872572366920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960551) (lf 765702099425329160) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 475143) (lf 91270471270436) (lf 2214731789)) (node (lf 3959840803) (lf 954857684640153644) (lf 3959840803) (lf 3959840803)) (node (lf 102762974726248130400518164) (lf 9150612004428334268512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 892989) (lf 1071971067906097160) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 1117018061242564708) (lf 11409227818) (lf 1269787)) (node (lf 1597507) (lf 900819988146356278) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1130496975696117792) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 1044931879968833548) (lf 3309861) (lf 3309861))) (node (node (lf 123705863954589) (lf 954873077803057176) (lf 8191246189211708604484) (lf 123705863954589)) (node (lf 48933166964805) (lf 125351439925306) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497681093) (lf 1130525565817438282) (lf 130307497681093) (lf 130307497681093)) (node (lf 3375461) (lf 101165002588180) (lf 3375461) (lf 3375461)))) (node (node (node (lf 352267) (lf 10469212171) (lf 999900282681540634) (lf 352267)) (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 119860458373196) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 891803990382395400) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 981894679258415176) (lf 114360215797796) (lf 1812111379)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 135254830104726) (lf 138000520839176) (lf 135254830104726) (lf 135254830104726)) (node (lf 17248821441) (lf 6051207673089068548108) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 864776894657298456) (lf 7305793455477668479024) (lf 981871590588432522)) (node (lf 46734412128323) (lf 8412724203990356328502) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101321423) (lf 1130500274633703462) (lf 15101321423) (lf 15101321423)) (node (lf 3473719) (lf 8781559983183671934988) (lf 3473719) (lf 3473719))) (node (node (lf 6644097059) (lf 1026937269984591896) (lf 1071984267951456326) (lf 6644097059)) (node (lf 127556839325892) (lf 8412634137495366893632) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608643271) (lf 882782497342062600) (lf 128108608643271) (lf 128108608643271)) (node (lf 3285391) (lf 127553281654804) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 747680007421476886) (lf 1138823)) (node (lf 15369347237) (lf 136347495776280) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 125357211287616) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 747680004065902600) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 96767761055776) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 116558702215196) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322191048) (lf 9150566961834990714964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 108863999754248) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 909828290939273254) (lf 14295408787)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287955625001034) (lf 1130534357749841932) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 828750301761896460) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 11543085080) (lf 107764488273988) (lf 990879889489084556)) (node (lf 125907571875973) (lf 1116998268757737530) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490593) (lf 1130511270421233712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293511) (lf 7674539170375017906196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 9060171800) (lf 127553415872534) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 8412670170690432434248) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 891797393312530440) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 12214255627) (lf 122056528871456) (lf 1302667)) (node (lf 4362477585) (lf 10469851164) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 9150593986731289870426) (lf 14698569923) (lf 14698569923)) (node (lf 141303956300009) (lf 999906875724562440) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 819742003734659206) (lf 1117012563684425818) (lf 999890383050309670) (lf 819742003734659206)) (node (lf 175926223011872) (lf 12214288438) (lf 175926223011872) (lf 175926223011872)) (node (lf 6510321755) (lf 1130493676758532122) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 6494019602851450667020) (lf 3195163) (lf 3195163))) (node (node (lf 999887088878043286) (lf 7114014744) (lf 13288276038) (lf 999887088878043286)) (node (lf 12027736546106405347334) (lf 1026937269984591930) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007363) (lf 2056424) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 6494001592850987663380) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 196619) (lf 6494019610548032061466) (lf 581639)) (node (lf 96218878664867) (lf 1116978477548388380) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1117002666804592712) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 882795691481792520) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473609) (lf 900825483422728203) (lf 8781397866791225835556) (lf 3288473609)) (node (lf 1466515) (lf 1035922479140782124) (lf 1466515) (lf 1466515)) (node (lf 120960574963860) (lf 136354475212896) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056429) (lf 130857453862920) (lf 2056429) (lf 2056429))) (node (node (lf 50031738724379) (lf 1117019160485757030) (lf 909820589123387434) (lf 50031738724379)) (node (lf 5570650179) (lf 8043699250522946633782) (lf 5570650179) (lf 5570650179)) (node (lf 15101304989) (lf 16845635616) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 936849886958714892) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454621) (lf 1035937872303685656) (lf 936856480538820676) (lf 123708011454621)) (node (lf 48933166964745) (lf 136347495776314) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497435301) (lf 138004280361054) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506533) (lf 9932832788) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1400971) (lf 819749699509993516) (lf 7305793443383040573466) (lf 1400971)) (node (lf 97318390292645) (lf 900805694495195164) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1008918473831350348) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 127554489204744) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 13422878792) (lf 891802892078989348) (lf 10403094675)) (node (lf 1396180759362191382) (lf 8486403088396713525292) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332287332425) (lf 138001997414408) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 51129505521691) (lf 981870486713761816) (lf 891809489148756016) (lf 51129505521691)) (node (lf 55531042054213) (lf 8486529194683838267446) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 1130514568285077542) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 6051207677487115059220) (lf 3440955) (lf 3440955))) (node (node (lf 15235063971) (lf 1117009263874179096) (lf 1071984268219891786) (lf 15235063971)) (node (lf 50033081294923) (lf 8043735284817523802176) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805324288199) (lf 76971719622664) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391859) (lf 828747003898052630) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 87970996813846) (lf 548871)) (node (lf 15235113123) (lf 1117012562409111576) (lf 127558247759960) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 116561118134336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 738671705165299720) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 918828891312324652) (lf 127553684307994) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 8265060165114212745244) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 125358016593996) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056403) (lf 909820588183601160) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 981896878281670732) (lf 1044957170347261988) (lf 14161207443)) (node (lf 135802102669463) (lf 8265060173910305767468) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 1130485979237498892) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 6493947545257412608012) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280076) (lf 10469212184) (lf 1071984266475061296) (lf 85837127663781805736280076)) (node (lf 112713432342723) (lf 12214681654) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018337) (lf 16845717546) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 675621313871790100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3441023) (lf 12349259798) (lf 1335435)) (node (lf 3691307043) (lf 7379472334386467536924) (lf 3691307043) (lf 3691307043)) (node (lf 51132458688581) (lf 136352327729216) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080093896) (lf 891795194289242120) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 864791188308672523) (lf 891813892027105312) (lf 253969)) (node (lf 7449468967) (lf 119857237147676) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 9150593983432754987092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 13288128520) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 11140792358) (lf 954848892909928580)) (node (lf 1414163272302936090) (lf 9150593961442522431532) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610379350219) (lf 1130517865612050452) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 7674566187574735667212) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 954863182198259736) (lf 127556637884486) (lf 2214846487)) (node (lf 8412670172896167502018) (lf 13422362682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564941984) (lf 1507445) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244363) (lf 6272613642368306118676) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000375941) (lf 116557292929048) (lf 87971265249306) (lf 10000375941)) (node (lf 162730942447652) (lf 8412535038512355262492) (lf 162730942447652) (lf 162730942447652)) (node (lf 121509793800333) (lf 981894677043822664) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 101165807435784) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 116557292929082) (lf 891800693055733792) (lf 1695879)) (node (lf 97318457409680) (lf 7527091331768779194412) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 1035947768177016922) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315186360) (lf 108857557303304) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 48930482233367) (lf 15033171979) (lf 96768432144426) (lf 48930482233367)) (node (lf 141300197695649) (lf 8412580088802280210486) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321741) (lf 16845586458) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 765688908372852748) (lf 3391773) (lf 3391773))) (node (node (lf 53328528744465) (lf 954868679756480536) (lf 15570960464) (lf 53328528744465)) (node (lf 15503794375) (lf 1008926169741606970) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418382426180) (lf 1130517868967493702) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211615) (lf 1044926382947483668) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1677860873) (lf 819740903416971292) (lf 765696604954247194) (lf 1677860873)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 16040706222) (lf 127554354970632) (lf 16040706222) (lf 16040706222))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 96768029491236) (lf 11879456909)) (node (lf 12013838485) (lf 7527136367765052981292) (lf 12013838485) (lf 12013838485)) (node (lf 14967005335) (lf 15435907174) (lf 14967005335) (lf 14967005335)) (node (lf 140754267504860) (lf 828743704692031500) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85232590957989897410068490) (lf 136348770959466) (lf 127555698294832) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 8265096208204882935862) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 137999447425056) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 15570403340) (lf 3309867) (lf 3309867))) (node (node (lf 8265006124671624773776) (lf 1008918473160097816) (lf 1044946177512521798) (lf 8265006124671624773776)) (node (lf 12101460473106039095304) (lf 8412616123096857378880) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1062977070777794724) (lf 720652908340805640) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457383) (lf 8191237155624174780436) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 6272631657866327261206) (lf 548899)) (node (lf 6778363941) (lf 15033171992) (lf 6778363941) (lf 6778363941)) (node (lf 120410416455883) (lf 119859653066816) (lf 120410416455883) (lf 120410416455883)) (node (lf 8781695141208057757862) (lf 9932275720) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112710479126669) (lf 981879286095626284) (lf 738678305724858400) (lf 112710479126669)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 13691076684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 882802288551657480) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 13690830855) (lf 93469628776486) (lf 1220629)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 1130496974353940492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 7305604284502109274124) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 900814488306286616) (lf 13960151120) (lf 86322065875085)) (node (lf 125907840311491) (lf 918839882200645690) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 1130525563669954602) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 6125012668180596998164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 85770966892568) (lf 10067050518) (lf 1597603)) (node (lf 100617059360931) (lf 8264916049926136627228) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301387) (lf 8412634141893413404744) (lf 121510062301387) (lf 121510062301387)) (node (lf 59930565173323) (lf 720660604922314760) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 647215) (lf 981884780365135883) (lf 999900283084193824) (lf 647215)) (node (lf 11745452199) (lf 1008892085552283676) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 126458065109076) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 14898937864) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 1008926172627337306) (lf 1044942876830105638) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 126455380754476) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 738667310608580620) (lf 3326229) (lf 3326229))) (node (node (lf 6375596055) (lf 100062672109592) (lf 127557308973136) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1026932871938015290) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 16845946950) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7305631310497920057364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 123154362794008) (lf 720660608680460314) (lf 13221666949)) (node (lf 58827026571307) (lf 954848888547131420) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707800064226900869260) (lf 9150593976835685220424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 87966836064264) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 123154631229498) (lf 1044957170078826528) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 136354072559706) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 127556905418760) (lf 2056411) (lf 2056411))) (node (node (lf 48929945329673) (lf 15301640203) (lf 101166478983210) (lf 48929945329673)) (node (lf 140750441873568) (lf 7527172402059630149686) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241755165) (lf 1130534358689366042) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 7305703363693911605260) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919787536) (lf 1035933474257109016) (lf 15973810286) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 1117012562409111610) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418382180388) (lf 1130534361642156102) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440993) (lf 792714904183635988) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 1026906486276390940) (lf 891813891624452122) (lf 1138699)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 8265123241897275113548) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 101166210138120) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1116998270033264704) (lf 101166076330020) (lf 14027202705)) (node (lf 101167016476820) (lf 864785693569187884) (lf 101167016476820) (lf 101167016476820)) (node (lf 16577519767) (lf 137998641561608) (lf 16577519767) (lf 16577519767)) (node (lf 25636552798) (lf 666609716570521612) (lf 25636552798) (lf 25636552798))) (node (node (lf 8043492070650799079562) (lf 774704900767711256) (lf 11811881008) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 116560447045686) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 1130512369127571492) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 7674737324360576057356) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 1117004865827602456) (lf 999907975236354118) (lf 2885984291)) (node (lf 128107132035269) (lf 7822338327135587500096) (lf 128107132035269) (lf 128107132035269)) (node (lf 13208400242012121219110) (lf 792710503452475400) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 8191246162823429537812) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 6494001593950499291158) (lf 1204357)) (node (lf 125905692565667) (lf 126450951569432) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 123158187999296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835916005) (lf 127553281097736) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552835717) (lf 94567328989228) (lf 1044926383752790048) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8412670146501176623132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 8412697198885266473044) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 127555160375304) (lf 958549) (lf 958549))) (node (node (lf 10182981046451145187332) (lf 1117004867103031372) (lf 1044931881713664038) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 8486457131592242069548) (lf 16711622839) (lf 16711622839)) (node (lf 52233044189259) (lf 1130512367516958732) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244301) (lf 6051252709085342334988) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 1026915279751708696) (lf 15973417070) (lf 121506840682637)) (node (lf 112713432342661) (lf 1026926274868150330) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212065) (lf 138001058758704) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211591) (lf 7231817312605183361044) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 100064618266648) (lf 891795195497594902) (lf 1409359877)) (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 9150503904843137646664) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164705535475754) (lf 101165404733448) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302673) (lf 1026920779927552054) (lf 111061412429856) (lf 1302673)) (node (lf 1450033) (lf 125354795368476) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 8412724223781565628506) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 909834881834975240) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671546515) (lf 14630469643) (lf 1044946175365038118) (lf 10671546515)) (node (lf 4094009373) (lf 900819985864540214) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 1130517865746268182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 116553870163992) (lf 114362363281476) (lf 10671579287)) (node (lf 56630151028807) (lf 1117004865827602490) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023779) (lf 16846028880) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 8781370836397368541204) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 7113736203) (lf 6272640667264605274138) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1035913683047759900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 126457259802696) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 792723697592205320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 475147) (lf 7674593222366639472676) (lf 3288473613)) (node (lf 3959840787) (lf 981879282807029804) (lf 3959840787) (lf 3959840787)) (node (lf 117112149942421) (lf 1035951066711900256) (lf 117112149942421) (lf 117112149942421)) (node (lf 761917) (lf 15569977352) (lf 761917) (lf 761917))) (node (node (lf 32437673631771) (lf 15436144742) (lf 122057199960106) (lf 32437673631771)) (node (lf 4765294659) (lf 109963377180726) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 1130500274231050272) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 12349177868) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454623) (lf 981894675969933336) (lf 1044943978355015748) (lf 123708011454623)) (node (lf 40136939708425) (lf 15301640250) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 1130534361910591562) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391845) (lf 107762072190996) (lf 3391845) (lf 3391845)))) (node (node (node (lf 614411) (lf 10470121500) (lf 111061009776666) (lf 614411)) (node (lf 90673421238059478307651596) (lf 8043681221830785957916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 9150566957436944203852) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 936839987327189000) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1008916277022687304) (lf 11006574628) (lf 1812127763)) (node (lf 1396146124410372118) (lf 7822320301741961707564) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 135254024700054) (lf 16845832200) (lf 135254024700054) (lf 135254024700054)) (node (lf 141303889002688) (lf 6272568601973985820684) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1286173) (lf 900805692213133336) (lf 882802289893998640) (lf 1286173)) (node (lf 55531042021443) (lf 8486511180285328752694) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321375) (lf 16845684774) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 127552744783884) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 1035944469373550616) (lf 127556905533514) (lf 11208532131)) (node (lf 127557309112518) (lf 918839884214009920) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608643239) (lf 891789696731021320) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342703) (lf 1071984264596013076) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 6494019608349008805910) (lf 1204359)) (node (lf 125905692565637) (lf 16643981336) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 1035933474525855808) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 792716001010696200) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046280383705464964) (lf 11543863340) (lf 792721501253402656) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 8265082710607389065360) (lf 8412724220483030745172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 114361557975048) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 1008922874092453972) (lf 101166210547750) (lf 10537312389)) (node (lf 33539064422427) (lf 119858310889516) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287955625000986) (lf 1130485979774369812) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 87970325725196) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1116987273641295896) (lf 127556503666756) (lf 990878240020267148)) (node (lf 125908377247941) (lf 954873077803057210) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 1130512369932877872) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342663) (lf 693635712381304852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 9328607256) (lf 6051252716781923729434) (lf 2483134469)) (node (lf 3288653861) (lf 7527091322972686172188) (lf 3288653861) (lf 3288653861)) (node (lf 130306155323589) (lf 954873079279550536) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742821) (lf 909811792090447880) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 12214951990) (lf 15570567200) (lf 1433739)) (node (lf 106114751783085) (lf 1116978477548781596) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 141303956299961) (lf 127556502716424) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143619768341) (lf 1026943869671735392) (lf 127554489614374) (lf 18143619768341)) (node (lf 175926222913568) (lf 7379562420672666271798) (lf 175926222913568) (lf 175926222913568)) (node (lf 6241869909) (lf 1130494776270176282) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 475160) (lf 15570878534) (lf 1318945)) (node (lf 12027736546106338197510) (lf 1035944469373550650) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 16846274670) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 91269397528596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 1138712) (lf 828755800259641370) (lf 1237127)) (node (lf 783720904639398026) (lf 7379562406379015110684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 136352864600136) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 891802890870751240) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 918839886428602432) (lf 93469494558756) (lf 5435957257)) (node (lf 12282388643) (lf 94565114003500) (lf 12282388643) (lf 12282388643)) (node (lf 117112082825364) (lf 126459138850916) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 50031738740763) (lf 1117019160754192486) (lf 127554758049834) (lf 50031738740763)) (node (lf 6644392003) (lf 8265060179407863906358) (lf 6644392003) (lf 6644392003)) (node (lf 14832804045) (lf 1130511269347491872) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 101164465717260) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454609) (lf 109958276907032) (lf 1044949475913236548) (lf 123708011454609)) (node (lf 48933703852101) (lf 16643981370) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062977070778040516) (lf 1130534363252768862) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3539301) (lf 15570468884) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1663115) (lf 94561892663307) (lf 7453367395972985421850) (lf 1663115)) (node (lf 97318390292621) (lf 109961632350236) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 123158993305676) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 1071947978161569800) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 13422362635) (lf 936838888352776228) (lf 12013707411)) (node (lf 101717107957927) (lf 900814490588217388) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 138002668584968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 675616915825278988) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 8191246178216592326704) (lf 15944730714125)) (node (lf 55530236715013) (lf 1026920777712959542) (lf 55530236715013) (lf 55530236715013)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 6124994653782087483412) (lf 3473723) (lf 3473723))) (node (node (lf 11476983971) (lf 1008926169741606936) (lf 999913472794493008) (lf 11476983971)) (node (lf 50032947060803) (lf 8265096213702441074752) (lf 50032947060803) (lf 50032947060803)) (node (lf 128108608413863) (lf 127552744161288) (lf 128108608413863) (lf 128108608413863)) (node (lf 3252619) (lf 84672461881366) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155659) (lf 3473785) (lf 720658409657204758) (lf 155659)) (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 130857453863000) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 8265123235300205346880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 747678904554258440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 1071984264998666266) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 9150611993433217990732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056371) (lf 127554757672968) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 1008918476045942860) (lf 1071984265669754916) (lf 12013756563)) (node (lf 828762948696850582) (lf 8412634126500250615852) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769417) (lf 1130491476795719692) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 828747003226963980) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 1116978477548142616) (lf 13154844740) (lf 85837127663781805736230924)) (node (lf 117111478853827) (lf 1116992771199942710) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332689952801) (lf 1130512369530224682) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408193) (lf 1044917586854330388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3473791) (lf 101165136805910) (lf 1597579)) (node (lf 3691372583) (lf 7527046286976412385308) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 7822338331533634011208) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355080077512) (lf 936831191234035720) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647185) (lf 918834388870463542) (lf 909828290536620064) (lf 647185)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 125358553464916) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 13556596744) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 14228217940) (lf 15570616358) (lf 1237015)) (node (lf 11584825526706189451290) (lf 1026915280154820652) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610379350171) (lf 1130534358286712852) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 720652912099065868) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 981884780365135896) (lf 936859785516154954) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 1117002666804314170) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005126304) (lf 2056376) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342667) (lf 828750302298767380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074117765) (lf 116557561364504) (lf 7231844337501482516506) (lf 11074117765)) (node (lf 162730271342600) (lf 100066027552796) (lf 162730271342600) (lf 162730271342600)) (node (lf 130305886822541) (lf 119860189937736) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 10737680392) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 116557561364538) (lf 936836689329520672) (lf 1433759)) (node (lf 105564995960976) (lf 7822239236948668891180) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133264076869) (lf 126458467762266) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754200477880) (lf 999907975236206600) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 1117015861950873696) (lf 792726998811541546) (lf 48929945346057)) (node (lf 141300197630113) (lf 8486367065097252634678) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510321693) (lf 1130511268944838682) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 1044928581433901068) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 981890277923356696) (lf 14898937944) (lf 53330676293657)) (node (lf 13893165251) (lf 1026940568519524410) (lf 13893165251) (lf 13893165251)) (node (lf 13134604257418382426148) (lf 138001997561926) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3318163) (lf 6494019607249497178132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 85771235573788) (lf 96767358402586) (lf 4899086345)) (node (lf 26941055131685) (lf 8412580074508629049372) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 954875278302806092) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 1071946878649925640) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14026940557) (lf 105562445267008) (lf 792723700276658212) (lf 14026940557)) (node (lf 12416491669) (lf 7822284272944942678060) (lf 12416491669) (lf 12416491669)) (node (lf 14161600663) (lf 136354877866086) (lf 14161600663) (lf 14161600663)) (node (lf 7986864223) (lf 81373255860236) (lf 7986864223) (lf 7986864223))) (node (node (lf 120407194837147) (lf 16644104312) (lf 107763951239216) (lf 120407194837147)) (node (lf 13624729795) (lf 8412670160794827784246) (lf 13624729795) (lf 13624729795)) (node (lf 6510338139) (lf 1130534359092019232) (lf 6510338139) (lf 6510338139)) (node (lf 3326251) (lf 7305793435686459179020) (lf 3326251) (lf 3326251))) (node (node (lf 1008911880453079184) (lf 1026932871938015256) (lf 936857580050448454) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 900825485704495168) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 738667307118723080) (lf 1892455) (lf 1892455)) (node (lf 3506535) (lf 1044942875622146068) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 6778298373) (lf 1117015860944044056) (lf 6778298373) (lf 6778298373)) (node (lf 120410282221763) (lf 8412724209487914467392) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 891794094777597960) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552868493) (lf 1008900880973791243) (lf 1044925284241145888) (lf 112711552868493)) (node (lf 792728653582860428) (lf 9150503880653881835548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858317001) (lf 1117004865827848268) (lf 114912858317001) (lf 114912858317001)) (node (lf 1126035161941164210) (lf 891809487940616200) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 46731190542357) (lf 13691314252) (lf 828759099599880230) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 9150503889449974857772) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12691900407449987383320) (lf 1130500272888872972) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 918828887084204056) (lf 1507416) (lf 121506572230797)) (node (lf 125908377182403) (lf 954868679756480570) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 138004279935018) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522881) (lf 6272586620770541846548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328024) (lf 15570485270) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 8412490002516081475612) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 8486421118188385828936) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930565173291) (lf 738675003700232200) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 81605370723245044590002182) (lf 981884783653765174) (lf 127555698163744) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 123155772080156) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 14227947604) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 1900552) (lf 2023607) (lf 2023607))) (node (node (lf 10256524826167014998022) (lf 1026940571136852058) (lf 7674737338654227218470) (lf 10256524826167014998022)) (node (lf 4094124061) (lf 11543593004) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 1044925282898968588) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 12214255640) (lf 15570763864) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 1035940071326974010) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 13556949066) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7674566191972782178324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 123154631229464) (lf 6272631660065350516762) (lf 13221798021)) (node (lf 58827831877675) (lf 981870486714007580) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 125357748158536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307430383788) (lf 127554086502408) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187857) (lf 126452897726522) (lf 1071984265401319456) (lf 1187857)) (node (lf 3691405347) (lf 900814488306401324) (lf 3691405347) (lf 3691405347)) (node (lf 102762974708232082422267924) (lf 8486529217773582450784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958557) (lf 114355115524104) (lf 958557) (lf 958557))) (node (node (lf 48930482233353) (lf 15301959780) (lf 127555698245674) (lf 48930482233353)) (node (lf 140750441808032) (lf 8265042165009354391606) (lf 140750441808032) (lf 140750441808032)) (node (lf 15101305051) (lf 1130493677161185312) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 7453277316283856453644) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972785569808) (lf 105560230330392) (lf 7674737355146901635140) (lf 87046201075363972785569808)) (node (lf 1646665) (lf 1026943867054456890) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 1130517869235929162) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490145) (lf 1044931880505704468) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 85771235967004) (lf 909828290133966874) (lf 106507)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 8412697194487219961932) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 11140382728) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 918844280247222283) (lf 127555698196516) (lf 1204243)) (node (lf 11946721428) (lf 105564659515436) (lf 11946721428) (lf 11946721428)) (node (lf 135254830104774) (lf 137998775795720) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249018081) (lf 8781316788803793485836) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590655615114) (lf 819740897712504856) (lf 122057602613296) (lf 981871590655615114)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 1130514568150859812) (lf 15101321435) (lf 15101321435)) (node (lf 3408183) (lf 891789697939456012) (lf 3408183) (lf 3408183))) (node (node (lf 3422855203) (lf 981901273039798296) (lf 127556637098054) (lf 3422855203)) (node (lf 114362699792580) (lf 8043699256020504772672) (lf 114362699792580) (lf 114362699792580)) (node (lf 13208400238163494748198) (lf 101164465094664) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 936830092259754004) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 91269531746326) (lf 1335429)) (node (lf 15369281699) (lf 15435874328) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 9150593972437638709312) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108608659657) (lf 720658405899026440) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552966797) (lf 11543085063) (lf 8781397864592202580000) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 8486457122796149047324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 981901274113589332) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 1507336) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 981901276059746388) (lf 8781442903887011250214) (lf 10537312403)) (node (lf 136902151184567) (lf 116559775957036) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1130514566540247052) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 6125039685380314759180) (lf 3260685) (lf 3260685))) (node (node (lf 720662262378037388) (lf 1035922479140667416) (lf 909834889216999492) (lf 720662262378037388)) (node (lf 125908377215173) (lf 105560230330426) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490641) (lf 11812118576) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227975) (lf 7305604288900155785236) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 100059182202891) (lf 8191246163922941165590) (lf 2483101701)) (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8043735289215570313288) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355929156955920744490) (lf 10334978056) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433745) (lf 100064887128118) (lf 114359947362336) (lf 1433745)) (node (lf 4362477615) (lf 1035913683316555804) (lf 4362477615) (lf 4362477615)) (node (lf 1728707) (lf 1008926170412744794) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 936856480001851400) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 14630871130) (lf 936839987864404006) (lf 12282159251)) (node (lf 1581121) (lf 981884780365168694) (lf 1581121) (lf 1581121)) (node (lf 9224371956382669815962) (lf 137998776336406) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 747674509863337996) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 123151745237016) (lf 13154058308) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 981901273039798330) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789635) (lf 2056280) (lf 15369789635) (lf 15369789635)) (node (lf 3211609) (lf 7674584206371291693076) (lf 3211609) (lf 3211609)))) (node (node (node (lf 188423) (lf 9329000472) (lf 7231871359099246788634) (lf 188423)) (node (lf 90068884532267570048622602) (lf 85769020981276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 9150620998433449492552) (lf 5436465227) (lf 5436465227)) (node (lf 7449960527) (lf 101166075904008) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 1138746) (lf 747687704002871332) (lf 5435957261)) (node (lf 1499315) (lf 1008900880973905964) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 126458870415456) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711431637323710524) (lf 130849266401288) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 32437539397651) (lf 15435874315) (lf 882798991359115306) (lf 32437539397651)) (node (lf 5033730115) (lf 9150485880549023481910) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 138001058627616) (lf 15101305045) (lf 15101305045)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 1008916274136809496) (lf 909834882774548548) (lf 106113677893777)) (node (lf 48933703852103) (lf 15435874362) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307766132933) (lf 1130525566220091472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424613) (lf 111060607123476) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 114359544709146) (lf 1155211)) (node (lf 90673421238057828838834188) (lf 8265042150715703230492) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 8412724216084984234060) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 91265370996744) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 109960491778120) (lf 15570599972) (lf 5570256915)) (node (lf 1396180759362289702) (lf 8043681230626878980140) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135254830006422) (lf 958472) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195139) (lf 6493929530858903093260) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 918820090991050776) (lf 1044942877501194288) (lf 18143888236565)) (node (lf 46734412161093) (lf 1008906379203444790) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 1130511269750145062) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 1071933684510818316) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 116555346771992) (lf 1071967769371279434) (lf 11476967587)) (node (lf 127557309112516) (lf 112163071557696) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407277777095) (lf 909804095508938760) (lf 131407277777095) (lf 131407277777095)) (node (lf 3482023) (lf 5903651740395191353366) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 96767089967126) (lf 1335431)) (node (lf 15369281669) (lf 6715389547731715719196) (lf 15369281669) (lf 15369281669)) (node (lf 51132727140427) (lf 126456722931776) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080093924) (lf 101165136265224) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7527046286980976582794) (lf 1116987274916986924) (lf 1044931881311010848) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 8265123215508996046876) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 8486511196778003169364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 12348751880) (lf 974951) (lf 974951))) (node (node (lf 117108525670533) (lf 1026937272601968724) (lf 127555698212902) (lf 117108525670533)) (node (lf 32439015923739) (lf 8412724198492798189612) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287955624935450) (lf 1130491477332590612) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489035404) (lf 864791188308672536) (lf 1071964475802632260) (lf 990879889489035404)) (node (lf 117111747289221) (lf 981894675969933370) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 1130514568956166192) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490121) (lf 8781343814799604269076) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 105557411430411) (lf 6125039693076896153626) (lf 4630618117)) (node (lf 2617548809) (lf 7822239228152575868956) (lf 2617548809) (lf 2617548809)) (node (lf 114912724033677) (lf 116561655005256) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 738678302235164680) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 130852622024736) (lf 1695883)) (node (lf 106114751766673) (lf 136349911810076) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1026940568922259546) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 1071964470836232200) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 1044957170481479718) (lf 13745439023113)) (node (lf 1441187618913386528) (lf 7527136373262611120182) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241869901) (lf 765696606900404250) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 93467883945996) (lf 3277083) (lf 3277083))) (node (node (lf 35736342732825) (lf 136347495383064) (lf 13556711498) (lf 35736342732825)) (node (lf 13490512067) (lf 116555346772026) (lf 13490512067) (lf 13490512067)) (node (lf 1035953273856082082) (lf 1130512371275055172) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391835) (lf 7674593213570546450452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 136348502523928) (lf 93468823470106) (lf 1368199)) (node (lf 95669055742090) (lf 7527136358968959959068) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 936838887815544840) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 954868679756480523) (lf 765702102512386084) (lf 3288604689)) (node (lf 12282388627) (lf 11543199788) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 15301689444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 6051198665889813790732) (lf 2105581) (lf 2105581))) (node (node (lf 50031738707987) (lf 1106026) (lf 1044957170749915178) (lf 50031738707987)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 1130512368859136032) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 111060070252556) (lf 3162411) (lf 3162411))) (node (node (lf 864779649745649808) (lf 13422362648) (lf 999906875724726340) (lf 864779649745649808)) (node (lf 44535120437257) (lf 7527172407557188288576) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070778040484) (lf 138004683096174) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359079) (lf 7305793440084505690132) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1155085) (lf 864785690750451723) (lf 1044942876024799258) (lf 1155085)) (node (lf 130304007577771) (lf 9150485866255372320796) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297862) (lf 9150593979034708475980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 792726996127137800) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 13422911560) (lf 1044949473765752868) (lf 14161191059)) (node (lf 101717107957911) (lf 109962706092076) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 16845045768) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 6051225687487578062860) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1026906483658555416) (lf 936845485422542896) (lf 18143888187405)) (node (lf 55531042086981) (lf 125356540198966) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051161) (lf 137999850078246) (lf 53332690051161) (lf 53332690051161)) (node (lf 3506491) (lf 828744804740546580) (lf 3506491) (lf 3506491))) (node (node (lf 12013854883) (lf 1026940568519524376) (lf 127557308186704) (lf 12013854883)) (node (lf 58829979623499) (lf 8412670166292385923136) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 675621309442588680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375481) (lf 6051252714582900473878) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p35454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ea4cccda726ea26649c282e71a424dfc4d652cd8d321ad24ccd37d270a26646d3937505ce34849bf89ce9333369c9c286a10d9a1b64173831926ea33ac6a28d2100f24dfc50d8a0113320d3c0d7816f03b6282c2b392cd258526669ba8d2126fe049c166867b0d0a0d044cc83230f021e44415937b2585266636e832d065e26644c19387850e067a9c2c68705de19ec34293751a8a35ac09380fb25a2030406381b719f208fc6dd8d7509f217f411c47bf902a1efa9c0c3eb093d4df61959381059a0c8c3c0879110564dd4093937d25594e0e33d868509e54e066a2807926ea049c36689ad26fa36e40db817301f634849bfc13f19f14df633d868526f71594279537980ae0ce419d82b9056e069412a812d26361d8a913d2bb244d4dde4028802a6eb35149b9d2e11a611ebe40a87aea6e310646d852b584c636123bbc339256a1dda9b7c1db069d4db69a18db0a6d736c42318dbca6d301e4130825f0052031c9685367835e4c2a9b2d31506a14b860da92e0a6c301e43669360a6c701e43668033006a3444690936181f606340b8535f859a0c8a98ac0e326294d7623886648e531ca44078708a6b735043188d4aa6b31a1433d84f8a6af11f4332535588e2033296ec0b501764b729a9c255015e4c043b0475f901a1d7a9a8c6cd1b124a146c3534f8d9a10549a1841b269b00cc04247558ffa1d52385c74f0ffa1c2a9a5c2f302654d2602b812ea68f050c0e4413380ae04ca9a2c8210eed4d0e366807d250a105468a84311b894d0606f80db19e14cfe6bd85e91b851c4e4078712a67b1b3469e8d4b0bd24a146a452378cf21b5c91b87f8903f207c376533b8d224b0c40fc6d7246e207a99cc04701314cde0d18179015e021499ac71d101a1c42999c6cd198e2f5c0ad8ab8a5d311ac974533188c6119c6e1532f8f3a1bf605786fd0e491bee37d8721015d4ba603b86cd25d14cb60c881dea6570d641de53298bd20ee2993c02904c54c969858d54a647367c9428d9ca64318c41ac851908114b8603c92e0a63f285c3298a18a63b4a146e4531b8ffa1cca099c0af0e421bec3998132a63318c4699531780e201cc6a0531580ee064496e5313901a1cba97cc05725f14b7e96f87068e7f1fcc39f531183fa098a6e0c1ed00e610fc2188dc11baa010c1ab800ea61f179c1de530d866e0722985c18b25fd4c26407873aa60f07dc1315305901a1e4a981c45900b606ac05787210df61e5c1db5301901e1c7a97fc6cd25fb01e40b74d279a4e05e403b8d1aa5f702d416052f981ea4bde057872125eb1bec399812ea5e703e409d52f183924bbe08892ed8e9a4bae4078728a5d310c420a526f80fa49ba973d28509f14b9641187ed902a1fb2970c6cd25c14b8e03c92e1820205ca96fc80d0e39349e0ba817702f2349c68d92dd808a026296dc6cd08ca118496ccdcd250a375296bc1f504654b5634c86eb24421aca969c6dd0d0a0e5c26c52d18d9a4b3e03c8172a4471a6491152cda4421ad2965c3910eeb157426c47038e061dd2964c1ff04021a3a046c56101194b1e11182f68e03186436146b7899a1ecc35b870110114b162a381c10b1d060e0ad81828e0b1ffc382881f25871a6437646ff90061bfc3c48338a5830b5c17552bf8d520c5436352bd8d521bc418b86c6a57719bc37652b98f1a0cea95bc1f9005d4ad63828784a5671e14958c705103e4ab2957c1f7008e0882954c4ad25514ab635086eca55712b42af92a98242136a953c7850edb20843b652a58f5e20543e552a38dfe1e22950c5530dc91d1e3a387b1900a1ec294fc1070d1d4a763e187d10efd1ef641087bca537076c2d552998dfe1dc417c52978d1e4a56014802b0b7d02360eb808d03354a4e156825ca5231574324839d08914a3e37786c2894b200c40287cc8937126c05c84a4a51b177437184d8a5171a8417b5289802a00ac1d352878dc2155c1a581e2a4ab0d9c92a528580fa11cc1b38418a50717cc34746cb8dde1b2a940c6ef0c4d49fe05a80b90af549f605c80c903c149ee1eb8ec8a4f3018435583cca4ef0f342fdc5f30bf61a3a93ac0bf018a00ba939c6930b9a49c636b87d7100a205a0fcc1f903f61a3a278c6ab09e2018423983cca4df11d420c526d8d4e1b0a935c559089d49a633e868909e5499e35286c8a4cb03e409252638ab2114a0f4c0b3018207920f1c1e9016a078a930c64d0dc9497e2cc925d88de128a92dc0e924b30d0416352578556199a92ac07d08e6104227bc4f70cfe13c2929c59f0b3a1b92928c5970b261b92927c46f094602d42bd524d8366077c0f086f30b2a1b92925c4f309e21aac924524380fa0d84921524988da01841f3835f0799491e0d98599248b11bc2bd5243885611ac2085241896e12e4346923d05d148fe36b8339102620543c3523d843e085c017523b8d3a142c35b52398ac21b9291bc821102148d6157825ea4671a4435a85c7246320043eac8150fa948be13986d70ed61fdc40c522d8d0a48ae32692298ab21b92913c53b0a39124e24984990199489634886990c261944911c6b50dd648863ff921f9042207a90ec10902d9486e348869d0d6d486690c832b0666296290cca6d065e2e6290bc333066a2bba90aca6d066228d2909c4b1096600ba908c2cd241f0cac190520d83fa0ab411d520b84520912359c6910d65) (ReplayFast.packedGroup 6 0x2d406382c71b311e6609084de8e9720543fd86788cab0994129416f82de19546ba472f8192031c332460581ea01c430281608cab04c40a180d9034201546a280f50e5e05d432a81c882df0cdc6ba816f0e5f1c8c3978033006e34446b593390e7b09046cc472f8262351407a814301b2068402a806b0e0e2034397812e8e6b031c05d81eb03e24ad2391c3cf0e6a36d43918dab07c236da39ac3e31b6d1c8e0988d4501ea01c40a180d90342032405a8055025e1cbc40687110e961c8c0e5857d093a106c21f934d1a211c8e05a80bb02ee05e46908d11008a10fc04d416f8262351407a814301b2068402a817502de072c32ad2f50e9d05be36e81bd0262066c6a280f50286068402a812f0e5e2034383816f1b6e0f3c2be80c9016a162c6da83e1093a10fc6d5416f8dba06f4098819b0286036402a806b006e05ba302d2f50e7909360198179010505be1208d99018e4e546b541318caa35d40db92e10192031c9858ddd02de377c098416f8d9a19ec342807300ea4b9c6c44131a61636149b981af0262050c6ad4131a6c605bc6a793730342032406380c101760154366813102e200a401580ef083204b439a87f30e461e6405782a3046a36c46de85e70c0a4cac6d6416f81a20932098c1af02de35540b787570342015409880ae8eaf0a6c6cc416f83420324063805502de093409880af054619946de41319a9e4dcc0d0805502621c82126c153048a06bc06480c701b203746b18d0725d24c3c6b0416f82ea4c2c0a98245035e068402a86dd0db201fc068819f25b60994126826d015e1c74406874b02de1d5c173834ca5b703446a7937303420154041871502631ff439981309bbb06dc6dc4ddb8192031c22f84631b9237746c0c6050cd1353e6a781b705e619546c0930b1b1a054c12280c9018e030405d86cd0466376c0169301083237743188dd29a9f19546ba80c9018e353c6efc4690cca4b6a6a7d30b26e6377c3c987970f3220343fe87f30e221c8439a8d851a9e0a8c6de93011b754c3e318938e9bbf377c9cb423b8192031c06080bb0d9a36c494284191b5a00b41a9930f04754e5e17980c9018e030405d86cd046600b49b84ddfa6160bcc0a98245018e030402a8ddf0c6208e46c785e70bfa4cac6c352d7818e030496b4ddf85e6031c06080550472179c9958dcb1b9a17f46ef4dcb8c0a4c046e5536187aa0ee29a0c5e704694c0606480c70bf219a232ad373035e4c0432a8d5581b24d046aa4655a6024d840a98245035e06dc0d080c9018e0154120823f1aaa35a432a87f3272d4e7623492daa73335849428d5ea72f1cd40d08055028604c2980c0c7016a0b1c11f833726014e3e3328d66a6034d840a98245035e06dc0d080c9018e02ec02a86cd1ab635ac06c81431aca361432a87f30e6a1d4409681c901de4c029b0c153048a06bc0db81a10192031c05d80550d9a356c6dc8241047e089c11480d91b3235ac6b28d8500e619946de84690c6202bc6d88721250a10643fe8dad06a61e5c1de530d816a031c163530182ea05c26a7c1af1ab6050c0d080551a9e3484078812e9a9f06bc6ad80d9036e36e40d080c901760154366936101f634440b8806f02ea02bc230845b08ca4d3c6d84757834202d406386db052a353c98682c08cab0a840f880730e461d5c057822b0bce195433492db1bb9360e00780af26021bda6b4cd691b064c1e03d93069acb07dc6b2479d8f061e7213ec07704fa097a9c6c2ab0cc94cd699a80aea6fb1c7c0575311806a015406c817700d61ca4088530b80f64e3a6b2c07b04f6098269bcd651a6d4b3607a812c9a53017c9be42d380e6094a122c9991a8a091416992e100f21a1c33d86db035e4c2c1858311271e0a4c0748341272d308e34892cc82df01e436e86cd05520b0405a80e502de4b443adc0fb033d09166948d4525c201e44cc86cd0d0e1d6c16981bd035e05bc0c482eb271a0c546118b3110061e2440287590489200e19882b9067d1d6e3488d291a8a4b8403c89990d9a0b4c0de81af02de06249c692cd100e200c3fb88050eb61e249cc82458d0e19ec988824504460c429cccadd15da4de6195833aa6230ae461052a3a5461d62697c32b067134a61048d4500f21b3434382d3035e05bc0c482ee90ab0a9c13142d393320b4c18988549a3f208c3bcc8150ef121566a292e113321a1c33d830a85a7351497089990d0e19ec1858d4513320bcc68f89bb10aa273c1958d29062a286c34892cd100220549ba877906460c9416982d526f134a63668a0113761b7436c87870f1e20543c8877910560c8c33886ed0aca159c2d28a0a9a3f4b8403c86cd0d0e19ec36d93991a3e05240a18d1d262234ba68fd2e100f21b34343867b0db63554694813f1a3e4c469b080fb062205cc15480b526220b049cdc2e705294e6612193991a52353c09f82e71a3d4e660a481431a3a0b9c695476581d20b1a38cc7650f8e1c629cbc2a9058d4e56072828705814ce603b80e5050e4ce29c9d3770f111bf637e87aca7230824177538f83fa0ab4131538d8d0e0c4c175538b855208ca9c4c6b5270b1b5c400881510254b7e05792df00d535966b28d29029e33ba6b2c147028a33c269bcd371aca050c67f537f85564d7235bc6910952141429e86b6a6fb0aa496b49999b4e26641739384933326649ba8d2126fe)) (q (ReplayFast.packedGroup 6 0x356c6d8872302861024001806a87f71cbc06380c900c6055c12b80ad03724c2c6828d2c84af018c12b80c70192055c05642578e5e018c0ab8461001204c4985931703420154057871f101e1e8c39d931703421b3412b8163001636146d68dbd250a10246d84257816a02ec36681751b0a36f46d68d5b250a05dc0bc8db11a4234443188045080e106c04d42538e4a02ba004c157001206cc69d400982ae018c06480c70d9a02b4004815f250a36049b5415f82ae36b2056c23b054636b46c08dbc801302b46b081b902ae04c4031930b262e068406480c700aa1b34057871f101e1cec3b08dad250a3604129815f02c2002407a8259263234e20afcd610e421ff439985650342057c6aa8d5a84a7018c11dd30b1b0902b66b081b90caa1cbc05687fb1acd02b6031930b02ae3414056815902b605d411d8131262e068406480b500aa05dc0bc825708ba118c9a18d331a46345c99c92dd1ade09940f682530ec61ff439992f484af05e4056815902b6351c6938d1b08ae10041fd8265050e37645d882571ae237043b187fd0df134169a884631b211956031930b1b924cac6b0813100c64c2c98b81a100aa02bc38f8721101e1ff43b087331a0e05640ad8175037208ec098806326164c5c0d0817702f24bd468e8d0526721952696c13100c64c2c98b81a100aa02bc39087fd0e66055c06380c11b0e354c6968143259a0bcc11c85fd1b1d37260ab80630192031c6e586689ac3055c69d44618192031c3668665273a37246ed84609a8f1b3496c4d3b8d9a36b46dc92850c0b14646d841578262018c9859317034201543978d3b02ae35346a08d47054602ba0abc6cd2602055c5e5930102ae4c740d080551ac24c8468386051a614c8698093209ac34c040ac8d60a6034c741d8930082af055c69d872f0262018c9859317034201549949331263a04c4031930b262e068438f880f0e764cde0b180f51a614ca669d872f0262018c9859317034201540af9329266302bc995cd85054636f2994c1a10e421ff439993210aca341c6aad2f51aa94c8698e813103754c7669d872f0262018c9859317034201540938d551b0a36f415180af0e3e203c3d1931d264236c298ec13100c64c2c98b8d3b034201543978dbd1b0a0a8c05780c9018e030405d86cd1ba710646e983611b55055e1d8867b0d0a055c6b081b1036613e2987c3b126b135860ba8d3b0e5e08ec098806326164c5c0d080551b0a36f46ad82a302ee05e40578d211a221c7c99c92dd101e35ac13286f70ec23582980c1b326b1351e69d872f00c604c406480c7018202ec3668ddf0832374c1b08d469a57106c20a412f827e04ba32acd2d1a0a34ac96e81ed0ca94bd602a8143025d4b9e05a92db818e0b1295ac647246d377e031930b026209149ad8d4c881318c42044dd38e421ff43cb8353005a01541ea9341077135a617982329a771cbc2338dbc8c0b050c302423b9b3203240638665047509ae99783ba847734ec098806326164c5c0d080551a26341c6ad8d4519d636f46c28db903621fec69880af01ea1c7c11d880f0c62146439d87610f4605940b1840708120c7c18e854d0dce00341ae835b04d609523fdc4630d9a1fec2348d689b470e342f14d6988ce06cc0b74461a50a374a135c26b246d08ee0d08461015e1c843fe8797269608ea6b0c063261636140989317019202ec02a86cd006e07b4007825506a618c49b84d3b8db206f4031834f261634ec15c8b991842093c6c24d3b80c64c2c06480c70cca344c0de81310dba1b6c69d8d4500fe05e40cd8293146934ee0648dbd1a761174231846726d934ee0988d4500c64c2c98b81a100aa02bc12187211ad634ec3fe92d71a621ccc1798143259935769988dcd08be37526aacd551b71354638e80ae9a874ba46d84d3b9ad6369c18092d69a271d5c6c240638192031c33280628e6b368c2fb8d9c88c31b3423084651b6209369428dac80c7018c0bdcdbd054a35d2031cdbd1ac2018c6dc416fa63a374a031c16f00c635d40638241047e35a2031c16f0262018c69e82411a8505be2348ddf0262068406480bb00aa1b340b782451a7a05ec98b8d4126b602bc318928508321c8499e8d4906a60d843fe8d470f2e4d820bdc1311aca08fc69d416f82de06c46ad84691bbe068402a8071015e018c38e880d0e2201c406380bb1b0a097c13e8265049a3442031c4691bbe068402a8071015e1c843fe87970e3e203c3d187610e761c74406871102de06c406480bb0d9a05ec94284150832106c1a9873506c212049748d511a26018c68a8179269d344e0388d771a1600e40bc808480c701c402a85e90772018c1ea93371a25354602a8d511abe35746b1c5e926c11cd605d80c90d9a05bc0d884690342015403880af0e3e203c39d87610f4605ec20c8353250a1c843fe87970e6a35446b18d5f07b24ca239ac16f036202ec36680c908d2068402a8071015e1c7c407873b0ec21e8c0bd841508364a1438e880d0f5236d46d6858707b2121a0bdc07108d206843668d5b1aea1cd46758db10a3218c45e48255080e102418e831f0dce05ea6efc16f0362377606c8d5a82df05bc698417b8c8e002c1ad835d246e05ec0b14d6182de35560dc8d308ff71b342318467273105be6ba816f1ab609046d38d9906821fea6a7c6311b09341e0d98d5a8ff7) (q (ReplayFast.packedGroup 6 0x347605687248f5705ec392c27d00c601c402a87239b5a13ac6988db701ea06a40a392f6891b04c49c686fa84fb018c098807100aa1c8c13e8d1d053236f42338d991b6e350c14f83db0346053c057871d0e4220343fe87070f2e01ac00183b684fb1b340318009026215ec2be807100aa11641ec8d1d26160a646de8d85054612343d587ad0ffa1e0c3cb8725077602bc0ae827c9a3b1bec391c3b10d9a018c00481310af601c402a87231a2e349c6998d091b7a357411d82a31aa602bc68e8db09aa7068c6ad4d1d86b20aa402f800900aa1b7436c87210ffa1e5c1de85e7046a009468e80ed0b55349e39180090d9a018c098857b1a2e36c402a813100c61b34004857b0afa0f6422c8d269a5b039468e4d078bce34b2391c13100c601c402a938d1b7a119c391817b1a0e1e5c3fe8721015e068c6a1cd5b1a671b349238db49a0f119c1d880551a660d4c1ac8d3b267e341c1dd4d3b8d9a34e603e84189a67119c02a83b7077a0f6c2f48d7e8e4704c49c68dbd0e46015409880630d9a00242bd857d271a36f41ec84671a5b1e4c1dd4d2786b20edc3c9c793101a1ea4246413180c611e40988dac9a4709046bc413180c611bc6da806308ea36c4691806308fa36f4098863117b1348e03184751b621154038806308fa36f409882a300aa057405787210ffa1e5c1ec8359076d1c8e2f48d7482af0ee46d841318476018c23e81311b7a11d423c84550d0619ec309815702ba09f45eb415782ae0a7c1528d72826308ec031847d1b7a11d423c846f0d0619ec30981310e46348c685cd0b1a21348e36e86db00fe108c2278bb10ca62eba098c45500e205740ad8d2307fa04c4685c1591b0904c6031847d1b7a11d422a8d0d0262342a691c06308fa36f423a84551b1235ec098c2a502610ff601983590846021438a87fd0f2e0ff268ec05f0552033268dc45d0532351a68bc07d0d9a10641b08021082a1b6c15483fb019a03949314d1585623602684c2a90cc91cd632f82410e69341e1ed8dd09a0b02e406582c48e474cfc5eb46f788fa0a621fec05507b20eda0abc72300e2015405787210ffa1e5c1ac8157076e0f6c6bf415786b2015405787210ffa1e5c1fe413180f601c402a80af00c600241538d6502b2097c1318265003e07ac098860502ae370a302c6dd0d9a1b6423c857b019a03b407485aa82af1c7c40786f70e3a2034388807100aa35b468a803702ad04c60388055015e1c7c40786f70e3a20343888605006e08fc6bd8d0b06b204c2302c71f101e1bdc38e880d0e2201c402a8d6f1a120d6401981318262020a1fec5e907790a66158866484fb194c5ec4159854e09f2031c0631b71055e682808307fa04c60ac800e80c7341c03181570c0a36f4151807d273a06ac03880550d9a02bc38e8721101a1ff438887a90f2e0a646cc8d3b1a2e36d468e81309a3309a468d429982ae4e7403881ab00c6181414c8dbd0546015405787210ffa1e5c38e880d0f5200241548d189a3b09a42358d1b9a5634123fdc0b9058d0a6668381570c0a1fec03e86cd019610641b0835305324e740d5807100aa02bc39087fd0f2e055c6de80551a7635d46b18daa8ff71fec683c0d101ba04c23fdc06302ae36f415186cd0c0a4a149ce81ab00e20154057871d0e4220343fe87a91a361fec3cb807d00121b342b38d171b6a490c2358415083200841a980cd1a0e125c3298cd89a37055c9ce80710356018c6de82a300aa02bc39087fd0f2e1c7440687a90c0a002468cc3fb1b6a1b349428d171b590fee03e86cd08d603b41fd84189a2f01541ec807d0d9a159c1db848706a6106c20b40638476361403182a70df71cf46ba40639b0a055c6de860500c605ec366807d04c600b420b841b083211ac0fb825f04ca19ec94286830c264e740d5807100aa02bc38e880d0e221ea468286fb012e159c999848b1afa17a46e2406380fa002406780db01a203740318263003e03342358da104fa3462682c033010d1bee685823f1a110ee622b805506b20f641dc415782ae36e2230c5e70cc1055e0ab846105620aac14c80cb017a14640d580710d9a3414942841525d210ac20c83531a1e197c2f387fb00aa119437d8d069a1f036c0688d0e9a0f01543cb83b907aa35dc1208d9a9a0b0ac4155872282af118415882ab0532032c05e85190d9a1c8c942841906a6055c6be82411b41055e0ab87fb9af209046ce47239b3e09046bd44618cca146423b8db087f70084066425788ee19920afc07b055e098c01686cd08ee10620abc07101ba0f649814009801206cc0d89382826336e46da8d110a32350a031cd8d1a1a362c28c92e91b1100266ee80630262032406386cd02ae00246a492851b02377a004c1570262018c98593170342032406380550012057c0d881b3015a1184057871f101e1cec3b087a31b5a360499b86cd1b5a4a146c28dbd1a6203d40b2832f063e33ac6dc8db10c621024203800d06b60d742a686e7256a09520afc00902ae04c4031930b262e068406480c700aa1b3412b81b9015a1cbc1fd815f250a4cdc39d880f0e3e4dac05743fb8e5e055c06486cd07f6100432ad28526d510066e68d5f1aba11740bc934287f705d41fd872f018e0324031815704ae02b40dc800902624c2c98b81a100aa1b34057871d0e3e203440787070f4636f46d692851a62) (ReplayFast.packedGroup 6 0x11c49c680ad01b636620aac0ad026303746da40ad815a055c9ce81310d9a4dac6de8db9250a119c1dc40ad854204c4056806300e20154366817b02aa4c2c68980af0e3e203c39d87610f46055c11d816f1b6a36f46d692851b6210043188409080e002c006841b02c609540ba826504d23444073809e82df08ec0ab813102f601c402a82a1015a05549858d13015e1c7c40787a30e3a203438880630d9a36d46de82511b6201f4974846b1a3234420abc13102aa0ac46da84710cd217e46dd4131815a1b34098845508b2115c68d815702de4a146d8416f88b2348a0abc6cd264504c60ab813100c6055498586cd1b7a36b46c292850639055e0988157053211ec6d641578262055c0b780ad0e6a35d20b7c47b1a45055e0568d9d08f6345439a8d7282630c7c09883d900c6002402a86cd02de09346de857b02ae15f4683416f863e05bc985932b00c604c41ec807100aa1b34057871d0e3e203440787a90f4636f46c28251126e12246958db082df0c7c1d880630d0619ec0b7431f82620a640aa42a1815a3662098c0630d9a05549858131054209346de8d8508ea0c766d8863119910a860318155261604c499583d900e2015436680af0e421ff43cb8dbd1992194c1dd413188fa093423b80cb015a01c402a8131047708ec0aa416f8c2636f40abc6cd1992194c6634155815a1bea098c75702ae02ba056c06300121b34098805f055202b422a81550cca4e746de846302de03b40668657126505be3668dd71b9e345c2bd415588aa1b3422c845d08ae05bc6a3857b1a2a345c6e140ad815a05540bdcd531a6609320aac155015a04c4154805f00c600240bd86651b6a36f407683fb054203320bdcdb508da36b20aac0ad02620aa4985806300e2002402a81550cca05ea0aac0ad02620aa4985806300e2002402a815502f74cac057871f101e1e8c6c28db51b7a0fec1288db082ab11c46da40ad82620aa402f806300e20024366817b015a06a46a980e9049a34c406684eb00ee01f44658dad1a2236c40aa83fc815b05ec09882a900be018c00486cd063e02b414c8dbd1b7236b49428605054310046d840ad80e201540bd813105520c7c05680af0e3e203c3d1930b00c61b3418e8ceb1b0a36f46d69285054236c218fc17b02620aa4985805f00c601c402a86cd063a4cac057871f101e1e8c6c28dbd04a236c403e8dd2863b05ec684813084a30d64204417b84a205ec12684791b5905ee1288131261605ec995806300e2015436680af0e3e203c3d18ceb1b0a36b46de928508f236c46dc82a18c620a845e4840706b60d7418f831d0dce107c210923684a305ec098806300e201541ec8353035209346de8d3108ea36c41ac82a10f4a1ff43cb825086a704c4985817b2656018c0388055015e0d4c38f880f0f4636e46de84751b620d64150435387b204c40388055015e1c843fe879706a609461288da686a7159498742518552017c18082390bce0eea0bdc47d08f609340bd8dac849b06ac6dc417b9b4e11dc23e80b902620aa40bd92591ab505ee24081312616018c03880550dba1b640de85a702f602bc12685871b7109363668bc5196e09446c2417b82620aa40abc4610e421ff43cb815682cb1a44911413180c61b340988455271a4dac1a9824c826304c46da806300e201540b28db91a8611bc0d1938d02f60d4c0578dad0e4213ac3fe8d310e6619520b2c1311b6a03b46758d7500c601c400480550d9a06ac0b2938d02f636f4057871f101e1cec3b087a306a636b403092851b62100406682a71b0a07c4318840917920954203800b06b60d7418f831d0dce191c0b1854d246d1006366807b1a9e24ca1a9cdbd1aea1b34341867b07620d4a0b2c1311b6a35d403186cd0d0619ec23684711b5a184c0b28dbc87731b3422a80090af6018c0a986dd1aba371403e841525d2490c9238495033636fc2008dc707c229d21a9c61302cb17a4663413186a635d409880710012015436683b90af64e342be817b0e460f643c981648773018c038847908fa11d46d68dbd1b6217a41ac83b905421e5440787a286a7115422c845d08ae4e346a3427d80f60a9c066426b80fa10520b2c05507b209aa098c48100c601c402a86cd026205940b78db91aea36b40d592851b624e340bd8dbd015e1c7c407873b0f4609f4150416f8d9a116c22b816e82cb04c4031807100aa1b3405f80cb08aa36e46758dad03564a1423d8db102f636f4057871d0e3e203440787110e761d843d182a10006002c006835b06ba05940b1832f06a6361418f863104aa101c3738647083e48da1a9c15904be34441328423010d0a8620484031b0a108c0ac8d1084fb1b349428db100c601c436e86db06a6002c1ab81631b5608fc0ba8dbb1ad60fa42ec804f2672113c1d4413180e2015422c83d902624e340bd8db9035602bc39087fd0f2e09ae1d883b707760d4c1ac8d3b267e3752098c3d908b201c402a8db91aea06ac0988dbd02f617a4135413181961164031807100aa11dc6d88359026211841dc41318f2a1e5c40787fd0f461c8420180af08460a84685406380c604c406c80dd1a8504c63d5848d261609f409886cd1b5a4a1468a8d1326d61c923d5c13104fa1234154866500121b34031857b1a2e4dac68e465581ea4bd2246c48d0ca209f43668dad0caa1eaa246c48d1b79)))) (q (q (ReplayFast.packedGroup 6 0x14d269ac049013534ce1358d3906c2498a40dc0eb103534ae6958e8a9a6305fc0414d2b853e3ac2693c55b033d3496691917b07c245ca691c3d507b645d2690c2ab08e2198a2bbc577096a14ba68ec1b5020205aa68dc64d08a117e629485f88b5302e405b86648b4716a437085a29a33041c0b54d17836a04ea68ac4b50a9e15bc2974d1381f606bc0c4816a9a23088416c82ea9a1f0b14065849e9a1303a4684932c8c0703b416245ff8bfe180c3474d0b8b7e1a3a684c34101d24c540c8804505160a1c04d88170aba33f2683c55f0dc9340e1b583690d1d340692981e299ff0d8c1d34cfd868e1b9267dc46d079933e625684d88fcb0a2c3f24cf586861b92679c7190e2933c616b82e899df03b41634ced87d20f32675c0e5058d33162cc81e6988b06e409d4855a54e0ce2410c2ab0589207606381de903716640f248198aba1b9240bc12501fa0ba240ac4ad25951d36389874c90270d8c1d548118e16072a38cd31b2691034601980d10e31203e2ae84da901b0b84347480588da12723fec28d0dc91fe69a2871c8fef0d7c1d347f5805a0ea23f9c1f904411c9e9a493130e4d1fc697781ca8fd70d7c1e647d98fb204ea3f2c44301391f8e3c786d68fbf0d7c1f483aa8fb3040c17547d78bb20eaa3e8c7150e5604423e7c35f07511f26073843f01391f1e1af83aa8e33020c38c82548f8703ac0f047bb8dae1e3c19d436386ca0d8c34747b9808e0a34223809c8f6703ac24e435b808a06441ad430f8d5e0c22183c3070d020c3a031c06f00c51eb6030927689e313c427947ab81e64c422e5c55f250d01ae1f1927a80ab015403545c98d261722202c6930b9505860388160811301bc044425580e609520b1c07102c5020e0378082877b01d420243b780b60eda1ddc05b077908ae02d83ba80b30164115412d80ae04b2201c0750805101e03a8406810b01bc04244cf8d2a133a269c69509a5134634a84d0899b1a54266425980e6096235ac6910d691ae634886b889971a5426547a9a42e48522e6c6930b99171634985c48b8f1a4c2e347a7900a1f8a3b8c8050ee11d6640287588e73201439c47a3900a1f5a38fc8150e3d1da640a87688e8b20543a2400f8ffa003a395c7fd0e551e864068d508f2320343d0478f8f221e3a3c0c7910f011d763c8875c8f3f1f443e747978fa21f0a3cac7d10f651e4e3e8879e8e931f443a447838fee1fc23b5c7f70fc91d863fb87d88cf3208433c475790421faa3a9c8210fbd1d463c187f48e7b1e0c3e4473b8f061eea39ac7830f591cce3e387528e4b1fcc3dc47238fe61d4236bc81d0dad1c8640d86d68e3f204c36b471d90221b5a37dc8190dad1be640b86d68cf31fe433c400f8df2003a37bc05f27151b9e35287008cd31a9c363465580f64a4a302c0eb24bd104603e8410814301dc050409d80ee0272119c05f0465104e03e8412882f01f420b423780be08da11ac05f046908e602f823884c701ec131425d80f6097212fc07b04bd098603d82608a631b3429845338d9a14ca29ac6cd0a6914be366852e879b01841e6413b80ba04ea04dc0770135026603b8098813f01dc04f45f980f248720b6c07902d905ae03c816a82e301e40b845378d9a14da246c07b10a9122602f920c88cf00246804461801233fa210c00919f9107e0048cfa883300246774415801233b2204c14f039510060d883fd80ba4bca1fdc43f093d0ee63fb876a86bb0d14372864904410d6e0718077013602640f082a103bd0d4e3799228863f01740d8813a863b193414842a18de648aa14cc01d00560f32128c0eb093d0936370834a848b1e0c3d340d580de0354138803d010508ee03c81b700c905ee0048cf482e703a415482c482df07d41104157878a13d20aac0091a0504be03d9234815f0abc33440ad801233c2043c00919e5019e0048cf880cb03b423780cc80c74cd4043400980c6002402a86cd00ce35149ba807925c205cc0568029005603bc07d81551b624a1420c84171b5a032c22a847708d611d420d806504c64cac6dc8073035a04bc057415580c64dd46a286cd00f200240b980fb1a4204fc077801d0052019c056824500ea05546ba930b1b0a344c3188dbd056205bc0ab81ad0dee36e20abc05502ae02ba0b7c45508be34546d6415780aa1c843fe87331ad204b20aac0670e7904be02a871d0e4220343fe87a90e6605540978d3482ab0f6424441318cf61a1427a40ad8012036406d93251a1d019e03182450012015436680671a8a4dd46de807902e64d8c01580fb1a4204fc0568073054618c46d89285083236b422a846b08ea04c46da8db907b206b496f40ad80ca0a9c6c2406780c6002436e86cd05564dfc0988d451b6a01e497f8173003a03ec056806326ea35143668079001205cc07d8d21027e4d8c02a845508ee11ec6d88dad06b2019a056c0ad019904be0978d24815b0394074819e80cf0f6403583b7260a1c1a032c06300121b346a28d8500f24c9c0b94063815a036c6cc8063015a055c0aa8dbd01ba002403382a91b6a0fec6d886310d9a0194500406782ae018c05680d101ba05546da8d111b7a4ba46d8863102de055c0aa8dbd00c602b406880dd1b6a34449748db10c621b340338c4507d636ea0b7cd751b7a1b34341867b0c2636b42f48cc482af02b406d8d99015a0344685415582aa) (ReplayFast.packedGroup 6 0x1dc74082e71f120d040f08fc70a9e15646ae8ff72082020479d8deb04823cc2820c07d00f645444354f899dc6219443782cd0a721a4496e4e819d0201ec86e4e81817a00941198265016201ec7408e6904860b148844e8180f608fc7404edd817a099405882c51ae21b8418c896b12063b741a74d5d8a720cb434888b712661a742a8854f0aa64c0448586471ab93b7612780bb01623b74499854f03c13b7605d80b100ee01e49ad905105ce21bc42b81e10aae1564490890b021e020476e4d71863225ac0338f891ae13f1e05e8025046601ec03c905520b609047194f8992063e241a080bd004a08cc8204f3b80ee01ec79d817d1f8d410603d9145221a09047404f8986820cb41328077049e3fe479488b710de1a747c44ff984da099c7a44f89868a1b9431d8013004a0d744858f198a9a3e926b8d2f7063225ac4818f191ae23e241968265265621d4771815b269e4d3449688af0a8e4cf27c4c24f1f113fde434815b12093e2698889329ae301e47fc824f1ae24d6c82882e710ae21bc4a081c11fee3e2409f8e2c9ff302f413280b100ee01ec03c8f031ff241048278271058a416a820c07b00f241041738ee31f1e04f4417535b80ee01e413682671e093ca6794826921c94cf634e8fa58d224e2278cc6f304ca02f405882c5069d3b8e03d933d1dc605e40be8fa49dc74cf403b807b1dc605dc78c4d7184ca4bd2499c93310dd240e03b8079120624f62ad81db0335240e05e802504660cb405f80bb003601dc03c890310861584046819d26960d041a2810d0242019c372863b0c924d6c6b18d7112794d6e05e80250466247c6b8c20d26b5358e2a18d7092070cb434886471206358c2af855526c64dac27e936d8df24ddc35c536b80fa01ec49691511281358e4818647065a1a4403b8079033a043409093631ae2213c45985051ac61be26b8c69109fa1c8437c87951ae14d8e3488847115624749c2923a920701dc03c85390a9215140ce81211239210e196869100ee01e442188a7120e48ec9bb93610df214e42a1819d0242240a9b0c64112154d6e8698e59048243929acc4ff26a312a4266534d80fa01e42a8934ca69f008c0098124a2a3093c1ff9150a0a301dc03d80791dfe413c1349050a69b12bc29a534b80ee01e4173819ca08b1b8c0cd4ffd86823ff482281431c6d34fe09382f88ff301ec03c83271a7e1fe29a1c08112094d0637d87610b894cfe1069174a67b01dc03d80791e0641040bf8f8ea66f0a4c05e9336a67716c42e3533781620b1a99ac21b05291d5e3ab8634a6670be499386b4a5bb0cb496e493382b624ca998c07d111a3454448532d8d160bba995c9630c822272994c94f0c7a258a7c9c07700f23c7678e8f92a5df3f6c0be8f629e3b4bbc7d4817d1e394a6694c88249f273e4c82253278e06202a992c15b26471fe419153218c8222da98ec4a3089d4c662b2933aa62f159c28e531180fa01e4987c4b50a694c0e48c84fd12594c0649084fd12814bfe45584fd11654bde01180bb02753c460bf81771e214bd605e80b1058936e66dc84caa5e71a446ae4f939f2605fc78452ef82ee05e47734f2782fa3c9a970c2ad03fa08d296fc2a925994b76320824f0e3a4d1419052d98406081434752cd83ea08d2676c35f19d94ad62098d390aa63752954c41d08523d7a949c69f0dd54a1e2ac84350dc949ee1a082c29a8f11b424f4767805648dc90981248ebf48c435a4671896e13a41b5868e88c70efc017425980ba0962203c55b25510ef62d8840485f7013c40942f58482406a12cc06109ed058617a867105f505763a88766801b06a407a8160800b118c31882a301ae108c04287110ebe1e441de8407000a00346a3815d04b11ca61f084c900aa1ca40895277820e4b3a92fc05725ed4966027802ea46f16ec91ac6ad0d1d371e2398dc6a4530a2c164c0e501390b0e16480b705850a36146819105dd488690d92210dd9488e2b08097033d487623e9256a42f487c374521584524462906ca4d06662e3a8bac5af0b8d1d4e3a987d2a2e7163c6efc79f105137763d888249bb71bc43724dd98aae353a6ebc55709b1375625a85309ba703ec0b54dd189b21a242ee4dcf895e4b2a6e6c4af09b1372e19583249b9311f43334dc786ce0f326e2c3190cd1370e3d187ee875f36e426943a5874a00641d74dc181ce02726dfc049086e0d841d34dbb8d16178a6dcc7950e41094623582509b6f1bbc3724db58ace14ec2c74db18aa212bc26d4d558c7a35526d6c7af0faa171433984ca9b57086c1774da7873a137a6d0c6af09f1367e357830a9b3b0e5c6cdc4ad09b9364637985a09b1f155c6c6c4ad09b50bb616b82ec9b17200435c4d87873a178a6c2c6f91b034ddc6114d7f9aea13326bec6f303b60d326bdc4a50d6535e61cb928c9aef16e4017451f8ace147a6bac79510121aca6b9c8010d651f363e587cd0f5e35c69bb84cd0cde1aca6b7c5b90b6e00ba3abc7570e3935b6240858c9ad713f426684cb021a0dc40cf8453037a12042c84d69895e14ba6b3d393067535960ec81d30199358e9bb921a9ac304841774d5f8c761b926aed3850d65356e0fb825c9aab01d40398d509aa71f049bb86b29aa316c431b4d4f8de61b92194c2cd0651351e03a84630f41351603b80e3019902362b0808d019a01dc0cd4d438aa6)) (q (ReplayFast.packedGroup 6 0x23646b87cd0c5a1bcc334808d12d518b6046887b0f9a18b416688910ff24d3449d889f00ee01e44558e8110ed22ae48a807700f202040ad8f068ff325244b2934d127614ec44f8641049e15749a6893b065a01dc03c87f902b624f443b4891811a21ec44f89490c5a224449548958c2e1772448c96510cb150c34a88649113177c34582e8910b08342e6487b8de21f3405e80b1058a0d2a299c07d00f21554299486f86b2360a436c0bf0162128a41ec68d05d518be37886688c5b023445f826f8de21f34334408d917a019c3e6862d011a18bc41e934d10ea21b41378dd9125909be348807700f601e42a0815b059a0cb482e8f0704de4c8a436c62d011a1f343178875059a0cb4348863b10da1504992486d8f9a18b4046883d0c5e21d49a6884b269a01dc8c7850d11e612b496593431ea9218e1628350907b18b404687cd0c5e21d441e8863124d219616692dc90c7093c32082cd065a01dc011801300f6152c3fc8f3d02fa04947e4483d924218b404687cd0c5e21d4196854b0d3a1a44995871f10021acc2828856907312542d5462f9dba232c03e807b0c5e15842aa8907125a250412783ff229520be3ca84ca8c5f232c48e884f11661a7403b8079033a043498886b71259023631687cd107a20e4046934d065a1a4476e886b105e14ec91d88010e3e1904437408d8f9a20e443a808d0a72150c29d9311123102362be832d011a218c27e862e90c74d8c32089208c5f06f4196869100fa01dc317879f0b22120490d88010e3e18ec323936110871584227408d8afa0cb405f80bd0176006c03b8079032e023408688430c8e358c9b148398afa0cb4348932110ca3b7497f88ab0a861c843ca879f1072150c03b807910da06f40cd81970aaa218a436c54300fa01dc2c8858f0aca21b42b08555114e22bc254890b099521b62a1807d00ee01e40ce853310c704349ac88ae907b1f3441e886311564d34457815b02ea15f405d80b100f221b441c4863907a151c2be862d065a1a443e688630c8a1b5c38f8781100221ec90d88852606056c9af488580fa01e425a93190a6d21ee3e6862d107a1a442a3832d10c6191438f880124761b5c3c082cd269a0c8c0ad884a90c71a742a3857d065a1a44431871f10021acc283887b059a151c96e487b82ea01dc03c930111ee4d342568933259635c4783486380fa01dc31d86470c824d8443189210aba0e7422848638afa02fc05d8079123e4d34497857b02b6159c839483d8c5a13f42a3832d0d2220f4990936c907b0cb4348921b10024cac38f462f865a1a44404872124364c82316c7cd00ce21ec41e8889116a218c2a5832f059a1a7431688910de618bc442488d9f4e3e440bc8ee4910b1a741668889065e152c316888512063cc2317c8910a960cbc2ac8d5f1dd518b6348807d00f613f435988010e3e240c442888d0e962254316862f2295223603e8079094e12a46a1888c916b1a744658891121212a445a85551119242627e854300fa01dc03c86b3100220243d7879f1212133426581bd021a16440ce8561110a242e214841d1eb120f63e692f7269a223441e855f0aae218c0ad890a907b4d344468079106620f4431815b1ff641c40a38e349217218c41980bb016201e4448886d83c20704821483d80ee01e449e47cd80ce4bdc18c896b107a235c436887b1216218c488832f0d3a1f3444886f31abe3cc4444934d111a15047d24f31865e152c775d33102b61a4476f48b580fa01e425384a90a6a22323e6c69d017e02c403e80770afa151c45a863b12062214228844f1dd6222427e87cc9dd70e44251491190c60cbc34e86910a722444444934d0aba2234442815b12063b7e36b878126bd244643189110a0a20ca488c5390f9b35d4419807d00f2043c26684a7095222349988537038215943e6858e921721ec34e88cb1dba2244444854309fa1acc40088090f5e1e7c48481bd0b1e164441985651216150c03e807700f20674299810d26b22232485c07d00ee15842aa8885111a12a495484ca921301dc03c819b032e155408693511119240e31f8894916b1a4438f8801247620ca436c8b510d9233634c8fa4918f01dc03d864b266922d61a0807700f6231c45a864b273522d61a088c700ee01ec4a782e7116a0a52463c07700f2065c7c98874916b0d0403b80790c761b8c326819b1222258c43a85b1065e153442e88b50ec217141bf8927269a24dc0ad8ffc916b1a4437d486d80ee01ec149828f0c761b8c326864b04121a449a5886d0cda1a7445388b510ca171c197854d24e121b635a88010faa233499d8909118e21b2466c86f1216231e1978f189147200435a48678dc60a4a41ec31912d6019c48188a310ce232c4668edf1dba200441e88c69dbb01dc03c8e818abe24f6090819c919701dc03c893c907b1ebc34e807d00ee01e476f854309fa20243cf883d1d02232c25486b7099604340cb819d037a15842c892a911853a062aa931090cf3b743488867066a3a044668547270a3b7e34e86b482af1aac0ab4edd8c822342740c8670d3a01f476e934f118e3a0468a88ca9d031bcc74086e50ab2230c040807d00ee20f4468810f07fe3baa76ec6f30d3a4d342ab88cb0dca3a062a083350c763e926b8c081121535767d081791dbd240e18c896b120635c476e807b017a009411980bb0162) (q (ReplayFast.packedGroup 6 0x3b2c162825d1bf6117c749829b01a63fac0314e5b85ce165c2c981311cb649440308e5d00be39cc06180b30c9a0b14734c23d1d1d396e06180b300be0f4c7388e5b0dca1934162823d1d1904c6030805d02610a6e02f829d053639a27f6c43d0c22096403392509fd709a41388e529fd3431488d861c9fcb0084008843b09ae0e9a7f1c6e51fc310f424f4fdf84d2018a7e1c53d26a13efe06280b3085e127a7dbc2e71f0708fc87c4ed3804200441d58649074d24fe1d583a70c923b4a308cf830c223edc7df83d907b624fc1e7805f1f863d5489b4fbf9f6e3e0c308805f1f7e39dc7e1893fa18a24fa7e1d073128e17ae2f585e91f731acc90b87fe9f6f3e0c3089073128e0f3c06280b3123614047db8fb91d720f442518ece9f7318448398947123614041b886b910021ffc3d7921f2576133a7dbc61120e6251c48d85011f060f3c06280b307b23ee47db80c50166017c3eb8ff09f730f541ec83cf018a02cc25191da9f0710540308f8309023e147df8fb89f0710544ad8f829f7f184483993349f07018402f91a1225e3e0c7614fb99d8a468c7c1c2e7047e3e0a7c2c06100be44c4888912e9f0743ec1f190f89c1f47ac1f191ee882b10540308e0f1f064c647f44f8380c210547078fed079e256c7f583e11fbe0184707805d1f063fac0a385991f5a00840088d8f0ade0e9c7c2843f1f2e065c9a18ee8882b38341ed8ff31c1a184420a8069109910561e78e0d07aa0f6c1ec84149f0b031406080b3003a05b41fd8d26882b017c6c784151f863f943eb823f1f7110566c7805f0ade10547df8ff71fc1105620a805d004200442cb85991fc63e147d8917d074e050c21f8e011dda065c7ce934382f220b299ac84d0a1a251a4adc3cf1ea918462be861108ce0f3c06280b300c2256c2518ec2a66316c431e85c692b718441e780c50166128c4ad53238b6a177a884c6890cfa13d2769c01d002248e4092495b88ce41cc06280c300be39d476785072212256c2f486671da54c8631386250b6a178a97fc5af0b893fc6251895fa55244da308cff107b618444af8467079e0314059805f094644dc17392a9847e43f27f8d07325fe119c1e780c5016601847f851098a0e13ec49490c58d5644227f8c4a323cd3ede25191fe8c23119c1e780c501663edc2518ff08c1b184433e860c9f6f119c1e780c5016601847db84a31fd141262ae8d8c9f6f119c1e7907307aa3d547f0862700be3efc2ec8fb69fef1f5c7dbc23f1f6d257e23383cf018a02cc4af806108ce0f3c06280b307b6128c8d04f21a35e0f6c8d2495f894646aa3ebc02100221f5a438cfc91fed119e030887108ce3a6c1f191a2921f243c824817d1e41243e0bf81771e19119e95483df07c6121442c9321218a119c83980c1016607840f38193068a257c3728649121d4c8642c92a907c621c4030805d264204fc81a532190e24aa498cc3e300c23faa981c1431f09257e372863b12be259c4a585b1124e1ae2406c5d51019369e256855d1b4d4c0634c86e8a55341cc95492ff8a0e142442f52f98a5615ea954c06110e23b1291dc64d012e114a438d07307ae0f444b386b910021ffc3d7921f10e2248c2a192bb099521c691d83d7090a243c1e78859095a41cc4b386b910121e7c96288710aba1e641ce8626a4770f5c1ec8ed49c5b06a497c4e018182007491c816c88cf031406086cd0af6119a6f0cde51c0637840bc8e009bcb48ec6f2817d1c5948ee0bf81771bc546062a1858e910b1914442412b8a76207a094c12b0252360a8bec0210022175c1d543178d520c5c316514b8c961b92849c23f0482424c1a090e6a18b018402e83d9206a050c8624dc58de237127c9c6a9062a3e4a890c8b90452255288dc6a722114446030805f07ae0f8c73950d580be39d486a82432221443611e823f1d25442e0308ed70bd23b12838c0c50182018402e90710af5424e02e901ba02239840a1908c9c0b38140a08e189c1338740a08e08a017017c02e8e771efb406c0a190929c0f017c02e8e071c3605347be4e0780be051c0a08e069ca3017c02e8e51028e402a884c06100ba12b427a50e399de460284fccef22f941ce12c80c50182018402e857b0d4e41c625a84f4a0bb391402e90559d3e051470f5051a55a413e19c90418f1e20aa7fec0c301660b1a740ce811c9d3fee2aa86e49fef017c736910f048643427e4c241047e438a7e3c64b043636ec1744f9380be017416b830c9f2308fc7684f898b6a183a7aac0c50166128a79ec6890d1a081a79dc555033d3cc61aa83d3076d3bae93a83cc9dcb11ec1e64e81a13e090484a4e35819202e40f3441186c21042294c529259d35c696482329abf038c0c5809892b312dc1b6868e8aef154c2068576927b359c35c49338b420964249492f8336349c07d92ce9257017c11a80250199249e40087d50b89247e256891d8d5e1a3a48cc4b1075124461bd890b8b6217122d3c55b0b4d131633984c508092426371890383360664022809c912b16d444a48f38d5e13ba45fc2db02360bba45ec53b0ace146a45ac64d012e0a4a459c389073600ba13cc6450662083415c8278814301240504891918e0232137c26f112122be32985ec9123023444888c70c3d22ae885911b0c624482448c0bd004a08cc3e688bd12b221ee114911e8ff31a94316c6f10d89) (ReplayFast.packedGroup 6 0x1c6606f925e8dfb192491c441f81b6107c37e813f02823a7a37ec18f00ba387c1ed9026883f3a3420f818f0dfa3a6474f46fd879e031405984a30dfa106c06d841f079e0fec6f7803b00ba387c07887f11c8a069467981e88dfb036c08683cf018a02cc0108011093a363c1d343fb818a02cc1fd441f9d1a063c1ea83db233605ec1e780c5016600840088fe1083e1bf443885d9075210ec372928109451bf67f080c5018602cc677849f094610ec6a744678856127a20fc0611e41063e0c78061083e119c1e78fbf0fe23d5220fc467031e0f3c03087190dfa256c8bd83e3083e45e24adc6fd08ce063c1e7841f04823e1220fcfe1083d1bf6233818f00c2256c37e4d259b1e21124adc95b0fe3166412c441f818a02cc2518061083e494a393d1d507be47aa38cc0c324b51bf637e83e307c2473a37ed1d107be479a233c46700c242ca233c71908ce063c1f186fd01b6052406c80350e4e03c40d287f088cf15f4233472780c2017481a47198e3201848dc46fd8e32063c06d806100be05d40bf86fd225e3db439393391f051c9e030805f1fca44ba37ec0db02ea063c1ef86fd018200740b546fd82ee05d4030841f0166017c008890f20b241b483d809b088a111c37e824120d11c6638c81a500ba01840d39037031e036c0a4841f021a0f3c4ad92510b2636fc860819f10591c661e780c50166128c0c780db1c4a1d3c71d814900c2017c02e8727203203c438c47278e4e052408683cf018a02cc120882d093e030c0598061244610fc1628d249c77063c06d8149021a349c6df882c9c4b15f40c780db029203640e58dbf80c2036c0c7872702fe0f3c6df8fe11ece0f847b74dbf80c2107c92882588e4f05dc0ba80c101660074008809b087e10c43938d1502d91c9e030907b07c242020c7c06101b63a6c0c78ec488cf161c23341e982fe034c042418f80c20f3c06080b3004200440c784bf09f6132475983a70e4e36fc0f4855903c136fe030805d1c4a0504060801d2252213471d84f70ade05b20f4ced300c2107c0f44727879e063c25f8021002201842648eb3074e3b4c02e8e25028203c42b087271b7e04340cf4dbf80c2107c3728345082a030405980611d8e166c0f34727879e008400883a70ac23b4c02f80611ce60174712841f1b7e10fc04b8ec11d8601d422b86fd1d1e0a74070925f034a06a47258d5f1c75063e030805d1c4a050408680c1003a446c3938df5222238ec0b6818f1b1a2112888c06100ba38940a0810d22361c9c6fa841f01660044888809b013244a4898864d03d3018402e84f70dca0d142cd81e8a263018422084451d860f74759512980c2017471281411c9605dc416511180c201747128141021a21142af8d8c8e4f018402e8e2501e244a471d81a90e4e4442894c0c1003a4b3a88dc06100ba36c427b856f20e6246e48d85071251444601d817d02253b2e01080110aae3b2a87dc68909bd43e62ae84ad09bd438e06280c30ccd430606280b30886127a84fc5b50bb91bf667a8ffc89171bf4245505d849e48427f6c06100ba1a2433e84f89fd71a646ba4e9987b60f4c74c4fe5848245e2691c2411a453f8e120916281b7105406d4e8d80c23a347dfcfbf07b63f7e1ec91aa9f7f468c7dbc3e3234139a614d8ed507ae3b4249fd1d507c247ba308c3d507b6478214dc3db053510562b2825885370f648ff40db879e030c20a861105363fb449f83d907aa0f6c73480db1f6e46ac92d85aa9f6f0f3c1ec83d507b639a47f680091ed7031406180b3213e127a734cfeb23be164c8ed40db853624fc3088fed1cd20f6c1ea8009079e031406180b300be0174029801f0dca3f848ef90332256348c2cc8fbf01b60a74860849f23ae069420d864d0886117c12e8f6b1fbe455a734c3db07b2017c89b824122fd24fe20a861105363fb40308e691f0a24fc1f18fb7234124fe0308e0f00120f3c8f383df127e4742734c29b00c23f8c20a805f2262468c11f8e689fc303140598fe09fc70a6c1f08611082a3f8c2c98fed00120f3c06280c30166018424f8fe520ba349484fd26105894176030805f048244a27efc0331fbd3f9605983cf018a127c308841505363f8c2c98fed087a00243724fe39fda00241e780c5016601848f683e107c6474c8f48fe51fc53fb606180610de63fb47fb905d0b2e427a82ec0611ffa45e41f1917a9fef1bcc06183d907b63fc42cb8ffd22fd3fc687191fc9fdb017c7f683d907b6090489d8597226d3fb6030805f048244cc2cb8f849cd30b9c87d429b8c2210541e7806102620a6c7468fed1d8a3e147618ec907ba3acc1738e5d127e1bcc7fe8e689fdb3a341e780c300be3fb473b8ecf07a23ae47f582e71cc23fdc2d5925b1fe13fde02f8e770de63ff47f8c23d1d253fb67468131079e017c1eb83d31cea3b4475b82e71cbe24fc3798ffd1d2308f47484fe98e0a308a49fcfeb127e1b942eb8fe8927f0084008893e9fd7008400884d71d9715641d34e8d80c23a6c74f83d71d390a6e308825900c2017c2cb859905363a6c7368e9f20ba19a442f8699184614043ff8845243e431437485e910a50a6e1e780c501660a6c24f4e5b9d920f4c75e429b8c22105412c8fed05ce106c2cc85970b2604c41e780c30166018402e8053003e396c7628e291c9a398475c81a500861b947df864d0886))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c3744db9895236e290bc37f1b5948361069232a3fb14f42a4854318d947be0718098a3db190457551e98d4e1a3a895d12b0fb5477e2a486faa3af150c52151d58b5e1a6c9194d778bca177c1d08d76a3a7413c81951ab8d5a0c328d4c78f1005468625a88f29b731a546dc519b8d560f14277517d8ca240ca8bdc63d22f52c9e2d986530c652c2e59386450c862c2a593cb270c8e320a8bdc6410c7e2c1a8bcc4a709992a068bc917b15021514549517b8a8e153463051798a92150c2a58a84a2af011c04d514f83861eea89dc2b5052144de23585a0a26718fc31e8c76a263039c04d512fa4621ae2895c79509a53ed66d68d8a9f3f0db42df4eef9f3e3ed40bc8eeea25311ac209511b80fe0a5a888c643077511ce1b38473082543063299292914712a445150b3a4e2171a734ce6909ed3fe605b80b91ff1427e0e181bf140d4206355861294f3056c53c507b9a7211ac2294d4b9a96299a839c5070a1627624c1c1c3130535ee6bd858ea0db1fbc3d1890aa0d3344c2d24901814e240282cc0290056098c0658d38a09b031c0648ff8a06f1a243045035896e00ba6a8c63d1aa140ce35086ea9ad7158440088090f5e1e7c6b548a38b661a6c3a588a2a0331e543ed4ff984c600b469c4d538d3213f46a988bc9fef36044124ff189fa14046254fe58d1219f42774fe1872622527dfc0eb094539ee34c8e7b0fdd3ee630a909e9f0b1a9c2774f838ca631527b6c65319ad3dae3298cac917b12a445e4f6789721a3a7aac4b9026e3682798c5671fd13ca631e8c0e8d6f043c35b4d759aea134a793c4fd09a53c8606381e6894b129435c47058e0a1aca31cc5b30ca618e277ec4950b413b961c985e29da7013c2294395872a114a765cd6724353b1e1d0821d0bc53b060d780cc9d7f16c4746c6992465353615382c69a9707044e54d4987d6184c30f4d47838630926a0c63d19a124be2ad892e9a7b1a84910441988ca1062698c6db06b524fe7fc8f288813036420443bd8c7a0ef214dc4810535060e19781828c23184449f49118c7a24423d5c0ed1a8d147e01d8d3088af14ec28f42fd82921eaa0ffc1ff05f90d5e22b8356909b06dc42641e9807607a268bc5612475206e0808d168fcb06cc40d467b81ce1f920afc0710d9a01d46a592851a9201cc6a0930b1a7a057c6a686830cf63a32294c1b70a513a6637786689d2310e41428e8f013a005c00c825d0196104a747c0b701720974016841288fb11f415780cc9d1b17a430989569cf74ddc35a4e7583ea08ca734c8f30801392e2578dd69c931da413a4e3b841a19148ba4e27855208e2712c0f9002a00ac1d5904907510bf617e82369c4707d411b44778d1a0c32057c477015d383e906832b065e2982700d1a9236218c48a743bd86fe0ef26f7cdef19be190c6464def8c7e18f46424dbfa5de41e2692c97912ea14044c347318e623c9c8264d238aae136a393c9ef0a8225e214dc3d90e4d01ae14d8ed100d63b5214dc29b1c1d14a6084852899e712bc298495b836e374a031c0d708ba018a0c1c5410305251e2de802e924f1a647dc435786ae1074201491b8bee3b9232ac1fd0ca921c6084852d259d213623a92f8905b03e417f813a8cc31aac304465f8cbe032c33047f18092026220cc07100b606ac9978f3087f7190c2e243bb8d3616bc49386b4831f190c91940db909a13f4839885e814f0314059805d079e036c0c780a707760f6c1ec90390946029c0c780db079e01741dd83db07aa40cc1ec903907f63bf40868419200e05fc0a48d27105910661e783bb07b601741ec903907aa40cc7f0841924a50eee02e810d079e38a41eb83d31c4e388c7f083bb04b2017420c92508faf15840cf4737847a386238cc5d90e270b5c17746ff8aba137a2fcc53d0952132a2cbce7b1d2a08f47324593821a363a20fc6ff0d710ed60d28718814f0f3c1da818f014e0f641ed83d50b26476c765805f226e107c06184150b2e16ac2fc925b22fd17e602f8241226d165e0c782411fed164e1da80a7031e10542fc85930b2e0f541ed8009079e017c38983b5014e10542fc83cf00123f84928473182fe05dc78945f9879e063c1ed83d50012477c7f08ecb1a9e17e2389d12b1ed6348a2fcc18f07b20f6c061805f227609047f843b5879e031405984a301b6029c0c783d907aa0f6c08683cf1cd2476c1da805d00c213dc06280c10bf10ed602f91370fae4aa2053c18f01b6043475583d707a6029c75b83b507770f3c06280c100c20174010801109ee0eec1d385f99b6215ea1dac18f1d560f4c1eb80a71d6e39a406d8141083e04341e78ecb076a217c37785ab00be39d40618d8f0fae397c92d8e90876b3aac06d8141021a140469240a781b63aac0a0818f076a029a1ddd04920e6246c27d8501128d0ed6030805d09ee16642fc40a782820f4c078810d079e018402e84f7026217e42cb8d8f0ade0eec72481a526921cc439b931b0e261e743a780a707690eee010801107f63f841dd8e01074d17e642690730a0e217a1ddc10d1bca065c41643b587a60f3c06280c300be39c41da88530bd2199c75f43b5818a02cc2f383bb093e000c1ac841b03d23ad42188df2814f017403084f707a60f3c060805f0042004405383b510a64314355884509ea13ec28086890396217c307817502ee18542fc83ab1c71) (ReplayFast.packedGroup 6 0x51da9dcc0b527714bee06392faa8ef02e4160547583ee0982a39c361005d4c0e20b85b706c2178a714ce291f624c0c709547181e24d22803c4fd136938a6a378e290292401aa37c13d027e3932940c63f25014edea32945d276d4e3e198938ea8db0b9c0bd45178ef21d2c28b8322a8d711e41e65469848244f2a33c32b26bd519616b891ca8c7103c224542b8aaa12f40b4942b0ec614d2a15c555285614c4209816924e951860b38530a87350e47ed50d1a47a515c868545f8d5a514c34750d1822e0baa7e4c35f1dd539b61af94569caf39b472b8fc921a151763578f6691470b3434888a2a8b7177c34585b70b720bbca2cc117005d515e16c82db005d51361c7944ca8a70b74a2947c980921f22a2ac0c90799443e25a942a9cdb39b4887545385be00baa28c46f0939513e8b88eaf0482449a61cc2b10469275e4eb89d30a1630e24ebc50509fa275aa26c121169150c6a1892eca73346342c590a0a1db1594a154c41a23a43b411f8e9e93f74e644fd8c411949512e0b48534a8930cac3768d1f06492d2645f82ef05b200ba5a3cb490ca62d1a736c243047a39b2a23c12105e1511635784b905be1a3aa21cea122ca090488f544185e20bbc16b831aa87f086c14b543d812e210aa1dc6af0d1a0c22a1cd02d027e3aaa887d10f1f923a220cac1950dc950de2aa81670a6950d63b88824a867156c6db40fd81fa03fc347543183660662a17c5611a3550b63708198a85715542975429859a4a2e114928aa84f040c27a5425897a14c27fbcff72601508e2ad8d4ea84300440108061075a0fbaa0fc011004201841d683f2a83b1a643af541b8d321a4c3af84c71b09506634c920c881749ac699840b24dd30f661e85010a0a263261ecaf50a1a26424eecc3d0a0214144ee4c3d987a14344fb5417885e1b92a0ac37b2795504e355860aa82313d462284eea81f092c1fc86368c6716c4319540da27a460c1208ed4a8171bcc0ed855b10713ed61bf8fb4a813326429f8c68a80f08249ff52318d3248c21ddc3710775500e3799402a80b45b475582412249500e32786e4a803147438e53ff86360ba29fed0410dd51c0635286ef0e014fee3778838a7f30dec44253f78abe136a9fac5b30c694fce29f8c7aa7e31aac34789478b76251a9f7d34b005d4fb634e920ca7d70e2c26f53e9809e0ea49f3c02d044148c631e820d246148362d8863d24191c1634c8704a25f44bc2e353e5895a137c1b885cca7470cc49d153e3809e1fca139c27306714f3625b85bb25654cee25b9236a03340642fc506da0da4f32918c6b324624cea9e9c7d50f5e4cec9e984cca7c30c6c17553df86fe0dec619520ba0320ef23aec7dd0eba482a9eac31527a94f7618a93db8c32499a954c33125514f6604987d6a7af159440f47a58f4a100a8b9d1730dd94f5609082eaa7a704349c851a9866246a29e8c4ff13a14f3e09f9020a6c34d84320863d16514f362d88634a79749c448553c98a8614ec64c53c78a8614ec64a53c5845217b2139c7870ed209ca9e1c7390f1145ee1b183a8961745ec58553c1a03217329dfc4f309ea11e42bd53bd856235c29ddc5651fd131062848c40a773032424e53b7896e48f29dac0c909410dbe25b83bf06dd46a68d486d6a7671a9c18a86c8a76311d413553af896e1a3a73dc46b04d5145628a8e7aa75b0c54960451d8f7a14729d5c11d043e0bba3e0c7c10f6217e29d4cc93009206729d3c39b0bc14e962a48c7ca7470ae482853a18dbe0d423b1c475082519862da866085a70f141fa41ed83da003c3b182d2a3fb16d42f04661878a198262fd1fd18bd324e0cc819d01c60272630c017005a0e9a62fcc610a8a14ec62f4c6198c214fc64952358b6a48d26a9c3ff1aa54c5e254931696432c8431f864116092c8663d864716414e7e9c4871ea7334e644fd539d995e190458b539ba50a13ba9ccc4ff0a0631327f5cfeb099d4e5e200924a9977150c29e8cbaa71f0ae419c531d8a8614f460349fb941e278427d89faa40b01dc03e80b1017e4c72793c5431e4d470e8ff90cb0b0e481264dc53b19353f8e88e8fe31d3d1e662af84ad0f310fc603080b3018a12841f850bba71e470c2c590baa71f16142c190b6a38f42e48e08587238d4e360f3819aa5db06640ce80e303cd41ee83d845083970a9c12e411382264bb40e5538b86c2104a9b8d3710c7e190458653899992190458e538599d219045994b31966218fc3208b0e96632cc43238c8ea7071854364537f8c822b32827d04f0dd54dd62dc85b51dd54dce3208b228a2b308c6c287ff243e14543744fe18c923f82290c1530a414dc66468647165d4db62a3854515154dae1b08416a6c712b47c2536199be1914597535b827613e29acc5450a7631c29a8c5470a762a8a9a5c6ad0b7a1a3a9a1c0450133039404c53358d1219fc1178612a65f136498dc3710ebd4c6602683a89cf739ec59352f98a8a2aaa95cc69126d94ace355868ea3db18f48f64ecb8e924ae22c4cecb0aff16242bf92b1a5660cea765d21b1d961ffc2c092b0a5cb4b942a28547150d4bbe9778bf10a9a2992977c5450a8e297a972cc770a9a2aa23f7c7ef0f4e17b295dc04f0096137a954c2b9247d4a063298b2725ca4a4a81bd03709dd1d7e31e875f121548ee322871e905f20bc3ed52218a7a152463746e98ca6)) (q (ReplayFast.packedGroup 6 0x3b8a776c07d00ee01ec03c80811e863c0c1ff815b11a11cc63988eec9f7b15741ce94a2925b0e5c67c4907925a241c29d8904925b14fc2a2892c9f431e3c9bc4f8b8dc24e3278bc64d24713c56340868b0c113ba609f8fd09abb35747c54e7f9e2a40f40be8fa090df04fc7de445f88be21ba729c649240a0e4ca514de782fa3c5a487c90f1dd1235e72988d71bce099c6f648d784d209b472a489d913a258c12788d69ca737ac72982711cfd35de3248d76aa6b1a0417455339b8e33ec22755318c92177287dc55d073a43ec6c354e98c7e153438f4d43805612ec6a194e90a5d4fce9f985410a7a29329f9ca4f0a962eda9acc5450a9a294265bd35927e632daa97c2952a5b039404d5351a6a22ab42a08cb6a7fb4ff49bc552b866a151c38f552986fe242aa93c5ef2a460582a92c61f07e9548e38187e8aa43076c2d2551f876213baa8ec43f1a69546e2d793408073037401c53cb8c7a4f2a6b3c69d1acd546664f850b13e9545e27e85051411545627e85051419544e3568310a827093c19353c5a82642041e28626a4231a8c9e2513b8656484419c824b22755446195923ea84f509ca08550f809a5102a86c20d2661542e6a1950992b614baa83cdad1ae51fd600b87f4aa0b1bdc694950385b20ba2a80c2c329ff192c10d9322a96b192c2ef53278aba0e7426c4db99b7200ba88ac69d21b24c9c61150d9845252d22cbc59721b2090411f90e8a1b343641219114a603159c98041e982fe00ec06980830c8e07a2089c0f1034a044a8f2c0471b8144d66c7855720ab013426c4fab859a0c823a6cfab0e9a4152823c6490bc93ec607d80ff0a613eb62af84de9f5705fc82a4fa382fe05dc780441981be1062157c2af04c51dde3bb92109f3b168407585a49f2f1a542a5871e9f1b44d48f285e923f53c7e7c6817d02ee3c7a7c6cf0b02fe411a774cf971dd13b867c68ee09ddb3bb47ce81791f613e567ca81791f553e5e7d681791f2d3e367c681791f45415678d81771e0d1d360be9042839f034c0bf81e90e9a073a813d055029e050c8135151a2a229ea9c5d38b029e050c810538ba9fe3872808c42b2715386670c814f202153fe0a28e929c3339840a28e18a9fb08e411a8303259153ee01383a8807b00cc01e8e64a9f303d49a454f7a5b2098aa7ac4750a561042a79c475082107260d28143039153c61b283a8a9df1b9421e94ed81da127aa75c0b50192127a9c5c46b271529a600a8a68a9d306dc0b54aab80e601c47814a6980560ea24c0caab1302071c53452458dde16aa8e3c1b9248942ee85d91c6855b16d430a85de83fb07f41568232a9cf52ec11c8105018e04ea976d2ed03620662a72c16f29c70b5c189804b05d5538615587fb24ad537ea6785350a6217841b08762a9bb11a422e858ca9b71b7c1485137856208e22b8c571226e14baa6cc6ef24d9535e35386c8a9ab152c08784d2a9a716ec1e4860ea9a3048496054cf8d1214c429a836d0ec55336199833aa9971a3434084f296272c4c4c984fd13212c9658c8b2509fe2672589c50b0a0a2c4a3e2c56d02c64c243e253d585ae4f52a64c76b104d531e25c84f4a98b0c4c96054c3865e1c7a6c2c691065e15346c254c1862633c2950c6cd25414e6e937939aa97f013c86f52998d424a6495654bd835e05aaa5dd2c9046d1c2601a80f302ee03640b1870900a906b60d69470a973117c1ac83b68e5300d43944cf38aa233ca808c143202144762a2871e8bd717ac88e5031a32a17a48c441c981b207243858054a0530f548ee501780c2017c02e9031202e17a48145271a4e20fea6bdc54309fa35eaa5bc13f027a393aa5ac2cd05ed3bf62ac8efca8f71554a3d542f812e50ba9fdc55927f518ce31e86329d8f1934763490b8c7a242a6c3c6491b0d52461f587aa8a3f034c28f54878a9e521aa12c5552849373632594908ecf15446e6444d805a1d9a094c0570251112e22686e3089500e61ef803900a938b60388e2ca4771a4c91d4ddf8b1a377c37654b3857e0af406654b18a7e1be2a57c04d25120492a56c04d074d359e6b386b48e8f1504254810f099a1d1c0c154ab99d218fc6484fd39fa63a7c09f9026a9530a5c14a82bd04c5529e2b392aca94b01240268196a71b01e403b938ca94701dc03e8450a94301e403e8534a93f184476a549d826e517627a946b09e536e6a29945c91eb16dc1c785dc909f14f46dc4841909e141c2858840909f213c28688f4a9371a2c33e830a8e134c24384548d8aaa5232a4cc1db1a4d525e25484d0a92b15942d254938d5a183aa26c3a3289952462dc82150bbd3c8605b8f20a91f06bc967548da62250ac01753afa232018e11f8e96807f00fc031513d8d5e4eba868d1011daa08fc89e48bd843e43423e0c7c1117943760cf819b022e4372a45c2d7246d5226182868ea90f15bc6ea54858496054c1925483871e12c426f5473a8e62f1429f8baaa903191c3208bb0a8e714ec2a28ba8a2c70f340354f678d563d9a86ec079005d3d768a6916304d23d7249fc93f228a3cfc13890dca71b02c405d938ca28f4b3c0cd50df80fa51ca7a8c6cd29013cb679691471ea209b48734f2d9e5a099c1388f449e5b3cb413490dea903514c48e547f816202f4160547d81d2079aa3dc11702d20672a12c169284951e6153825e923b12d448e54778196) (q (ReplayFast.packedGroup 6 0x41c0b84d698aa235a290bc643242d227629e889c915f1a7c457451b838e146a384c1a30e11350e2078d429de706947794cc5836633122b8c54f0ae14dd60149374a8c71bcca9052af8c9a4a82870c6ab21c10a0614092aea7d715749f54d2d80ee34b2971c6ab29a506b60a081ac9dfb1bbc77e40e38322038a555c06f155544d62569134836b06d4971542b81ce5472226c0270899506e31e941a8a2b1a4428a4d499a92189a9bac01528554d2e0a0946ea62f154ca31491d8d9a247241cc559107141b631e906ca56f16dc9ba51d18a7a4c5a8e7c2dd26950da61af836909bd3b1602592b69d8706a4a7c4eb78ab216ac36f8448886f01241b0843707513ace295926e88ef19fc23b49fb9d6627ec1ed83d707a63ada759cec51d660f841ee8ec29d67473c1f18eb29d8b3b148e8411f8dde168208cc11f0232251aa83c5590c9212541c98448a7234e442e64983930607040e38a6a9307260c4e7458d8a8a0dfc27e9506894b142c25292c48a374de49c995428903163428d848107f25502acdc82d0cd156663b882f6ab2f10ec67a42af83ee0aba6efc5671bbd565609384f88ff318643fc5041838641028c0c1c709fe4602ac9c22f040d564633a82f6ab1f0b2c3a554018a82056ca00529b8ab64a6a81bc6ab078a40daac6c1bf26f1485e2a49216ab170f1435584ad09dd35fe0878d7eaa43156ca904d698ece40446b452118b5e4842992c2cd2649479e9cb8dd6a0834ab482094cc9d8b3b148f3558999ce194c67455878aa61924207838d08a1561635584f4ab070c3c09d54618c7a191457648af8b6622ba2bcc57928c14d4e349869518753bd610d9440964b01cc9a9427184e22c9477a5581895e15bca438d1506c255fe68e84f0a7334e648c753978b424e5c2d2557d8b6a4acaabdc4f501f25042abcc31519e155de34086c6aaeb16bc37f482d895a363426c804d075200ac1b2835f09de13d40dc813b105a019c48f53b785ae4edaab9d2a705ed55c6166874aaadf1e9c9084fa1a5721ae4382880b0b023e82aa1c50b0d714fd632993f4a7bf16049bc4379a7be30fc1bc8c688e13052438454158c7a5052479c393208d118eaa188f3026e118a80ec33506662ba2806c335065e2b82736c0611cd90ebe34a83ae84e301fc592900d04e24072ab6c0170052049240ec0b7103955ae08e8117128d55a60268812822b132408a5567833601140cc50358096011c0ce445f80ea117a07fc0ff2069559623684f6aa474364a919210a91717742db907aa7df0b5ca4593eeaa13542498755639ade086c22d556184362d22aacc0fb02d944c6022913081c7038c04dc0450135546610d873f8dc61cfc6ddcdbb05dd44fea2b909180ce1a3a845c02d04c1422627e92f29c8342247208e43047e4242720c243047a3902844d08b1c7e09048445139805200541105105865e4bca87fcd6f0bc13b668a09107047e3b6a2c3ced9211e44142c390fe9db33e4476c823f212a161c89f4ed99c9e161c76c4f919f2244e2a8bc1bf1acd538ea2b82eea65b4cb42f046ff86fe0fea1cfc39f0dfd4e9e2da8617274d114e3708452a87b538ca6053278432498e08e82eea2930b5c1748d9f043204dc01750e9837e0cec3c7854d0dad43862dd83c90c113d4e1e28f8882e70b5c189834b069a05cc1844f4786660cac5274f2f8a9629d2134d5172a31099e1348f531e5e099c7a350578dbe0d2a7e9c49524c53dfe63986431981387e0db92ce9c173f4c7058f7f029a387a705c1470282382a829c67f0d1a0c2a3f7cb270b661fba762c9fb07be3b12813c64d093d400e02f9558997703b492e4c9ba04e400a3a0c4ad264d1cfe1c783a309ae2d2238bc2db022e36aa22dc64b0bc50c8612782cd065a0c82201c331247509b610c812305dd091665d8c9b1949058e326943c81af1a2c33e8308810b38e482b823f20a5000e22d80d7084614640b187410e7e091438b840300060212134c269229209b4874426984e209a4870555f8dc2067aaaec4311b820064894555b88961934942855308a555660fa825488cf11ac233555785c20952aaac49f2aa2128c3268d4e88cf0fb42335553a982389a331c5f70cc5246e1af891aaaa3127c2ac84a2a6ab03b49aa554f820e0424303c6010c0e1a3a99ac2dd266a4d2aa44c56f259d041616f810529114d561559354a4b303640a780548eef0cac3bb425586c649620aec2a304aa057432e554d8a564a128edc6171d73192c990491b87d2246a045c08b033d27ee4fd8eb907b2476a4fdc3d107aa3b3a4f8c9fb13af275c7f8850d0a0e27c24bcc97912fa13f44c3554b85d24b04aa4c04b02492236282850b19391d363a6888caa8f090c880534789c613a49645003a15639140a390029ef316bc2f74ef7828e05340a78f789de703649a34433886633d2592cb2504da099c77b4b259de609a48074b1396262c92aa2c1392a871abc27954618aaa5182aa0c5610891447e02783aca1df43bc88f823f1d4116762ce87b28a4f06dc29392fc9f9f15ec98880cc9f8b3f3c70a82411f8954fe11a83109bcb05346f2553d86660cac524553b86620ccc5124ddd9bba17e2a79c3d907a23af2292c4330a4a53caa9cc017005a0eaaa9bc54b0a9a319281ec4ad25653ef61dc82749dc719247de489d8952043c266487580ee01e40cb8875113a) (ReplayFast.packedGroup 6 0x1d94099889905c2079c05981df0442156c0ce828d2866473430f41a990b2014c2cd80d505ce030c02e8e290eca04cc02f82f5048204fc7e0413380ba3a4c9e78fcc81ab014c06a8e61219a3ff474940d581aa09047fe8fc481ab014c42c80c300be402c86b8765219a444a029c8590186403c80a876500a63f1412082431ca1014e061900f202a1d9402f805d00a6387439b8e1a80a7030c80780c1202a38143b280b303be06440c4817503ce2164474806100be014c0998e6b1ce638c46f48e5105760adc03881a901aa1c443d084591cf2166486a41338186403c3b28133047a3a2a099c0c3201e030480a8e050eca166c05981df0312079ca7980a711d2018472e8e551c5e0aec15b8071035203d4703831b05e604cc23284591cc6166472f4e0780c2397430c895521c617a47334e0590b2030c02e8e071ef61d94704823d1c093dee0a68147047e3dea704c05d1c11405642c859b014e53cc1738e0703ce0304059900f03be156c80a89670c320c54890501590b214146c68922913323a415c80a70c363bd444c500f90b2166c02e900f05ce5724938500f9ffa216402f805d1c824e2c0a781451c3208f470d41e790b223a406080b300be250c0f381c7201e49c4a0f8ffd1c81403e47488591286071c06080b303ce01747268e292016507c11f908c85eb017c02e82f5204140067219001028e42727e2c85900be3f140a390e7047e444a7e2c05f00ba403c11f9014814f21642cd80c30166017c05382c10b2e0b9c7e29023014e23a415c8898a83f0b9c2cd509580be23ee8478e4f047e4252053c8590b36029c09880c30166018402f82c70b2e507c47d82e71f8a57f4aff8e8124a60fd2affc05d027a052471555fd90b223a406080b300be250c0f381c71d01507e31d86df0dc6192c326894b0b36017c06180b3058e165c1738209014e23ecafe896723aa2554862941eabfb1b0c33f84db283d408e02e8e95027e408a9e9c3110d1a13d273cc06100be39e42328e72a5a31a3426f527180ba3bdc70b81411c05442e02f910b1ced433602f90cc9f27187c2cb4da1812e3316326829687e30eb41f8458d8c8616324a8c6430b5e49c22cdc59b1f264f4c42f45eb80c2017c2f591a28b3701742cd8c9a88ef018402f805d08ee36822cdd5ff2bfa3e4c09880c10166018402e81e703be156cb00810d03124f4c49492d1290e09641748939198a166c104853d09520fbc37283710bb618ec26893c112a1580602e8e0aabff0304059805d2bfe077c0908e0aabff017464d483d824220f47d655fd9f26240648093d3a77609627c9cf9327a653ce05388faa7a7535c30c805f117248544aa53bd8aae1682900c63d27a547ae2a094c2a39b017c02e831b05ae544a866c23d2187090c73b5029865a0cbc51b429b85363b4481491ea9e2b56248e6460f8d161a04343868d0c1e4ef478a4d11809e3442764c32d065e289214dc29b29e63b2251ccac1066a28e283fc3932a61374630d83970d861b7c3708dd09e4b157c2704d798cfa19fc6bc4e7f846e16e40fa85de9b87242c6e186329abb4c2c147417d9cfe35720bccf2502fa05e47d74f259dce05dc7924fe7a18641fc0bb8fe69d8301e47604e7f9cfe05fc0bb8efe8b1743342c59200abf70eac1d38649264557e60d290b69e1f01bc03a8f0eabef1abc27a91090d0a1a346dc55f585722ccaaf9c07300de01d47a155f18aae1382a0bd21309bd36e689e8db8885b10b4a0b44bb897a12ec01755b78d1256daaf7c64d1fa504b60d28145025957b619987ba9f3b3e7427955eb8b5606cc2d055e9888a34d2af3cba50a1a26f2774cee91d2d57967b68cd8abc7195418455b5ab6a2a342a38c7ca3c712f4085447d80f611f28ecc0b50192128a8acd1e322b218c48ec55bfab7e49a2864d5e32192160c8e155e38b0a470aaf0c4b509e5577e30e91aeabbb0cd456941b5836a065a68ccd19020e03042a98d4328ad4c5e1c29316836b3cec0da55db81da128a968c6810d1a018427a4d3b837e4ff2595c1b708ea4b440158d3a961f1a04345860a8fe3113c3f884488e871d0c643864716551d0e3228643161d147628e8742abb31a7c2b386ecaae755cc19d55d784960c9242ac85528514f2e34993caa53b4a7422b55d586be51aa765cecb0305574e27e8fc2a9f7004ca7d55d18c2e4c8aae7ccaf0c7e31a2ae6c5670e0955162ba9544ab9714142868a729f0338340a38f80ab933bdc0a58dff828a37faae3c077051d571619d9393a726308aae1c23525c20aa414755c19766190c5ea55bfa8d644227cec5a503623e723efc04f0bb21f7a923d2472b7156f62568dd69f3b3e740ef85a4ab7717cc67655b9895a492c6eb5495837a52528a7c547229d56de085894697572eac2a38a4aab6b15142a68aaeab670b1c14755b183865332ad7c1c726f156b60e19378a527487c94950099f6652dc8045541896a5502ad5ccdb09fe32caad4ca070c7a282a600cc010ca6300a794cf291825569e0e381bf14a15506aa0852eab4b178c1f485deab472dfcad0c63d1709567e60d863d18415676509863d1431260e4c18c13155a06fc505557f941a27440e189849a8f336c6a38abeaa8312d4abf8dd4aa431a0427a551d96da445465654f99a3a3752834d4870ade41a2a69c6810d0e1a34a7b495b92b651bea5e85a2820f)))) (q (q (ReplayFast.packedGroup 6 0x14f42548fc30bf24ae40f3810d06e2105439b4e3f98ba30dc71f8e51a776518c4f8401b80363fa271fcc4f16aa2e946238c3f26a6308c400869d065a1ebc36a86d31b5a12a47e183712ae204342d8837910021efc57e84158ac2105253cca7918850fc61f88e3f14e530de313831b23252e9e7288c370a0a2e9a61bc9c1065626ca0f3d37710024d4c0f3871f0e2230dca588c269ca32e741958be08e6f1cdc6274e3f8a96150461b4e31a05a3aac0a190b89c5f4b641304e1d8d264d0246bc04f108909c6138814711ad386e25689669c3329fc4ba850b14ed30a62a0854d1851384e29f8a70985b137c03084b309620864109802e8bd754f42f58b8a8be317c448f459b817203240ef41e783ce166c6164429833e012491444239c32108c84681471ffd108e70c8e3e883b384c2148423083a3d5a214d19708523d62709cf5b234e109c8cc41a983520672099ced5220240ec09990ca9c1337042d54beb8426211248cc55f0242036c7928d23009e24625d3cba706562faa703c24f0eed3816a2a83fc9bf70a4467582949bd3206c9764ddb82421a349f04dc3aada0bba04fc0e5013d1d761068e3b05721d72008c011282d11f6008847c9b7300447604d8b802257da25dc011097535ee00895b69aef00446dc4d7380223b1208cc011023135be00895609ad70044a8c4d65802243fa6a6c01129c535160089562969300448a440ff802203fa4a3c011128d259e00893f092ab0044ab544638022118a39fc0110e7d252e008913e928700449f742558022095249ec0112aad24e600894be926700449aa49318022517a494c0111add248e0088fce922f0044a59490180225232474c01128b5233e00890de919300447a848c58022437245ec011117922e600893b691670044a2b48a98022513244cc0111691224e0089452911300446bb486f802222ca13ec01104f91136008844c90bf00446a248598022359211dc01104750196008806490a7004491e484980224902066c0110199124e0088492805f004401748458022484a41dc333037e0cfa41ac095052920be19990e88f4318f462c4755aa76297419a8ae28e6f191457f47118a7a152461445eb86560cbc52e459b8c8618f4618458d894e31642d895708a43025c2a988011ad61f546d684a70ce60dc429785c71a2e103410495db052d11de3268dda87f715241bf858d0cda19bc41783fa88b3485c6b942598a0a096220ac097285e06741fc852087e314f4797435d8c9a025c14a42f5a60e0a4a146c3ff1b85096690b8d8a83e7039c24f41e78c86313a0e4c6250bbd06a6a47819e818b0e2c3ba40c180220474a2c405381d23532008c05300220c64029862f002102ce10d864b1111029e324835280bb190ca5840218dc20d42008c01112010076313859680371594a3140118042006c4a180c10166017400e8011014e217c06289390aa2155449481e1024a13fc71440c58036031406085130af60962053c4150036250c42c850b0e09018696882ee804300840538060826304846b0868d1f59036e0908d610d1a136a053c92d218a187a030c02100360314059806107e60fd41c884a080430304010801b0166078405340d58d4245ca02fc32f2801008605381bd0036250c4b38021108a017c2b2856701b620d442484b501a9017e34c8d7a8043259c00d89430a161c1402f801b1286259c28580a7037a550c404879f1b6a245c4008779118a159406d88a91baa008416681530daa0c8a02fc01b1286259c05381bd00be1a646bd88b901b71594029831308ed017e00d89430a86259c05381bd0d3a35ec010c01b1286159c2b289670a16029c030805f25aa194401088c91baa3fb46899081119e08a480b886f1cdd008600d894312ce142c2b3921b0ffe1db42b2869d014e0b3417c80211dd2344c7f68dd501b500864b3801b1286142c90d87ff0eda1a7486c92d50ca2029c2b2805302620d14372863b25720cb400d813100c2017c01080111fda4204449914b1e2e187c1f84133806e072206dc06100be445449886ab24490356030805d09f21aac41d911510a5029e00d805d04b2159483886ab014e326c42f884510a6036c2f540a7803609642b280a710be211406d8704814f006c4a180a70a1613fc49440a7814e035202cc05905dd030e34d8fa481071a6478c401b8036216200fc12505dd006e061801b12ce1414491401b8036030c04180530de6155c2d58cf900ba0fb46c682e7212a053c0a28e2a803709640298083026202cc0ed85990b2a493400d806107ea0fbc2eb80530262017400e8011003e0494a10864d06ba0bbc34695208187096402980830262030c059806100be017405380d503b6166492683f507de175c30f910926ae420206ac05f00ba38a41738e412716433470c40a780a601741a0900b1c520b9c8498eaa81072164029805d003a00447058c9b03b6049400dc55700a61bcc06180c100c2006c499892d218a1664a9240598d1a348a029c0a729e6014c0d480590c322554871910a80b3014c2cd80a729e6035417381a91c26017442c8e29018202cc0ef81e7031637ec01d817511d2030c3b2813305760ae404187150eaa017c73b889912960adc0de82090636187c4b382f30bce01640f9893d0da644ba0f3c0d50b36007c00894f3014e0b9c42c8053018604c4060805d1c52) (q (ReplayFast.packedGroup 6 0x466a88ec53d22393eb66578b1706422f023dcc12102623eb410f93408117157c0908b9d01b6348caf886f303b6526434291e30dca022c3dc54578ade4d6aa29c9611aaa2532164c2870591469e2ab94169ad315bc68a8d69234e104a9d3cb6d0a0a26ba920c21f274d0f0630783c1116548f6920854d2479513625a856f23354f865bc84fd16d92a5e29d8a8495132a5ca9b8a88a3af475c54c85491515475e2a5854d18cd3b868eb8ee09ea719847a982b126b948865af854d148940fe1978b34a05b40b454d8547194540b62a1854b155d40864bf854d13cd3e8e81281471d2d3b86634854d15353a4e7979440961f1a343408d71161d379e18d80b299e73b847d18de7207d2bae9108c630a7e325256dd3e115b5240e749890318ed2b6e6798a94952f54dc54b4a55a05a2bac5334a3194aa28c41978ada94ab0cd41968a5496d32dd427e8b68911b2234810401f805a00ac00c8221003d50fe25a8dd50a5e3474a13c47309ed5086175941f87320e1c45954178d560f14256957b1b19273e4e7899ea6b715e425a942526b5500625b9410a7e31a34a1353ef85d20bc408e88b2a74b030417751cd818222cc1754b65a74a151c2a68b5c947f47345b28547147d162636a8588a7c3152c2a48a86a79f4f3c57349cf939e262c19089b0a79f2e3c1908c02a3db51848f68c18a76f0ba49db82eaa777141454953b7a27255226e1c2d91b8510163398404a74b28f42a28a42a6df4db45564b59a6de2d642a68a3ea6df152c2a48a3c9ea71aac7a9535597e6153453352f98a9a4be29a9c56f1bb5427684e8290a683085c42253078abe0484a4180db09b612cc4294afda01e36c2579d30715e618fc57e53078c82191c61852ed8e3a487c95685850f754b463268818a5674acc546853f15494ace2a6854118e54a865b1854d148d4a561c782d91e5d49c62ba8dda96b715342a08b5aa4832a8429f8a8695d70cd4575523d8a8231ba5cccb9906560cc456f4b9995de0cb45cc52138c924a828f3cacd065a2cea8f1d29b0f9252628ebc54b0a922a328e6c54b23ad469e2cd85a2a3430e34a9840e5852a0a44072809aa1d34b84874519981fa04928cbc0470096067a89ec02f125244f28abc4b921a945261ce95309f8b211426c4901923a16e44804f518dbe3f1264fcd1508e63d4263cca190c82266a632cc6518f2152464f513fa27e328c2a28c68a27f150c9d25121aa2a328c28589f8a23b152463945719a2a15c4209510b8c9650fa846c5b7211944061618596a1ff02dc69a50e9846a0aa414850e381d20b12301c2a90c05437e67286411659437605b80cb094135be7978d6ea1b312b4aa250d58d5e5272866c981037e070c50450c5944a191c538509da2ae0a4a84ac6af095a402a849c8530b6e22e2846c5b91e5d42062db95bea0e302e406481e4a0ab4a5407e4b07961632045838c830ca616cc31a824f175940b61988333145d2a262a48a8898cb150c2a28c64a0474a54a225021940e13f44f950178c86447280ac02d00320882679c54d18c511d66798475201d240e2a48c9c82cf07442aa8167120515e625a8578a01f12bc2a8950897d709b45f5500b8d1e1b7426d4fff9f9a00ba7fec33329d1113600c844c9fe31a242dd84db1e5f048c7974bc58a7a150c5e24fed8182067a7e7c6890c0213e27e6d05509b53f1637185aa8e2314043884fc1a26a0ea4ade4f7b865a2f5a7adc31329a13d5eaa5956d026e362a7a8c56f23413cbe08d802e9dd30ae46974edf8a9614f45504ec5845e524a760c16923c53a4e2a2854318c539e625d89429ce728ec2a68b4c9ccf0ccc7cb4e6381fe4aca72fc4b712cd397607d81249cab21140624e139daa4344aa386f7230530a66148e1314e929ce2828a729aff14146bf4113827a044a728c219005d207e3dd9495103d376e25685571bb538fe1b895bc9bb7479c6c74d818d9a153c6a74c43866a48ea61dc56f2bc130de2ac85aa974f04f42694b9f865a48ea5cec1211bb6348a53cc4b51baa443c40d84f189ee13c41e48dc68b87025c2b0819a83cf079c62e4517a43e4d1495685650a2e4d7a095c5670255145e0a98cf283cf2d5428b8ba50b86079c53e8c231fd220042b2877926be054c0ad8a78966b056c2a08ede94f333cc62349d99bb6136a382c6f52471170e28b85c28b1b1bcc9b74517a556079e62e8c3f03ce163428b87051fe2153ca43856f1a2a550468e836709ed1c166278c3f0d72200453e87a11f2d163661f858d0a2e1c144ec489d9b021dea382d41b13b916365d281e70aaa145c9a98c4f16aa1a6435c88010e0a1de42b2935f02a6163429845178a2e170e44e8ba48a2f145c62e45218ade518a28bc1e7174a145c7288ba68a2f313c61f86b90d320cb419586d50da61b3422c87050aca2fa457f8c331e2e193437985211895079e62e85c303ce145c61f850513bd276661d850513b1145e9a98b550d3a2e9416686b910021de49af8a79187e145c62345c383ce170c59a832f14e614146924b35973a14144d945c383ce170c44ec32f14f9170e0f385c30d3a1acc40087af173a29245cf889d1365170e59a832f1475079e62e8e3f186e39440f345178a2e1c120f3cb550d3a1acc0f38ba5187e0b3434e93531a7a311c28bc6b310021ebc2fc853d0a2e170c46641e790021efc3d78c3b1886) (ReplayFast.packedGroup 6 0x25d410d88c71ade0e3c1d188b327fd25d62f584c10d3a58a453b84ad13ce141c1998975267a18f483995a892eb14e49978a068a0f25f4283897493cf1a7435a88010d2220544f38a6106663e94a74948c94c320544f3897d12ee15145304a7792e627244e585470c7a298634e8a4d92e23e922f5ca770bd658a428284c10d3a1ad44008a611ace1a7435a880b0f1e2932530d6290d621a4453089c11c1e53a45f6839306363f1a53bd62914ee359c34e86b510161e3c2f5850509822936a2b8a4c94ef17acb14850513822e3c5ff45eb94ee1ac42f58a5d8436231c02c8d6f252a4ffa2f5c69d0bd61ad4405878f28ae1a742f586b510021f54b148d6714ee1304ade83711216294a2f5d6290a1a130434e86910d6a20045ca821b152e58bc5ef8a5d0bd653a25cad6290a1a49c434e84c114ee2a4c35a88010faa1a445ca94e92b7a20541b8890b17e52e5654986b510021f5419795bd06e2242c5ca4a939c7e299a53bd6290a1614142608a7717fa14142858a9318570ccca8b4a77ac52142c28684c10d3a1a44a038d670d6a2004899821b152e58bc6158ffd14ed44ce34e86b510161e3c899945714ed44ce34e9631102a44cc99e853925ca4c6c67c563186662942a03d6290a161434260869d280e2f8ab17c21b072e35baa03c81525de2fc431f8b931f49279e31e863f13cd1306b1486b113b2300426089f92c5e14044ef44c198021a7435a88010d6258a44ec86912b3a27e450985b10ebe501c260958ea80f1a7435885b1280e48cab17c8c704365104b1793fe98033004b148d670a0a1ac44ec8bc0980330044e8562f823a5802600c6b12c5227642828c04971f1a7435a88010d2216c45c7957102ca3fa425391e3180127662af812113b158b631f88cc9acf1a7435a87ff0eda0cac16682f9028a359ab15c92d17c538fe71f875ea93b527417556298d620c6c8c7562783822ba2b12c1bf1005588e2da903cac43155c496561f837e427a744c0691d115876355961b87925042b0cc21727fd585e463821b1f8e22f4174835f2c0958566d0805306b9584e358831b1079584631291ae907b20f476e838f1179583e4fc8e6713094b1e32892c70c2522be11488aeac1b0e3c459560b84824582467cd17119e058a688d4470242344441e4ab7a9a60a4250acab728ae2852b04cc670a8a3282a79d4f313d1581e82a812497a72f4c22c8bb0ac0b1a049f8560386560cc45684b8d95ca0cb45c656018d024fc41df88b2abff265482e89b8abfb0f5475055c9918e192c2ef868b2b9157de40e885e8f3708241b8940e8e671ccc3cd55dd9fe63b540a490caab934eac47449a78ece269a6c3c1bf13c92a5e6c38ee3152d566ea408adca1f74cac9b88d87152f423487d4a83952e2a0a84fca6d038e2aba6b7c8bf1a8a116c345826c9a97231c32588f51b9a17941d18d6e981f572484f8d4b181d0e7e346839ea10316d484052718d62079a7e7c67d1f9d0fee27e83fa9113468444448a991521ee676e87b88cc3185c33050d9a1b249c294dc6f325354c1e76e930681b7157c06d4d798c3635e26a1c5531a854dd60159374a34316dc8d04f0f80e23c3aaa5c2972a47123414a44818a761202a45c6a32a454226353959a88bf016c22f47ef8ca61fba331c543211111ee23d86628f8b0b5caa541ab83561f1208ac649291501060208114800706ac001550b8aa6542a394c14d0e5135ae4638d6a9a8b231c6a248bd917a4fbaa07c35d281e50ba794c9830c7a572484f8d4b1e515726533897f038e2aa2adbc04d102d55aeab5832f2bb955ae526832d145128ce5198335065a295a50fc32f143d28ce56e832f14652f86198832b13112b9e61e833113832b9c282850113812b9e4e2850d17c126c64d88ae7065a2e3a4d8c33106562b4a4b8c9b106660cac4b8501d92e60cd44c54b97a03a29924d8c973065e26c25c9ca65065e2e4a454cedd11512bb6ab58aed065a2e5aab5c33106562b72aabd557171a0cbc52f5561aac22e5c1978a6aaac72f041958c04aac30ccc1958a56aaaf0ccc1958a4aaa930e147e954f39516515e0df94cca7d71aac34594f31165403e34682e327d5374e68a847328ad11d680784130192374c23a5543809a0eb28bdc26d22f5550635583c52a7b12b4a08553b8d1e0d8c26a94acaa6f348c6eb5525895a363c89a811b12cd130e34885b10ebe130c33c4fad9f5a2db2a90cb2319b22de41908bd0aa332de42a18b6caa2b306c6538e671569542676e81318262507c6b0503b827e40eaa79c3c90c25538e6508547153152fe7368966a96714ec2a38aa0a93b1a349f5d3eb073d2d9e5b3854316e5525699e8b7298e3153c2ac8c70a80300ac1e49400873f0b64797839f11650bf68428ff321960bf476a4bb7976e14ec5dc4c9da78e3272a46c54713c94dbe9b78aa30a7e2a2a9b7c5410a9a31c29b6d36d26de153463d4d2387320e1c79788451a4513863b38539120e1364a4684e0a91f0f1435584ad2af6366aa46c4b11e5d51860ed855b293203ec0cd4d758daa35d220ac37108292b665468335161928be5178a53066a2b62517c32d065e28baa2dd45b14a60ccc5ca5179a2f21a3aa2fd45f14b20cb451a545f865e0cd456f545b86560cbc5334a07940e151c4bf54598312168aa13c2171b85059e05a8166a683206ca1351e38aca))) (q (ReplayFast.packedGroup 6 0x189c2eb80671a9d1f3618987cc96eb562476c4b5b81da343a04cc64f0132112a5a8d20922be18c48fc4b4f87b2480a5a6d1ad1d420f7c8ce4b47968e3a741eb8e9a968f0f6c7db4b4585de1a3426e4863819602e493e886296873a848d683d9234916ee34585bb0b7a2d0679782ea967f152c087837b2256244259ec48519212cd603b807d08952c861ef90a2960f1a4ca0a4af985d20bac025926495c718041864aad8486445a54ac41d1861286e6108dc519d10ebe55e8cb10a96286c087869514ee4e145198bdb075e2cd41bb8ccb18e2323c36686491a9d2a4e93e8fbe94f7388ca214a779f8e086cadb82f094cb126c8c64a618aae53642568d8d0d4e33e41f4957a8e23327c38843f18e4e14341f84a5f9932150454d4a5da23a502252ac9291126247a526c5450a7e153454f4a43993e373c6c795bd1a2a521c2b7958120225162520ca410a9a14fc5154a41944e15045814a3d947a153429f8a4e947b2ea42a08a4a92ff25fc5f7854114bd28ee5d6854d14a5285676f8c950a822a52503c5410a7e2a12498d237128e24c249ccda106ba0a9ca7b46e98da22c9c37483f921d907de6d088b51a2e058c0fb8939284a41624f3c9e70a1614145fe49e58ca62e0a4eccb5b147a14fc52049cfa9c6150c2a58aac939758242a4854318f5271603d8077266d270e3ea87af0b8a19cc26844159f8617e40868414935b01ec03b82949357086c32682ef13561a2c6d149ab8436231c1778d4d0d163b1a4d3cfc30bf204341b88dba933f1a44359899f1001268e0b2862b1f55267e2d8958f2401265e40a95812b791e6e2d8875f0f364cc24cac54f0ade50fa4c7d4871a2a15bc9a0497f8a9a14fc531492d8aa224b24bec68b05b60b642f1838d074200ba151cc9d278e14f465a41ed9aaa18cc6a882a303d925de31f8ad080c3520c03083a31131241e9a6890692eb32d42a08aa892e702dc131496f8436231c7e382e907120e6c4594775842609523aac2131a9919866b588c7043635bc6d59483074622ca2f5d1a110a622222c4d5f11a46084c02c44c18c924c848234403918e086c38b8dab0d160b641ddc86f08b5020eb148083077626b428685050a162d4c5b58b77102a155cade91a716c224b41b88b8122222df21ddc0831432020cb14850518020eec6018c2b15310eee60096290a161434041869d07761ad4405878f08061304a2b8a7a898356f41b885570d3a1ad4405878f102a469c49694f3142a4444a2b8ab288071a7435a880b0f1e260ca668aac8777020c5f38c13102a469c2ab95bd17ea3074496837122223062041d62908064e9c20183bb133e13043a089a30c7e1d544b783330105130620183bb133e26ac3aa896f06661a6431e875f1f4a0dc42a089a68777100cb1493a7098258a4285850d08060eec2c487410bd6155c4968a3b1ce62d34199962c8bd71d045218b4f16ca2d7419983970c7e523c7d2869b16e9162659e962116850eee26096290a1614342018589077656f41b885eb283a2d422f5d5bd06e21a4440a86990d6a1d7c4008a451ffa2d7a1ddcb7314862d3c1dd863d066614e49e58fa506e21a6ca478b748b132cf45a18b452b7a20548d38371070e2cfc5a38d69051a2d02260d6290a0a1d542018b6c87772dcc5a7863d282e33e41dd8b748807162420184c10d3a58a42f586b50ffe202c90f878f0eea4e3c61e90330ca2194c33089968eeb58a426085890bd61a7435a88010ef21f543ba89730662190499e84c7121657fa4b9c99517c2506a3bac4c1080616242f5869d0d6a20043bc899120ba26d22f5c5890982308c4008779139d16262c49629080614146b38bc08b1358a4282840309821a7435a88010ef24f3a201c4c10d3a58a434884030bd61dd44b9897f0d6a20049bb84ad0e8225dc99e853912ea24b426c95810a0e1624a7489e492ef190431f898e92e71dd42f5840309821a744c58973203a19043a08f1913851dd6b0985eb8806130434e85eb0d6a20043ea84ad255625dc4be877492ef25fc34e8b0b12ee4cf24bfc333066225b24bbc6b526ee200434890210ebe0dc43b3897592ea53a42a089e292eb25eca5889768eab1ac44ec45eb880613044c593ed1395100e260869d2c521ac4286850b080617ac6b389750aae56f43a0892d15e62e743aa958118523e924bac74116422e841cb892d0f3214e499e8333066228b22f5c4032c52142c28684c10d3a17ac2ab892d15c61ad4400877906422e2a2f5cae92c56190429c855f172e3e92201d6290a1a130434e86b10d221ad440087d513b2100cade8371121649c452a95bd102a0e1c5858d69247a1c7a201c6b12c52276434e85eb0d6a202c3c7850b0a1a13042018af92c4a3862201c8151616100c52a92e52929100e34e86b510021d7c1b88cf90a72100c99e8333145917aeb14850b0a1a130434e86b10d221ad440087d50fda17ac4ec8a932b7a0dc44858a5517ca53a440a91a7160d17ae5f1881525562fc45cb94e914c9130634e85eb0982192c10d89750d6a200440587790f1e44ec4de49758bd62742260c9750bd613044e2897f2b3a1a7435a88011cce27e24bfc69d0d6a20044bf863d2c1d271626085eb12ea1a744e289cb0c7a25cc2a58a4c93cf271427e89c892eb1ac44ba8a5d12ea17ac34e86b510021f54ade897d86e2242c50949758d62) (q (ReplayFast.packedGroup 6 0x7c44f88011003a0b9c18987cf043e126c56783a7874e32c2567d5dd13bd275610b89d38b6a11123e7c49b0e8d07c6008801d05ce0c4c4e98ba924fa1ecc73a87cf03e226fc6cd838f22c51f3e00e84ad05ce0b8435580672c461f3a4e9c01d05ce0d3c3708d8c8a0f141c4c349bf8cbe30c48c28edb048245024d9c2e71b3507c6008801d05ce0c6418981f1136608646cd837107520d7c24d8db100d630c49388c511892316c1468c3493674fa46cd41f1895a007417382e10d561f3a0aec1f102b916564c6821f042e17442ca4011803a0b843e68319131a087c10b85d1002227c42308594802300744c6821f0bb2174410b82e705c21f3418c80110dba40f431247ef87fe1fba4c6c3190c4d1f3e26e900b009e53c23a3c3a51d35165631284459ece397c017427186321892050c4dd0f9e01aa02fc62309362ffa00ec01d137e017c03380a680bf26fc02f801d06260c6413882ef1b1e370c343868b0d02111499680a104c2099c709899d131909c617189bf00be007437987cd06320c4c13881dd080242042f085df163252bc36d93bd071e54942b2946b00d630c47fb8c5c80bf26fc00e86f30f9a0c6418986250d562e046e1805f05de1a1c16d93f10bee17f41e5827103ba075418f80cd29960acc2ca914b04c109c6502801c80bf007418989bf1702370c18c86250b6a1aac17194af0bc6476c4c7863b0db61b8c347919904c22f842538045037a07742008b191b22159427189fb0e8e017c138898d987a2c0202fcd2513a627544d9869500bd1d1e7968af715ea2b3c4c6874714492e065c095bc937f007418c862702aa1bcc4df922b06a60c4c6478d8f1b86079c73984470886304a647c01d0632189c0aa86f3137e48ac1898d691b86323c98a8e7383ce0984133899d1c25323e31386f3191d35a617183530de61f3418c8313117e376c89a95bd1c3615cc1c5843d079a30024dfc3190c4e007418989bf1b1e0bbc1d282db03ce28140ee831f1ad12816379834e937f0c64313801d0de60c4c4df8dc3074a28140ee840103ce35a658c8c139962304c1f083dd1da1304e75e83e323b92c663029565093d28163138c8e937f0b8c18c862702aa00743e68313117e44d4ade8e1b1ad1267661e8b190a062672042c3e100d202146928a0502b626fa4dacc3d0a021434466832d136900763e683191826007454b89f11b8611840e4c64909820e341d088b3005e0bbc07c90811ece0722702c6890d1619f42db908105de3814abd4e6181920ff200ecc130f9a0c64189801d05de0b6480789f10c4e384a00ec3190626189c00e89f11b86384a00ec319003a189c36c82e318261f3418984ad117e048c70d8e610716165c11c80cb03ce458c21591d92492542c09d924f09ed398600e84ad0dc2136239fc02b0755007618c83131ce60b8c3e68319062622fc091834f17520072030c73f00c1304e74382ef05b20c641898e9d13e2304c1a28e6098270c4c18c8e8705de3a744f882d918261a049f8868b069e1b7c2ef86251d3f17f457d4c1393e20e940f38e610dbe304a74ec3131d0e0bbc34082db0d1a36c426d86e1069e0c7ca6581b3277d007600e823900ce386a743ce9d06260c647398e9d069e2ea417187cd095a22fc0918e9f12523b1c0338e8712ce53f42eb85969d0f3a741a784ad17520c4c74f88bf0f9a048c4948ec700ce135c17183191d0d3b1e26c86e30bc53a7e09188bf05c61f3418c83131d3e188c11c85969d3f1aac70d86dd10593a7617187cd06320c4c36f86d90dc23a1e24d8e8713e252bc99085e51d3732c40f34e87895a22fc09184d912ce18946b489290bbd35a631287f51ad139ce4f88dc31cc336ec57d4e5baabe0d3a6fcc56124460d1493048d79be60e94a7d87f50242036c46b84da8e9f0cdc2428ecf207243f47f7803701e20444395874f1de6090c863834122fd37d62f0932d0b7216dc0604df38abe15841d24dbb97e62ea41194da3a96e38aa23ec20708fa184a6b5d5471da92e0618c8b8082fb05f411f8cf29ad308dc2cb4d0fa65a048c6b24ccba1ee449c11f8eae991f2fcc2cb4c138936343a5a3cb47182512162428a0c98f7250c3114bdb99c22af45ed8c7b1995107620e8c8e9acf380454a4d4f8cbe0a6c691cc312361343e9908cb1a3c23b541ef91fe993b013c1d44c7b8d2640fa638d20718633e0c62c4b4191662d02242c48513d530ae26b838b240a3cba614cb4d03cd23de70088f6983b1cc44c24c13a3463f7c74f4c0180d6079a5ffc29b03cd2fd61148cf28c5b0c64a9a862c97e71bdc1a74afb95f64434730824121cd2bee88990c321ad2b0e026919893c32b0c5808afb222a2b3a00fc2e3009a007c1d549db809a0eaa3e1d2530f8526864ed89e1136644544d04bf1809607e43478d730b6e0882590cb2121512fbe2ec8bec875f2fbc1d78b8697df28cc95c4beda7ce0eaa5f3cd2906950e9e1d3849b17cb0d7c03546318c62481a5f1c02b00320492222c45b0c9611146a74be18de616ac5ad834e97bf1b44269939c956f04341719178888b52a402484452bd254b467f80b7156d2ea605b80c703c121b624d886d0bd52e8623695da973b00d40198ee687a337cc6fc83d11be9073606c81cc972f013402782f0972b3b3474386311db518463088e5a971f1bcc1a094ef171711bc2d24b818aae) (ReplayFast.packedGroup 6 0x398c11b8afa813f00442c6801100a21ee43e6831913e2027c170821f042e274c31291c8813f014400887b9063227c404f8313265a0bbc31286811d3e4fc204fc01100a21ee43e683190626045c08e82e705c635944948d450bc618944e9809f0b1a004204fc62513e2126c03081d103ae0c7c0c88e9f0c4a1aac4fd84f708fa07f47968afe80c31b7c1a7405180220c6418992ab00a24a6c4f8898d0e8d0146008858d093500460338010803f189c0aa401180220d043e683190626027c0308051039e0e9c00f92910bd6192405383a1284e27c416d8cf513a60ac4173821b0a0e01ac29382fc803f00440308051039e027c1a18341063230dc0be805100c2007c173804f20922fb200fc01106820d0c0308051039e30dc04f87cd0626007c177831306320b640309049013e158a1d3c4350865007e171804d003e22fc1c58e1b1a0a389c1e6806b186209c632f8ed8839f10f4acb405180c2027c00883430f9a01442f591a1014e484c823953109724ce433e85b521024e6c2258cfb238e3f92028c061013e00441a1831900a248ac0bec64d10320212028c09f06320c4c61380512272004418980ed02fa0044030805105ce405489c83132672027c1a08319066e2e04236927903ce366c20d80850afa30ec0b883a71fe638a47ba81cf219502164f891c880a3018404f801106860d043e68319062602146cd82ef1b86079c5f98c1301e601420bed2db027503ce221844119e901466cd80511a320e9c86840a1a3ea18c48ae4085813e0c641898c270022027c03080a108da03b41a1831906260cdc07986e50c7610bcaed8603058a3454ade80c7054e0aacaac81e721a205f450d8085172905f628083f1136903ce236801101da5542050c31906262e02001c0f3000502061548d7080c3027c00883410f9a0c6418980a102fa11ec03082e105ce4ce4694821f042e086c2ed89d319ea14e4283806b1342149c13882fd1b1e168c2a7921d0101149e40d852709ed09c61388e191bc237940a78fb28a0f0d7c68283cc80c311ec0be80a1013e00441a183410f9a0c6418982b10dc6174c32585ab0a0e0bbc03082d90ac727c4709450785c652bcb11838f1c4e197c7978207054e0b1405c83cd00d630c476c447b82fa028404f80110626158c37182b104362d6a040cb5315e62c644f0847b010229ca158c5df264638120bec0a1013e00441a183410f9a0c64189810705c20b9c10f821713a605f460982b10b56168c4d085270ae6495c61882fd1fea053476d42b1813e05f460983130142041c1738d9b00220d0418c89f1159d05f6189809f0142041c10d8b5b0021041e2f091fd1c09028604f83190626041c1738507074a013c2568d8f093602840f34107813e00441a183410f9a0c64189859505de1a0416c93f103ce2fcc2fb83a51cda363c6d88049020e384c0be82b08bef079c3d58c128b2b027c00887cd06320c4c28383a50fea135c797835f1802158e5c7849a8a0f027c18c8313184e027c0088319062603b45d1409f8f9a0c6404f82e10b2909c63988a49218a29fc76492b883931aac34785f32821027e3e68319131a09c417782d9039200441a18313068209c417782d917e61a2c34087cd131a018418c93f1292218942fb93eb013e175c0248cf529521a049f882d905b6072c23985070b46263c27585270ac61a8c0be8a7514e229248a88a248d472bdc0bec17d1bc1158e7148c1c8a0f1a342b189f11d56141c4ef8e291036311429b450780d212144af409f88b6027c0284271931a1f3418c82e30a0e370c0e4827088f7315c5ab8c490d4608a43f74271931a0c64008834305c6141ca5783130682370c5f986252642476c2da801d0dc62d6c2d589f11d561ecc155882108f602d44fd83fd04e11ece355861309ce1ecc138c27113bd1ece03484852381141eb1186248563141c284850d156109c680d823f1ef9007635592832af50046138815504e2004400e82e706320c4c3e183450562085c6d380a713e236eca0642b18f860d141388011003a0b9c17087cd06320c4c5f081f51cea07f471182b11b76032c35581e721c2363c9159139200652f4a438d3923922bd43d94be186321f0c1a282710022007417382e1062641240f38eaf17c20d4c9158c2f182631460278bec985f10f48e483e1225a09048bb4be1a4fa2a4c609806b009e204c502c35f24f126fe711940c83bb077480447c386320d3c37982710022007417382e10f9a0c4c82489f11daa3fcc8658149130a05dc0bf90851eea206c023940d25ae07d4711816b088a553c88441dd8292050c7c3401180ce00745f08217043e09c40088a0503aa07741738d8f05c21f3418989d31c461f0c4df87f780d61fdc60947c38f86127c2ed846d0c2226fa5f0c01d05ce00446c783a504e20c641898be1184f304c0f34be1803a0b9c0088d8f074a09c450281dd06320c4c5d1c49f08da2e0630881e684e3019c00e898d042e087c17087cd04e12d4e613850518692c666298b5318b644545d146118c22527a138c9d304e102066f2890f19e63b9c77785e9010230ba502ca0500210e9e1d38af79a4a2bd6281850d19651ece50c915907c22e521d3cfe703e30f846f04011803a0b843e68319062600440f889f108c22bd45d4927d0f6639d457b821f042e274c1d389be95ef27c43e74af58632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15741c59015078e026468d808f2aa90e7e2ae83f105e20ba454b812301e60e7c1e380991526576c1a440998892112c36f864d01324d9217ec3c905f90fc61f8808c85fb16ec1cf903c82df017c008816f04de5274008805f02de09bc312811b0bd6004402f816f05fa388c219811b0c4a12b403591d9027611049258cbb28851106312855d28864ce4aed8d0508d6346a219c62524e2315c43d8b56885307e45f882550d1e35cc326836d08910bf6008960505d105be2ae84ad0d5605bc0fc82fd0c4e183c175903d024616ec11083f18c9a481217ecda705630b94b11416f85d22a5c313860e80bf0044317805f0d5e0b5ca1e94c52982126c008816f1a060ac417e946b23322be493442fd8022126c02f94c1298a50f40b782b10d5e0b5c8cc8af915c50ac616b86af1a0612b448f811b03f235cc95b8eeb00f601f4a7d86270bfe304c47b416f893605bc312806b0022189432f8d2284f70c2496f834882df017ca1e94c5002205bc16b849b123e588c2dd862700d623fa0b7c125004605ba02fc0110c5e017a059c817003251ac1e68e6109e5017e02f80b3049b0044312809f93e246ba02fc0b300221aac02f82f105d61a3416d82d9013d017e02f824d0b6a09ec02582e5042e086c97a844484f71aac02f801105d21a3404080b313e23102126c0b302f9041e17490ef05b21bda059c49b0022041c31280b305e20bac13782db05fa079c12680f31699093600880b3020e09bc178862505d60b6c17e824d03cd02ce083862500be0044091811b04f602cc97a892905620b9494a8d0e8563189405992f5095a0ba4429838f251909ee08386250022126c13d868105b209bc0f38f2f06a60d7c5a6427b80be048ca96811b020e1894008849b05d20ac46e383a104f6084c775835f078e495c6098d668743341480a83cc8563041c312849b1801041e008805f2a0a041c17882eb05b60ac430783a10cc24bd417e43a185d6126c0f38b4d172e53ec73642b185d60bc425686270cc2087c2ec92f509be4fac370882101d20d32083c01100be126c091811b020e0b9470d962329f6189c614410780225414083862721dd041e17482d9020e0f244488f2e820f046c355953c80bf004408382f100be07863128a7a80bf004408382eb05b20b6c340868d05e2017c04fc01113e2504404f83c914ee087c046802e820f017c008810703c1093624d8b4283c31894ab682372885041e355805f002227c4a57809f1f8e16d404680fd233221240259411020e17f47f1405f8022017c93e834880bf004415882f105d60b6402f821b043207843138b4114f60f24307405f80220bac16d82f1011a093431282fd202a0f3402f42fd90a623d43719482849b004417582db05e2126c126860f079203cc4298c28849b0bc425686270bb2093426f42b180220ac40f0808c85630ac417282d90d02046c24d80111e5e0bf4312835306be343c6144353823654f217ec681095a586a158c11b0246004417482b10436189c0f08e1b14f5078603d80b1017642740f093a085630044174811b024612b40468e1b17e2189433e82b1079a0d7c94690148563189424d805f10a60e3c6a7405fa7d2017a0b7c2d71ead03ce5cb8e6c80a310043ec401180ce0044028816f06a603cc15841c985c655a2079c6f303b615842d585a501e615d40e442b1802216340b741c98ade5184967904482df014400887cd06320c4c0b786fd068a0d0c0e4839d071a0e844f888b305620bbc10b85d913a626fa158c7cd02de0144189831900221bf41a281c9073a27c41a182e71d5645b412190f4839319242b084c105c20b9c10f82170332274c40d83f082df0144008856106320c4c313816f06820d0c67a8f1703ce3414aed8c13088e1f5c090811d17ca0eaa0b7c16f063201440088627255627c48c18ed5039237e462895468393189c76a82e72a8d05be18c80510022189c189879913e23b548c181c905ce05bc0f38c130c22110c2368fbf0fad05be1738df90ac248e41a2919702de51a20e4c6271ad50146008805106820d0c17e83190f9a00441588051039210a424d834106264aac94489f10866087c2ec87f7159d10ce177868127e239b402494a51e7606d496781b7299510a624d81170242047417194ad13e2397c31287f70cbe31c20e4c31900220144158842916b64a6c0e4442984363ae4ae441c986260c643e6801100a20d0415881c909361ee44f8817508521b8c0cf81992452206c8cb8e290e9e277a214c4290d160b842f1442985de4eac10b82c913a606d41f8c625210217720e4c117023a0b9c1718d451aca24a4312932128f207244e986e32452081c0cd85fd103614a427b42b180a20d0400882b11be60e9467a812108510e9e00a94888563004402882b106820d0c17ec55b0b561694076846f093d0ac6008879906320c4c0bec9f1013f189c3e740518022163404f805100221f3418c831302fa0b8410f82170bb217542228e23255627c4a06417d813e014400887cd06320c4c454928913e205f4177868127e20d7c73680491cb60c7ca65946b0632004402888a906261f3404f89f102fa0bbc944868127e239b40248e5b063e532c2b2834503a2126c8858c6104c23cb40ba83cb0af6155437285d705622d5469e8b0085631d3c0e7cff320763b520bec8a918c24a2408e82e31252) (ReplayFast.packedGroup 6 0x15ce32186d6827f391c09f9004886710cc2b98af08fdf1a4ca8d4573886615ca3eccc5b186a0ffc62447cf8a9232123e2c097070a57ba3e1c7c3029e051471047c39c8e051c80247b38f5e2e9a3d5c3871e5d1d3e0a1902e8e8f52dc81747278f92494c69346e99faa3a8c0a490b083bb07746d18e148d8f05247ed46a397c6276a318c1231f890bf6351863105f91a8e8d98ea307b646da330c3a32c1918c61f083d31d4914ce29984bb0a61027604e81a88c5f387c48443a19c8a0e84851409d813a02d49674611896e47a2307c6030a865792301cf6b195d17de63289cb0dd2317a2f0c6cd1ff5174e612832b17b9158e2b18ce28b77580c5c645958d421bacacc88248ae70ccc51b45638c863242293d52f0521141e30e8f1488fb227c12788d888f73e8c8c744418d261a544f9442983c610a2219c335066229ba214c693181e356220ec8452a6d0fc637786c6878f27ac3218a1280a306c402843afa3823aac1ec91ba87430f5485243698a8e31b21b3c68b0d1a4a5476343518d2642ca18bcb211c890c3686689cc85fb3aac1ea91ba853331f427e8c6884f7053c857424d8e4e152c29e897a83c30e1c1df83f283af1a4c34a8ca6839756ac50e417d994e3f0c660417386fe32ca079cfcf0889028637083470335027e5998ce917ba336c5c488651965018e34083eb27e1017e68184f48023004402f8d7d00ce018ca6086af00be0044a6882d7287a027c10d8813014202c405f95550c5e189c60988fe8143018ca1e82d70d5e017c00894d12982027c10d881303aa4cec6818621062e03ca04fc05f00c6531408b86af00225344a60809f212602f405f866501421bc40b940a1816202fc251807d25ea1abc16b89f1014217442ec862528ca05f44fd85fd09ce0c320bec07700f63d74441409f80c6017c00894d1257a027a079c65f13e2189c3088c7080c7017c0088d7d00ce017c00880632c2e0044317806300be03cc0098027016202fc76e95550c4e079c1d58c1281e7004402f806303aa03cc0be81ca83ab4fbc1098219239905f6008805f03ae079c031802d005600640be88b5119e5554065826282fb189c24d817d0abe04841b48b42839700441a440f380c6017c00881d50dc20d1c0e580f302fa4fbc04b8213043223120eacf1702fa511c1448d0681e7189c01686f725c6017c00880f30397157c0909387288d018e008862f00c5041e2d9948a80c7023402f801100c622f4424805f002220f44f8961100565872031c063002218bc04f40f393e2577a031c05f0022344202fc06700be1bcc008834b00c61abc16b94c100be1bcc008810703aa03cc0b995bd2456086c8bd410780be1bcc008834c81e71abc16b943d298a53043e2919915f2008c18692df0b6a3f3c07f80998ae6245a031c05f0de6004474c80630132086c5f386272886004402f8e9900c6026410d86270de6086491582891bb20d340088e9924a61fdc0f3409980be1bcc008834b011a026400882eb0d161a04346806300be363c69486f31d320d3407481d5058a014415584f501e6029c10f8b5b27d6189470587f7134103ce9e283a081333414031804b05ca023402f86f300220d342008d13290e026405389d516b603cc2ed8dd9295d03ce74c86252b7a353c14c812481333a6431393b703ce549492383a100d5018e02f86f300220bc4031922b01320d440719057052d0266031801105e2017c3798099229629dc26b8d6e8133017c0088e990c4e041a040d5bd06be3f02031c01100be1bcc1a5801105e24d0c17482d903961a0434680811a0a0234345805f0de63a641a684011a2603a427a9487058a03cc15595bd250a466400c83cd278a029c5ad809900c6277420e409980220ba402f82f10de60d3468994870d021a3420084f5250a023407995bd0132018e87580631155026622593710022017c74c91d7075e2a5202fc01102f6004431780990d5e0b5c008805f15f20c2a02fc09929820784109805f0c9a1abc16b94c5002212b42ae891f023630aca5185bb08522a4c13d41e1813250f4a6294c100be004435782d703c203fc57c908123310786256811b03f22fc4771822081ff0b5c9db40a180f602844b140b3a052403452d409981fe0264008824d05fa02cc0f082f0816718940088a7b01650bf602f824d078e03fc00883cb07920d9c17882eb05b603cc429862703ce0bf460943c780f601dc046886707e10d9e07f824d0132017c008836700960b944ea809f8c4e027a1b3c3cb00220f1c17ecfbf0691093607f809900be00445d08441049a0bc4175933905b603cc225836710a60bf2126c05f013203fc5d08441049a371c0599339009610cc2254441802601dc03e808d0896231c3e3443386be1f1c1e6821b1a0902ce00882e90d1a1a04059424d81fe026402f80110d560f2caed83c72672012c172824d0436204caad424d85ca1aac12643c780220ba407984c105fb189c613424da76e0b944248bf10d1e03e484040ff81320bf407f824c873f47cc5a78eda85fb004c01380b1017e023446395550c4e0eac5ff40ff8132004417e82eb05d2012cab680fe85fb1aac9f8416f97b62e1a07fc6ab01fe55ea04cc05f002215740b783f105fa18946e3839f01320bac07990f881330bf46e3855d0246046c2f58099079a3bac67d80b904261fc436f88628133)) (q (ReplayFast.packedGroup 6 0x23165cc8a5d1199133e0338371098204cc16b82ef021a530467886b910021ebc45488c5099e129c9d58117058615c4347830315f515c62e7892b125104ce2a6808300220e6c260838911660bbc08b88a9026644842b888d98aaa1bcc8344571a242156c0ed9463253615d43e491468267019c04184c1115200441c9854d07120e6c45982ef0d321acc40086130f5e0dc40868f2712ee1bcc26784a70ae2130445480830a9a00441cd838911660bbc34c86b310021de408b810d07260f3c19b837102ea23640ed9463284631142eb813291b31a645808d751f59130646c85b513b21ab451482d709822f84ae844c193b253043588a290f5228cc4d384c1147928ce4e08c3d1846202c3c78a219dd2579a4d3c9d9145223644d3837129821ea435686b910021ebc510810d172e2f7c36688ab2571269ea608a3e91b32764a6087a914521ac446c850514661abc5b08689119a14e481688ab0ade292a46cca2913b253043588a3f0c922d8434486830cfa1ae440087af11b24e744d393890aa6292c372856f0de9292ea7c84f291b31ae43d488d9119928fe3d48a3d9dc24dc495c4a339dc24dc4466450598f214149ce4a2993b2530454b8a3321f61ea461188cd10161e3c3b38a28947718942cb4a339846202c3c789d929821ea454b838f21f6233451484751b6128a64bf938f148128864ec94c10d6251024ecc54d0d620f0454b808300223f845b086830d16029c177810d13b2287c9f08a3f25724dfc5c249d98d321ad4403876b0c2625dc4ec91151311276651890df1ac526264578bd892ef1a6435a88010ef25482309c60302c91536046808287830f0404186990022308c3ff876d12ee153450f89891466059416686ab078a3fa457a82f70ca21594093822309f21a243094989984620043ea89d92ad6288456892170a0a2622510c335110a0dfc52549d98da6308c40087d5002212b44f98a311c764bfc510898906e2375c3b38ad715aa159c252454d92ee308c40087d50d322c2c7d2854d145227645ac8b650de64d4a514c6991f4a14e461187ff0eda20043bc87d526be059488a82cd1fd20bdc0a986510aca088c6ea8a41041a221491983710b5a33e49e28a888a9b28f45d5854d096a15bc37993531c76466c544497798461ffc34c8a2f12ee2c2c7d2454d95a215345104977a47a28ec56d851724410f060418a29078225dc9b88a33119a2d6488a8a889467287c88a8a3092ef1a6435a88070ed620040418a2907821a444bb8a810e3e287c51988af14610f0600886ab0b6a57441e08be1a4821b6c8cc82ee95032a044ca93f292ef566ca408976945300442568397117e36744f995bd1d8e0d9c33e8a2897b744545624baba6b22eaa529d3af21d500167b191cb22a646fc83c8dbf000a4702514c12327fe24a400883970bc61b6c36f868f14a6211479e825f28f228a25e9c2b922892f3e05a93b4975333bc2968162974f44fc0614ba385224b8457d4ba19646150c58b40c381864ae2495c0bb016202f405f892b0b2d2e3e1b18b56891b350466c40e58c9655b45c7848d01c92e3eab6910b171e25ce4b9809a8187030c1344b978c9216d456185e2971f0a44147864b008a581a5c6c07b00ee02c405e95b296c319245b085de95f30d8c57c4b87a1ba33ba5c0c333229d2df6afa8c2496d3321c66183ff19c109ce198827296c33b943124b5b870a49725abc1f91a152d4e81a8c92969f0b64b0c4b219dba04846168399070e2c663aa802e962b2c549188caa8593011c1644b118a16401a581ce3b1625228e56f8bd5267e2f5a34dc69b16020cb48f38b2f162e228c58e4b01a6e2317c99e93e125e5224695c88911f4926de28289b693db31fc63584ff13d92be6aa1911f05dd25e64bc850b27752bde5e88a59094a26f257ac69d059a4cca579cc8b0c86337251ccbd117662f541fd8bc0943f28e41968a1e95e3086cb1786251a952b8e11e82f6959f2b3c553853f151d2b3e2a6854118e92a5630b94fe95274d343b387ab1b6129ee5e8832f155d0f069208617078129e63458d7a84bb09746ad8dc286a308341a84a7796fa2dac5bb83fb16c129d65e98bbe94e70c6c53b4a71846e388ca814493857a0d0424985aa945b4bfc51687d294bf190c634495186fe2542136c26d05d2084c5a04a539c4e28a411c4a49a11e404c0a18e64946f2c0c22c8b10945b1db4a144a2997520d3a4bad4b312e9289e652837f18fd28960918e1a94371aac2aa935b078a29e204ec1a9013a4ea24f9c8bf2a8126d64da8a6f065e2e6a4f8cce90c7a338a4f5c95908a110c621883ee93c34694afe919c93ab0ad488d432386462f424e9c4ad284213720b9c1731921273678f8f951dcd26fe46389289373038c89885aa936b0ccc1958a5a93430b8ca9d498f87ee0f0c250498d99a2190c63e4485890a277a4b1c0450249257e0918e551e5d24263228a268c63046c091802f06c618c240bc1c7102d23de336835091b31ffc90f88d88bdb16bc2f648f58c8a2cb246cc8c50a962aec8608ab8918b180c96a48ab94be152c29e8aa490cb21942a585411621224634d869d16d10276024809c910726e45dd8bc70d6e294a43dcbb30a922f02432ca290a7a28aa431c543179d21265e88543178120869e48cb90a7a328a40bc1bf14591fde0e381bf15611fc6a6e8569124d) (q (ReplayFast.packedGroup 6 0x1a645e58bc114b21adc4de4571951a530c5d94459a5c23e4a045d4c11846201c3b58037011615c45af801108b227cc64088af19051166008803718ee2d7c61187ff243e318c27e8459175a445469e8c81294e159435583c526b631ba22cc0371206308c400869108b115c604580110c5e542461187ff006e15c490f86d3131a57045bf85170c8d18be0458c230ffe487c01b862f17aa33444468b7f0c8e445469e8cdd0aca286a323cb7f294e3302317c0371bde15c2045c0370116321222cca87175a37bca61408b806e1ac41e08459011615c655a8d8517a9116600d83c1006e2ad46c2899508b1130635b8a1288b31a6444143c1806e37ba098c8f71f490236a608131002227cc2b88131078244fc6118801011a00dc5cf8a38811b023458b86b116261a6422c8b05158a130469e85650ace286c51b43c1826215c404683c1006e240c3178b0b119a0cb45d6462f806e191c466832d17a90f0601b888d163e2b2c2608d3d0aca159c50d8b1a84d30dfc2e6413184d21ac4008808d02620f022a6c37119f109a661188010faa15c401b86b10a9a223458182688a9b15c461188010faa15343178cad1c762c5a330ce3b158e4454569462f9846200490b87d50c5e31945848b9f175d18be71d8bdb15a115362b880370a9915c600d808d0981122e14f848a8a9b2c2c48192b914720cb459444c18d620f0223fc137061511d65c585aa88cb4db454594c3176111863238c7285b7011416d445b8ca6260a201c22f06210d66256838f21aa0e8c1c78a5485bb2bf46d8876706c211d2108c2dd2b25080e356865504c204bc7178203266a0396273951280a72db45c28b6316f2354c5b840378186231c07288a92b92059c22d805300220fb494d912101860394029801112de2a543258461006e155467a8ba2806f039445480c3118e059c22d837100a6004454a839308060434ae483ed25361a6435a88010f5e1c5c437865f03d60fa41e7864b04ca17049818c5f09a6180c88191f723e23b5c493803704220d642328733076d014e06188c701ca059c22d95c911521ac404182d72756130402986170d5a33fc342815880a71ac406180e50106014c26082d7118e059c22d87172b9222a4325862510de0fa41f6865f123a4c0c0ac854d08fe44822a6d2e1045a37ea23fc6af040e096c23f84e5062111fe2d1847f10b10566357909080a7030c04182d701ca4eac463816708b61ac4ae488a90982014c30b86ad00ce33fa029c6b10186039404184c1118e059c35c88010f5e0b5c177810d08b60dc4454846100a61bd48a5853909a6573cab18ba680a7039406188c702ce020c16b891d0d62039406188c702ce1c5c22d95c90c4a21bc32f81eb07d20f3c04184c105ae0bbc08683711152192c13285c12606014c2538feb0c06440c8fb91f11dae00dc10887332971014e23082d719e21a3c181820715f6096c0298159058e02d449744c185ae4eac46381670e2e158404b8da116c20d74b0a806703360a9c67782c71286058c05a887085b725cc29340e581860b6c22d85b90d160bbc35885b50cfa1a0c6b784c101ca029c89086b101860b6c6b7864b08b61a2433e85b50d160bbc2dc84c1295201146a294c101f24dec7fb8d3d13ca2e12260c64b21d20bbc539831101f2049402295232215126668e831085b7030c16d80112c5e370c325839b0726149ca5490ff04c50b6e35880c32882013432582db0d1619f42da89bf0b7203e404190e906210b6e35880c32882231ca5a82db0c2e126433084d50d36020a24cd44114e652bc3568067172d0b6e06194b50d62510402688c70c4a2bc41f48a731b86049407c8d8a8187130445480c30b6a153416b94c119e21ab49d582ef093247f42f186170c761b6c32482db15ce275c46684cf0e22502216dc6b91002202c3d7878f0ae20b6c55b4499898222a42a694c10c5e308c405878f09320e4c4e08a21187912662a680c305ae0bbc35685b50932019ca9d462f86e213042a682d705de043406194c1115218bc7f584a70d37019c91a462f8d72202c3c78c050bef2c5c7748bc08ae31ae4405878f13624ae4602887b1dd22c5a2a6c0c30a0b020c00884998c2e04ce7a982d281871ac409984c11152030c16b94c1275612649b888c5099f24742db8900893315843248b612946059a16dc54917ee21ec165cee91619030e09984c111521ac42a6808302ce2d842f180c30dbe1b8c16586812242374c26742cb8106004417781172242076c46c929b28c6126431741678d1616dc2dc93a4818704cc9b884c1010600442a68df50d3222a42f186df0dc6030c16d82cb00c64a6c35992f3100e1dac28281670276532c2b28d3d23cd14168f3892b0d360d361968b2c85971a3435c88010ffe1de43f6921f0bee1b54165808303b60d341718613033215240a9850510f6504c6464505958a4d7c56844cf83b60d34171819924ee031c05a82c50b19030e09985e309821a6445493ab05de043435988010f5e184c28284cf0ae2030a495c98917ad15c62a1897681871a6435988010ef24dc430987ff0eda1ebc26680c30cee479c17b822917ae2cb41908ce48a0b04347e181170dc6020c28281db0b1a518c9148575228d14165e5869b198d133e37186df20d104ce260813305ae0bbc08b93ab298222a435882c30ae2133c5b0891d0a0a) (ReplayFast.packedGroup 6 0x7462b08093072902661f691ae811b2fec29d8bfc80a3003c00d800f255601440298209013224bc34c92330b62023204cc5c100a2014c10486b910021f549988a770d3237bc89786750b5a1ffc3b68011013205941e286ab258d0146007834d0c26004425581d106a20d141a380511b4222d4109821900f647340158385119e50bc247840f0c5d12ae30980970ac20044911819b00f2206c1a886d9095607541c283bf285e213427b46138de6019c915435180ce3c5a1a6c00f0022502c0078011069a44841c88798869b004440a85c126c2308c40087790faa00441a686991f5a54842a1866323ce0f1435583512a1a2e7c5ec435195be2cbc30984a7133d0d362e093611846201c3b588010ef21f5434c83512a42198c8f3863f069a228a31fd115125518be2bd928509ed145e40d84f284af1cbc499825702c512ae326856119ea0b9c6d043518cc22c52105cb11136e2ee20f6c64506a1063e0ad91d0801f003c04140438722010a007c18f0022205400740438de648b46eb400f831e145c31f864d04ca07b461188010faa4cc434c875f00861fb46aa863d10121e7c20d8693095640b438f94c314f6234c5e0864709fa082c1ba85130fe2003c4cf44ab9b0222aca61862e83db18fc0088c23100e16c43b58a47115e2ae452c8c2310021a6434995711fd2129c8f1400f8956003c3d281ec8c7f063c28b8abb10d21b4c1328011102a273c66c8caf184620243cf84fd0fe22f64197863e8da7170443486d3065e2ce2434c0110c9a1a64379922b245a36044cc92cb1992056c4dd86b7177d1b4e5bb95a30a8e233228bcc231002145c00886d30b824d84349886923d62b7a441c11b144921a60c78c23100217049b08b1d1b9e1de4a2f8f971f591a7640a80108a2f1a6490686d31846200462185c126c20cd47cb86932a5600443ff818f0d3a21a49a88ca10a2e2dda434c5390022125441dcfe90aca364234ec69d1b9e2efa369ca3528322aea34ecc2310021a6434e85412476233431e8adc8d3b2b549068bc88c7f308c3ff876d10021de434c81651f560b3488a815d05ed142e285853b0a822aba285ccb90a8e2a92232d5d323a205dc6da418f84b2082431f86d30b82063c28586930d32308c91988010b62119231fc5c104b20824285869d0c7e04c234ec5c11bdd18fe12c82091d7e4db20c7c2590412190c34c818f0b622aec6c28bd88a17020c008850b04b21a4431f8213043237bc34e841d1526229c4828869207e230a34ec50b04b208246f78699246619cc2d88c671516220c4f4463f84b218fc2ab82091616308c40087d50b9a0dc46eb8685280518fe2858ad904b208245858ee10261142e041850b0d3a190c12c8209031e1ad42d888010faa17341b8837f0c7e04c4ade8a99065e2efa31fd1d71c964dba285c0110c86096410492a10262287c10982190c861a64611818f100216c43ea88b70b9a10741bf8b6a878345d494987d284b300dc12c83c11909044e08982f88783142c31f803704b2014c04183c1247a290c972463f84b200dc56d850b00a60f02285c05301060b5c2858259006e1b4c31d86d10c7e2c2c5598c2305de20044058a11021a1d143c781bf107627540c3450b84b2014c01b9355183218fc1e0d45b1199096612c83c100a6555a12cc3c100a6250c12c84ad06660cac4b895610d32308c3af880912ee1e7c52895a70a1636d416e8f469287250c4c6805312e60f0416b82ef024612b435787a912e22e4cab0850b0d7220043ea890b06e233e437186dd0a4e4b6416dc2db2a9526364a183c100a6279c35c8801242e383a4a1c3c100a60964ade8371283a558212cc3c100a625c412c8e0e920f0dfc26843c180a6241c4a183c1119a4bbc61187ff243e571496185811b0e2a124a1c3c1128625cc4838053119a26342a089951486278c0df95c4932b290c4bf498d8d3238fc54549898d221f8a4a1c3c11dc22332483c98912e60b5c321898d1286241c526869918461b3425788010fda4db46d8875f0236048c2128931164e4be24c6c9731312250c52192b293133b844a1497786e2375a4b9c0530105256e28992549287190c466492f8c860a62493c10d138514ce2aa8532923329345414755802e1d52481c2d72c0924060159156842316f410848f78a76281a46cc21b2b9112c610d8d6e818b12c406248c79af23742462c32f1d95220e2a58d7e90f70cac7d0457f8daa15fa388c337219918d62de8ff08ae34c1c48c445981f6256a045c565219101663f6863480a70044a60808b006e0164a84801b08b215c40089509006e53041e286ab0b62308c40087d50d3228e489080530c262db4a948b628c2734f457a85652b29014e34884a7096a55c40294571984620043ea88070ed628e4a8e952916c622bc64544598116016400d80112a12023204cc9cb14ee37bc34c9121013229d488a8c8887f7180c9804059806e022c6f794c100b215c416e87108133184c8908fb4811b336464683fb195d016600894c1011a016443d86f3234e43646ed826f0131016637980112982023443d855700b226e414780370d6227cc22c487b806e15c66f78c2310021f543488ee10ae221ec6c28bd92a522f0243dcabb2a522a6a399c02b022e3532388cc230ffe487c40086912b6a233453d86472986291ca538aa48c8f2f2c2b38af68c5f)))) (q (q (ReplayFast.packedGroup 6 0xc8e25d944b005d06ae179808281ef2e84410902d227e03ec15788b7205a44fc36888a7109203dc2a186a1195e16c42e287d30fba487c3c793df0dd903de45b902d227e2124166851302ea1b4436786d50d4233642d880f70fa6171207bd21f268a19e437586ed064603dc32b81aa916f40b489f85392622546404b947b0d9a1aa4abc82d7062a084c12a81d5081e50ba2e2c5c70b8a082445b42af994e150c6684257855e0aac12b42af9b420abc45a49b9978a2eda444c31502f51c5e3c7938e8e234e4c774438d8d4a1b0a186ced929c2165a153ca212afd0856388830c81f70d444ef87170db226e491185c301f601e404b82a7042a0e34ac3942f12b2413493b42a79372488c2e180fb108636845268da1054e26e42e187170db2210c5d494f68e2f26e491185c301f601e452588890d761c5a11dc56102c608ec2974a4da61a4b3a525c9df1372488c2e180fb00f2025c10a838d2b0e50bc82692ce93bf26e491185c301f601e4421809706ba22d410a930d2b0e4b3a4dcc84304365852421c8d910861c5c4d8c61b0021210e03e80b1017e232c0b1942f0726128a38bc0970c96086c4d5871722160d740b385e3023a0a9c1c9838d002200bc67782c7169e210c4648ff89287157c0908c2c8c8f047432348fd9b2e544247cc0670dc90cf60e0833c903f14ec6ef47a19bba529a3a8c2d706261abc31f465d89de13dc25c831e875f0ebc32e89b0806700cc01d8e148e6f1a24345810a8b2307042a385908cbb0f8c1ed91b8880f1a949c142b780221bd2083c943056e041c62e8c2310161e3c0838c5d271e28fc57f42b78e6e041c62e8c2310161e3c3ff921f10021f5447e88f9189e189c5d28d2f2b8a4b0c15b82bb034e059423482530ea2101c32e89b92661101e2f38c30820f1e8453e801117d2101c0838c4a8f434aac40f4107820e313c34987a11701207e2038c4b187e150c00884071896277c5f481c7020e313c3498ba5103e1e843dd4737903e2e92203c9430dde101c95f8b54880f101c53e83330dde0bcc4ef81bf256215946ed840714fa0ccc4ef81bf06761e1c0838c4f187e019c73386430e6e26546194407974a101c40fc32b1285101e3778a4d085a311c0838c4f0f42292c5aa86a10ab61a4c0088be9103e14f42038c3e885b156c3668d150ade10b42d04a4d8ab61bbc0838c4f0d2630cc321801117d22e94525832b16aa1a848448c3f0a92207a4a1c01117d11b1635286c4820f250c5aa801117d22e941958107056a0b0c42a821b0c960ab462a410780222fa44a1810722c20ae457f821b0c960ab45388e56928700445f4810712862bfc16182b922c123fe35082f7286a4ab219ec4ff1209041e47f83150d4e041c93686df0db20cf42da82ad1f720b8410b8f6704a90cf65aa8c55149a08a473f833c820f0c545aa861518aa3164618810717490cf60088be916aa277c528833d22492946737824321a50cf67378147029e0584953833c949b2d5462a822913be00445f482e70436388c57f82c305723eec889814d1cd5292e18a8e98947f086c01b4a3d8ca618f41e04a3987b228e24a8c9511835100e346867f0805087615c8b1c842b087410a802e94732e7402a4a37919204ea519c0110635036606e80d9216d28a635793d288a71b7c229498189ea13dc25a927e8e23260438881c1182128960a5814f1c19288684f81c12c3e305250fc6df05864c3413e82949437013c024954a813b157c6d893f71e4a12cc04e4a1180ee01f42274a0f89c61eb2503ca95002127a6104944093cb1a548ef49e382ce1924772494986561bea3fbc4ad0e8215747e69049102a31344a48a0f00d20044955811b03c6305c3fb8e451c9e02b463d831a93b30f14355957a93af13a427181f8939f53ec53487f51279184607e885305ca18424e1c9c3139e262a4eace291dee27549a5814b1c2d275677b8dff1c05273e15c899a93972c5c15c8c0493870ae44e849bf8f8638c2144c289058526ee87b91711373090c75749b7888616aa4d8cea507ae3aa2139c2b904e526661618cef01da26623fdc0cb0ff5269ea1c8f81029a0504710499fa8fa031c3b241cf839e05040a68e2a9333032c813428f83fa389c14749958dde48aa39fc0150e7d2636350881e92ef1b7c36085e487e31aa41f845cb85be4a5a010c5cb004123b6a3f807b11da227c5e9847d88fa2592497d2c10096085c49788b892e7187c0aa46c58c2a1b124a8c2b91651250e10d8cf09267197c6de417982f2412c0bc8f111f35224e44980671aed24be2db847f8d5e224c23f802e9257192c2dc82150bc524660fc8526920b36d49528fc291ef1aa437786c48eaf16cc3ab448186e21202469c65f2b124612461c693202d1f0666d854319650fe668b816306e20fe43e046c98d520fc49a682d7017e02ec3548669095a15ec36486d90dc21a3c9b195bb19f122de1ae8da106e20a9c6778d16914f30542a18c049147256420b4869870a50ba3f8d20b120d1e96349854912a11d7e40783a909b91cbe66d8b3d18b9149e96c852686d3293448c88f706d1023698e808c8da71b3473c466380f601dc149466185ae0ba410992c117c62d2206bc5f501ad191e08b88ce8c7f4c2c184462f8026009c1d594a2895701ecae3448f849641b21cac3ab13b64f621a6c05101050d1e2b080931da5) (ReplayFast.packedGroup 6 0x13ca4b6c5d905f5258e00a801928aa04ea0f8c9cd03e21cc24aed00b0b9e1d7a39dc31f02063d9a396c2091d19144626480410a221cec39649559b2648fa4a1c4770c2a5402493c76d02c1245e19587ba920f2cec5eb8bf514b123ce89c81a8902f205c4b6898b0386264a40bc8172c4e288a474cedd1285234e7b68cd4803b1a9c17183152ad212b400e8620919317f47114249857201a40e382492546200a359c6b30316166a45bc61b11b122a632187d50a920dfc493939085bb12bc96582dc914f084c14b462d8c8218b22c4cedd0242162404e4895895a07e431846b3835e1aca437c64912f912f635084bc867b043c19e428f9c460a3a431c549120d1cce01187329093157c59048438b7a3b1241ec53d292d1d56012875482df27c40b744938686124a283c65f0a0d0d661cb835880bf12dc02f482185ae580214cc29913d9018e16b806286cf0b941b3480d8a062cfa3fcc3cf13391f760278bee89c3138489f47d989fe1bfc1bf90188f731ee4454883d0bb20b9c3e8cd8d0dc249b23cdc63d0f3510563d787bf08291f061c488948eeb090488c4753a71e0cc472487868e9f19346d08963052d1cde32f958911a6441c11e91408e171feca7646fd94e24852378c61529fd1bae45f94108d67062cafb43238c360c8a1c6c61507191a36908875325fd1a2e32988af299240ca33fcc5b186a1f6494045eb8bd6572c69245eb930e29fc2818a9c87ff3c742f58abd154e2a3c1ff91be8caf3ce411f8dfc8c7f257432989648c5b093c13946298c822332308d18f23120f6c74b460f8b6e178a2f5ceaf07b646f22f2d60b1d2d0e461ce83910c4517862f583aa8bbf03147ff45c5878a1aaca6395408813066cab380e7081116cea3b92fb04f9105625484148b17340c277457994e244622bbc9b10c591396757874f217912f619882b9209d12769b98cd8887705ec45c413382661274191843a893b127432f84a0893b12741618d0524ae554c76c44a1a30a3b6c1219106893b0c8c3258dcd296a16d4874846f806e09c6ac482708117022c2c591c28737086c1614323a4da1a9c36c8323073612e4a6380f902061a3c17785d507e50e6e19194d90d4e49b436f86d9093a0fcc1cd839307ea11bc25080b1130221bc49484e503f2177a24ec32307e60e2493686df29ae3f9427b85df062a4bdc4294323a4da1b843538323093a57846ea93b31035127693686df078a4a1419186e10d4e374437894d729b20c5425e938d11b21274161839b289e388c47444bd83c612f44c190bc8a8733242b38cd8897b078c32f805924320a9c6ac90b9216a42fc31486032bca1eec9e8449da9ae0c5437086df0de253644bb85dd05ce37a493443238646087c93686df29ae1a9c37886d9077e138c191880d0bba1a2c4eb84eb0dc25364173849d277e52840178ec103c60a9c85e449d817606dc39b802e8647138c1e283c324da1b8436f86a71ba21bc4a6c85e5093a5694479839b0d160c8c25e927f0af634d450f80c7046a165a25ed4df1cba0bba191c3e924da1b6436f86f109d23e2c19184bd11d2175430844bd86460fa4a6b82e72a120c8c1f4926d0de23e2c36c835f075a0304a6b84e309d20b9c9a392d906ba4402191c3e924da1bc47c586e10db21b7c27484e309d60f9c1af93f7286206dc42693bf064607e49a3849d075a058c880449d8b72569221dc0372b11002e1ed805500161c1a204c443204e37021a3c035055f496438584088547144c69c4257aa9a13ca122c43b093a155c1d2423b88da0fac3d641cb9cd2168a0b4c46d2701002e9829313076e002c9a440f7a242072a046c0f10fa101660b48849011a03dc127805905721dda02cd5191042212402c88a701ee023415c902d227e099436680590586093c11d86f50dfa1f04a0c82ae84771aa416b83152bc6450a0b4c059114d030e87282e722c1016689f8059018614e44109311205a0c4c16b92c112aa2472061c16900a201641578fe10021016602c808d02d21b44157820d23aa44849188ce480b3212429c902d10421b343078e5302d20234132805919ae4454a8c8ff70aca509484980c280b3183c04681690da2150c6568c2301ee200412785b300b105a66e287c081ef32bc2a18cd8811b208429c9311205a091404686cd227e2e8404b864d1086178418980f70d121a2c33e893903f218fc45a82bd014233f411d8169232e24c47cf40f7a27e15dc29c902d011a2e8489f864d048a1b34189931104ae210c07b82a3081e12d43578579119224e448b8347116a4c2c9e28d490c1e46c2151c539262209145d0913f011a40b4151867f0d1a12f4a60913f174240b4a1786cd0ee90a8ea17816326221b342979437122e1abc48e88b51b424b64a69804f016e2d6c19142458b8a0234816913f1742210c07b824500a20a8a2e2c0f7011a171402887c08b8b0234816913f1742210c07b85390daa195c5b38699111a1acc40087790b8a218c5dd45c58d9a19347d5935f0496054c45a8cfd0b8503de07b8ba088ef0c643fc801081ef44fc046853900ce11da046d13f01ee2e84326902d0b8a03dc5d086eb0fba0232375c0f717421bac4dc87dd8d9a1934382902c8dd72e8436a902d0d9f308cae28801101606f43bc878f0b860ce415a81532bae22d233cc64d0e09195e654854319a5171612286cd0e09)) (q (ReplayFast.packedGroup 6 0x13a4276810b25fa06bc0ee808b141902660108399070e014c4f9809b1132014c4f9809b00420e1c04c8f2e813702c405e84ab04de0b1a04cd2ab00420e6440a8053095a009415b80992a5a026c07180b507fa02b40b7831b03c31a9c53093be82df014c4f992ab102a0964010839706e237141a78ce329b65624247816e815b4aac16e409980a627cc45f92ab00420e5c0338815095a0b7416c825906e24dac04c83e9015a1a9c36186df0a4d02b6147827081330a3c12c94110cfa1a9c1038ce70496187c32f958902de3e348368b6880cb4aac0108387102a014c25683ed07ce50ac481806504b20ba445f89f305de5044147867d0d4e0c6c3e68f2f040e096c9ae8b7480cb00841f38903255650ac1f68387072e019c40a83cf00a612b41098a93248602646c78d8d05d61f4418d87cd00ca17148e3958a80cb0c6c5ab8697051e02b44338341057a34845e792fd00ca07840b79589172a2d448678ff5210e47ec28c870883c3014435a87ff0eda241c5bf942919b902b686e82628133084c5498021072e0dc440a8053095a2764abd87ab04de020c04c402180a633e46cd948f0dc61b8405682e50536198c010828d063612c4136861f03c1008667c829b1b3602b417380208537014ca4795bd102a0a6c0298d9b19f21b84056828d291e56f440a84b1170e187c1fb428d85ce19a2056ccf90dc21d9cade8053095a0a3415582bf0cd222fc986813b01590afe0298cf90dc6366c15589ad06360ade091882105d10aae146881500a6523cade829b9b8a0afc578861f131e0fca146ccf90dc61e6440a8d9b0dc2014ca4784ad2b7a1d9c14882970912026c05a83fd1cae02b414b80e3069d02b618d86a7277d0266353863f122a254c49d828d12c9014e033805305ae1a6c05682950d5e12b40fc8b8f02ae04dc12a934d009e0e1c93a958b0272247c2bd8d8f05ce0a6c1f680990b32217413d8ea085371abc16985f506110a5635784ad2b7a33e46cd87670dba012c0fc829516ae0efc2c5805f238e0fba14ac4ad02ae562c91b8137027249d42bd40ad815a014c34d835905ae1abc256829502322e3a14ac8e9015a014c34d835905ae1abc25680110232247c5c785ad2b7a0a6c0f182090c460a54857429b895a1abc16b869b00a602b41ac8119171e26ca08cc62302a902b6029821905ae1abc08c80ad026e0c4208cc067023219342ae84ad05ae48dc357805303f2386c93a80b1142255544e242959a8e303c7948e8c82330b5c05680530d5e046417383088233019c16b84ad246e1a6c1d48d9a815b12b416b8067246e014c34d80ad0aba327425686af0d36014c03382d7123e17d4056855d0aa204642ab82950bea0bac1808fcf24fe514414d8106815b0b5c033891f0bea014c25680ad09be04661739192815b019c02984ad0d364aec00882d7246e0ea43269261015a271444140ad86b2363c37a4053a556014c08c94c1102a0b5c2568259055613647e6837100ce0adc5c680ac856f0d6440a869b05ae1abc48f85ad0cbe562430f82b7193e078c6a390ce856f158c4518acf23f626d470e8b688557014c08c88150d5e12b437186dd0a4d046640a869b05ae1abc2568d8d0b9e366c84a93f70dc61b741cc82df135a386c449405385ae0bbc34d835905ae1abc25681190db6193448f82b700a64b24155861d0b7e00641b195bd09361934ae18c39053648a461884a08557004408c82d70db62e344414053856e046432686db0d360d6416b84ad06b648dc7e0849b072218342d490ef0b2e0aac163935724b6014c2c38cda87231a6c1ac862686b71a6c16b81190db6247c35783590c9a0adc30e86e30242004432f82590e6e126467395891332533c1cf867e856f0b5c08c86db0c9a1b8c34d86af095a340c98c84d8852b340c96486070b7d046615b89ad1e5e0a5416b8119123e0adc2de95be856f0b5c08c82950d5e017a08cc69b06b2007a056c4ad123e24c408c80ac852b26b434d835905ae1abc256813702720adc026806706c624c41d4802f25b20d7414a835b285610dc008839115fa1d7ca3585a301161fdc8e48107120225c44fe8a092b521454505475f80d6041a15bc75f02aa23a4ade83590d5e12b429382b725a1149e29382da92e74b6414a475f86b24c8234dc2d71b560b5c033891f0c96086c4d6908c86b3019c3af864b0d360b5c256891f2afa17544d683588ebf1d7c16b8d8d0d5e222418a95790d9222523afc69b05ae1abc25686e30dc21b742ae855f09ae247c1b18893239e1b9c50d875e912716fc5ab8527802e149a34dccf90dc24afa2e7c3871b350b7e09b84b902ae019c81182df002a00a4011802b0b9e224a16fc02b002a008c01485d5112502b634d81370d5e531c1f480ad29b212e40ab82df131604cc4b985ca815b04dc35782df015a262e173830a815b04dc35784b909e61594056957929823fa46a340ad8d3604dc35794c707d212e40ab94c10266078c05685ca9203142428687f68d3700ac34d811b13b51a6e25c82df0d3624022e7c5cf026507b62d781ec930f27c4a5580fb27092606355940092fb3b6471384a092ef07f4713829088630e140158561081e10c40d4496392ba25dc53487f512c51bfe37f867310c52576256941109ea040c4ae496392c63f224aec4b9005600544ae8d9a92ef12b46cd84f52baa) (q (ReplayFast.packedGroup 6 0x6246af8eb6800f05d403780071dcd0766a3a826105b20bba003d5f3250e001a055d433001618ec2b882070c9e15c4055855b0dde0e340ec8dc703c202bc0cf825113f507860ce955d13f507660ba81d9015e06220ecc65f00ea01bc7738f691ee23dcc2648602815f156c377818b248a11d40f940ab83c20e92031c1350016156c37787010156018c9d480af03b21f240c585aa83b3156c03a806f00e6067c0ec8f431bee4b842d98f3504823d3a057c6ef29ea0d8489485a080c704d438080ab0b12255c1e7800b275a50cc2ad857d02ea01bc0398063033a3b9c40d81e504563d1432a80af08e63cdc7bb85e91edd08ae31d806f00e608ac7a08ef90caa05047998229106d08ae09a806f00e6132444388df05721d4a0f2c07500de3da47b88efb02821442003c0a3000e01bc0398deb1e8a1ca47a0406382ea028c003807100e6018c0c581891d223e3c83290610e5238ca031c55b248a37048f292630d02018c94741898146001c038807503c902ae380800b2866156c37781750146001c0388075092a20e477e80ab0312062c21c81e5a10638f47cc872920f906260ce844b2a9a10c475940ab8cbe01d40378435088e3dc47b98ee71bee053498f400ba8661bbc05581e5001608ac41c843503123c3a0f2c0ab02420474a19807500de01cc0f083a5075610d4223908b1e8507862eb94d881570484a19863b03ca0784055818d040e098c161825a84c7098c1368069107e0ae4418426d80ea01bc03983d11bee37ac2358e8f093d098e03a806f00e611cc7a18df70caa090479a425b80ea01bc7a58f4f1bda0f542398f4c840f01bc03988db110223c4477833105723ef44f240ab8ab601c403780730156066c7818de303b219542d98f0104823c12055c1e10ab6047437780aa83c30794a1986ef0ab615f40ba807500de08ac10381890b5610bc7b881e11ed20f846fb422b8ab606444db420780e201bc7898f0b1bc6079e1f0810683cb50cc2ad86ef0016125441c8efd2bd60fbc0c48d3108f23c3c21683bf1a71002e37792bf0ab60f3c08e81170afa05d4055800b031216940f0852b1c3d02ae0718e088017028c00080ab015201c4037819b1e1e3c4c6f184011de211cc0a3800b1e19078600080a900ea01bc7b88f23055e37da0e5c38d12a105be43c86a1289105b646093a3114104d66e289688263008c015826d2271037609880dd00a23d6c09a80dd00a2308c40087d5026219142e08259041217341b8801105ae0a5209ac0dd0d3a04c206ec1310c8a1ac406e8c2310021f542af8121288208249f240dd8d32037409a920d14d504d6611880b0f1e1a6406e8ee9241a295a098c0590c8a09942e0834d0d5e04d4a608011298a50f410494e5021a08840fd813123aa0cb410586b9225e200433987af099a2ef41e29224826b04c419889e724620994576413180b2191446640dd841a0cd432281311d1a016429c866d0d6a20043ea854d0b9902663d48fa4810356f46c792ab0042014c25680dd0102168c20080988103037402980810e8200846c794eb07fa56e206ec0810e8256f40108067071e192c89a8d8f255612b492880dd28d613a42da891901fa271401740dd875e041a040d2ab0006265c3268d8f2b7a00842568081086e10ac2059285039502060298021000602040f395bd087e0c6c8c78e9707c6463204cc59b026902060298067000619342ab844f24a2020c2ab80030c9a113c6c795bd0042014c25695b9272e389436c92f70006193401084ad0bbe141c35581f912e5000e00192ab0042014c25680810802026406e84f72b0a1f9430e8c008133020495595bd03c50206029831b00060084029808101ba18440f3408181024aac02995bd0131042e5478bf9038631fa040c003004202048548107021642941eb90aa82170c5c06ec35f2631020601080dd214a020424d40dd8042014c8558e4507b6079a001cd8f01ba4aac0108053095a366c6d88a690216000c0b681e109ee05bc09a41e18042366c53492ab1b6212b402980dd1b1e042c001813a82df41c41af846d0752013c12c8f1d21762ac2001c0c92772104409a881b013206c418d874d1f4e42a48568f1b2086000c853413589ee2814279410b9b1e4aac029810b03660c6c04c90a0821700846c78db124fe12b426d8d9b0a4a29a406e92ab00a605b40f2857b08f2042cac2808303ce188c1ff410b80a600846cd8a6918890376955802100a6042c0719131026a0374ade8099062e079a06ec0dd263104d6029831a8217014c18d8d8f2556008402981e3021602640f383170742039c402410b80ee29a43fa942b009200bc06ec35f168e041a056c021002102666a3800f181d022e66b822916f1019668a856f202211cc0e5402180420e5c02984ad255602641098a9300ca008c05d9541027609bc0f080b10176077c011813b0636326c430800f10a1019604c821315260194955802107320e1c1cb837100ce20541e78053095a3cbc017941f2a6e274c6c686e30dc2022c2f385c5078a562c373903d103604d42b2927f249a0c6c2d6857b1a6a11540568051156a37844878179045603743ce870f1472129466840ad8412338c2e487d3243e4ab45c4408b8132084c01083871e5e0e5c03384ad283e2d5c3538a93073200bca9b80652556187c045409b839e051c7c3408b87ea) (ReplayFast.packedGroup 6 0x544c2738137239e17fc01782b3093e38bc10c80951989011616b85fb0bfa0392009c0b508da128c04295bd015a33ec05a846d00ce05ac08e831505ae1b7c3718013019a04e42ba95452a26169420180f310b2097400891c90ff201c4a20804503a501c610482e700e228740e7809b1c2901c6008850d138201c44ee4013ab7a009403d801300ee4c448e481d30442045424f4085815a33ec05a801108da019c0b5811d062a021406691c911da140428688412b7a211a042c0ad19f602d4008846d00ce0b5c05d81392a2608bc3008607288a40f448e844509c606241738047010a06ec0768d00810b0c5416b891d1b720214693817083130b5c00892631a0205c40dd411d88da0c5416b8011204e198c06681392a2608bc300844504320474022944082d700440b580bd19dd05ae00882c3002233ec03380b505ae05aca3284e72a2608c4163416b8022266467d846d05ae16f43009513026e04e4017827d043220d4385411da04e0a5a076c11d24c640d40cb85610b39039e22285b5044102d60338cfb05ae062405a81372a2502d60c480ed01d6039c05a8cfb015a0c5416b81e105ce544c27381b51b3608ec0b581f10bd650320f0c18919f603b416b951309ce08ec2cb418981da039c05b80b119f602b418a82d7045e17f43009445088a40f448e818924c6357412e91c903a7099c3fc418981d6039c05a831505ce4b3c0cb81f10bd64722056c1890d5e33ec0bd82d71b3e02b41844189969a05ec0c481d30c420f3405f892f2af1074e5a6817b05ae17ec2fe84e7235506265a6817b05ae189431392350bfa50ea0c2ce2312ed06061ce95bc82df12dc1df8f8482db18f4329868c82bf1b1436f82ac826b04d40e081bf180d04d64e381c313f9044e10e8c0c820732f43808cb481ff0c6423b8578815f0bfc081831e815b139c30340aba96a0eec31240a9999e08a45b940a3ac5e4c1c051934d1dc6227c43b893b122a11f477640a39b3a12b408d892d024624a41cb8dd7102a20849698ec7123e214c1df836f07de2f3c23583fd0af613da03ac33103d901ce20a83f90f9635b2038c62d137901be056800280171bec3b09528800f19049fa40018002001c19b8c2310021de400540078002001c35a86990001001e47588010fda514c46a80011002001c3b4806f00e628fca60820911360cb413b864112c1001e0008a3f0ef22354038800710f101c60388073065a0c9c16688ba800f01c403983288003000409a88ea800301d40038001066601c40378831037e53343c38745030a06042a0854b021a222c6d8888680eb0004199807100de01cc15c80a300ea09d436881850e921e3440140a3800206fc42d407587721e2c4014001800221ca036c31501fd018e3498572800f258409a8007001701c403988d51b9623aa003c07500e61df43c18d550c72255c4b486f1129900064b48135000e000418a8001001601c403a806f1eb202a4837400191aa018c005806d00e201d403780731b961e0483a8f5f1b5e20ac0c6818b1fae42d400092ad1175000603880731b961dfc3cb80750aca00044588457221e22b2000c56500e201cc6e5877f0f2e1dec3b8817500ea1a84000888f08ae443c4454001859a028c00080ab00b2160425f811281574b744b0406d80e201d443f88c111ca2294196935f0efe1e043cb882b08ae4ab44708565221d002e03180710016159403680ab10fe2304452832d26be347c95640ab80da002c2b2806300e201cc055816d28921a8445d40ab80e201cc0b7887c80db02ac005884d0d52057c036807100de4eb408b831505ae55e4783895910a60a02055c00b109a01c4039905e801701cc055800b22a902ae031807100e602ac447887f10fa372c3bc87872b5e20c2055c8d5128a01c4039832d064a1de43c3877d0f061e0405780ab12c102be2c0833b11d502ae03a80730c8218dc33586d6815306349d6400b8152018c9b4800b0a5a1a9c71740a980c602a412f8261019600b495a40a980e601c403182c320b6226c15c88ea80c702a40578063031202a40554189801602a4038806f1e1102ae03780731e7d018e03180a90312155403685c3033a3c3cb0a840f0155062603686cd28f63c5c057852d081e075435e893903f23942057c07500de3d7a031c0a900e201bc78480a900ea01bc0318f5e81570b9c0ea40a9815602a44a2855511d601c403988d51b961dfc3cf92ab015e3752054c0a90156251447588d500e201cc6e5877f0f3e4aac88780af924a15948c0885a81572514038807500e623ac46a8935253a372a054c09700c609ac20b80c900564b3a031c473109a14b47c2400782ea02a4038807500e615f4377800700ce3c5ca198063050a02ac831818d03163f2c84c80af22b60f3c1a38e848157019c3778f170ab606242b786ef00ce156c3fe8091286601b405581d31a62062c299802d1a9902ae2ad86ef0b49018e37780671e2e156c0558aab2be611cc03195f303131bbc9d88e7b0b4102ae055807500de019ca1982831e5609fc7a7823d26163cd2055c06728660a0c13f807100de02ac7828eff261608f478040ab8dde019c78b84730016018e296852b1f09002e8269059259d001e377807500de01cc003815f26d234346c4936725d22cac2d340078dde05d409a94330016018c05581d9000e10e422184470126))))) (q (q (q (ReplayFast.packedGroup 6 0x4d49bc81c317a107de5278a9f0a3625ea0e1c1c32b8907ce00f81d303e2233402c881506d107c60c98c0c83cb290440a886483c356442f741d39e8e07c41978b9103a637145e641d383e20cbc0f28bc71e8e2e440f0800f2982074c5e441f19e8e07945318aa11b8a2a9c0078c232982200410487d526622a8a0f2cf4703ca28fc10d81f1065e298c2bb8aa683e32e442bb8bcc83cb0784515832f15a907861968335149d074e61188010faa08249988bc7147e2b520e7c32d0c5106ee31e85b10e5a53020c9d4c104364ca4a60821b04265314a1e8193005e06ec1b282d7003e0a5409241bba982084ca1e8193005e06ec18994c505ae05ec22641bba982084c10d8dc5062650f416b861f1b5235da0c9d4c104260c4ca62943d05ae03e40bd949b1aed06264848a8682d7028c00f4163a7ba007a09cc3dd020d04de3298cde8263184c04b864d092a058c2058d330ff607da039c4ff00e504be1c48d44825315543268097081e0e14228411d943a041c0348e9680e7159c03941198d26191495441158022007c04141058952159c24085f881fb092c3ab40f38ab218bc24a8a1081db127427e939c81d3150438f40e58eb6387a06bc36313d503363608ed481831854a6c40b9859a23fa05ac6910e3d0006000848a813700046c1408580020ed2035c0010251013e000925e809b0004129402580024df2011c6172325007e0838013803e004c17e401f804a004c16b8011009a1ab400f85b500460c541808f8900ce176491a8363006e013ca9d84d5158603ec47680c104060842027c01f009a004c356802500460c0438c8f88804733c42ec9192803f0134356801305ae007c011804f02f60bb4ab484d501ae1a3a027c04f003d008e011804f862a189a011c04f0d5a0b5c0bd836312da17c40989335016a00ba00fc04d010a004c42186ad004a0b5c00f80230602524c30685a900d611c49ae8245017a039431a80b905f6026a05cc68905ae0112042c31524cd0136026862127660b5c04282ef05ae01343108155004a02e418282fb00a6013c3108155019902e69608085809a18840128013010a0c04011408585ae0c3c012804d0c42055400982d700220c1417383632ad24c64090806b087a2064a1586f50922125c50f8596809b0094026808501720c0407482e708dd03a60268025010a02e4180801300223bd416180ed01d201aa076c5d50b2d03a602680b905ae0bbc012808502aa041443680111dea0c1410b85db127a1c9c68088748173004c0268023a34a008c750408580260c5447b8b4310da03e49d6404d8c4a1764abc4045a7c60bba012c045062a00943128025010a011418a82d700221ab405c94412a2608bc2fa804c81cb0d8c072404d809a0b5c0088627171a019c07e913c81cb3cbcab440b98172004c0228085004a03a416b8d610d5a0c5400880e506c655a401b88ed01824cd4097821081cb0b5c34280e52a2503a602686ad01d21a8c09285b500ce03f2074c6ad05ae135418880e58d5a0b5c2fa909080f7205c06e8c0e804b0214022831500260b5c01286ad108605541b1809b05de004402695fb1ac23cbc03d8077016202eca3f81df04ce1394419409b86c60044a7f94412ad24c64797864d135900960098a290172011416b830301ca08d4012802d0402026c26a909081cb02e40268013017a08b46c540b98e26021635780850172175416b8311259a02f403388b881730b5c0428045062a046417d804f0172033625687f281730b5c08c805305f502160278045062a0b5c04280b9003e204a05cc085008a004c029804f062a08843138842816b013c008802529f6088432689c4810b175400985d9292608c43048085017e1992042c0670baa22e2022c2d71b3d008e1ed91ae8027004c1af801105ae1abc05a808501720f34011806706220c2c0228601062a40f4066893d05f64724a7f88ed0a1a140442340cd86be0f34008950f2bf5008e35782d7004602e606583cb2a7d008e1af8067288a005401182d7079a16d439f805301ce22fa042c08509ce019ca324085802602d409b80852b760d7c1e685b505ae1a2434186070d5e004405c93b30b6a1a0c344805327c63a4ca3f859681734ecc34182d70022276c17d9440810b1a0c1af86af05ae004405f808524e902d6009835f0d5e0b5c0088017004a00a405a86830b7a080449481fb079a204c06580b900a60b041878315147502d635782d7016a139c84840b5804a0d7c16b80b5019a4aac008859b03c60f340339524819b00a4012801706be1abc63083ab10a655e406680e50e9e1d52072c35f004a00a400b83ab10a63184324809b002251046e19315032654cc1e58044819b0b5c07483111b8608b407d82c4816b02d400b835f0d5e0b5c0088c9b1a6e2754347953b05ce13546e183ab019a03ec16140cd816a326c4ea82e7002e0d7c35782d71a6e1a3c26a83ab006e0c54a9d8029002203343a78b7c816b00a4012801706be1abc16b8067016903360148025002e0d7c35782d7010e02b405ac68f20a60c4418a9003143a247c01b83aa815b4e2c800409b8052005c2f08c60810b095402695792881004e009802d05ae009c00c806706d635da038c17b1aed004e00980ad062a304c02283cb0c4901161e680670089004e35782d708da33ec05a806702d6011400980bd0462) (ReplayFast.packedGroup 6 0x30402c86f10226250c198938f0f0e365c9cf406380c62dc4663822900fe2c7425e8653199101fe058807f1406003c031864b116e061408387b900d232642818e7680ff004c66040638162004c0079579275a045c4448cc1126e424a009c0131792003c05880c50d52170416b80632af222249ea8337003e0c540668af9275a043464c8c7304120c5400f82d70d5217042a4837f077a1fc43ed84a70f3e058c1f88b570cbe05bc8cf8565263e46047b6406380c601fc0098b3680ff003c058833727aa0c540d582c302263a6402c895506622c72009c0b1066e003c195801300fe4f5418a81ab0586044c74c805912a901fe0318013001e1a4c2e083371592191415c820d1dd24aa43c385390ed209e4161807f21ca030c4794013801e0cdc0588013020e070c06286a905ae0c5464c8889019a03441f8805881a302c406893ad021a55e4104832b0d26252437c87610f62010c63940d18b823dfa066c5610c9a025c0a880d7271a0752062c06316e1004e03183cf00262dc2031c0c500c606ac05885c1066e003c32782c302263664a198b1d0d2608349548273196e093ca3940c580c62c7434980b100c6003c95581ab27464e3c9548c990aca1e1c02c8efd0faa4fe40834063801e02c40628c73026a32e404b82650d421a4c0ba8bcb06560b3406681c300b2326450181c709fe018c48b95731ec61de431e8225044e483c0688eaa819b003c1a881070162280c0348509019a3a5a09ac5610dde04d2062c41b018a15140078a5d1972070c2b840c5801e4aac3508c9906fe03141958bca8387048442484b327ed06ae3228b1c82ab14240834151812e193477e84950815040e08689e8816333340a88a3f198205546648ccd0162020c61188010faa040c9984155999a1a640a88c2310021fb43ea800f0f3633220a8cccd0162308c405878f181a2c747748bca82330cac36741038412003c63982d7003e54244548c98816333340588051184620043ea94c104124cc466440b199822f2c6668c2310021fb43bc80b1163a332412783210022001c5b88cc701ff0c4c01140b1947e3332036c37b020d018e3c3833a80870dfc2028862801f06ac6e281ab001e01b405880430dce1b84a0b404380c62a9403681ab001e02c4380804301fe303402c8119163903fe07f8b6e8163010c6608cc700da018c58e8b710eba3032036c0630356010c18a82d70d520b0c0898d9500da1b24abc92bf0dc222546c640638356003c08187010c3211dc0318aa516e230340588cb882070794031c0630c9a06ac6e28315138a014c33040638086018c66040ff8bce11dc30c8103181202c6ad890410f0a159490f917d206d018e0e980b100c6014c0a8406382aa02c41b481ab03a632e45528c73198e2dc403182290f1e03fcad88c0c82ab02c40d586ef257e07920a8cc73198e1e9464c40b18356003c380836918e6003c0d5870103a6018c3c78cb9035602c4ad88aa4816311dc606400f801e007c0588a3302390316349864300c648fc70e92730e0619d457140b1816200440838043018a2a8460489ff192a06fc0348503021e05449e194cc818b02c408381d3018a09344f78b07140103160588011020e03145318c05101a302a062c0c5037e2a9209ac06724c1031608380b103a60cec3c387d5018a2a444888aa2818b02c408380c50a063262062c107016201a40e9833b0f121ce40a8810f193102c60588011020e0b0c50181131d12031402180110162044c0838a030586019c00e81e302aa04d40348e42803b56f400e8d8e82ab00440838043154228ac5318a9f12f6083412440c5816200441618a030226041c0348e948163280c0628043016200440aa94d903c505560aa801f09ca49b437094d70d7a1f442568cf91c4a0d4c416812307fa0e2ca5f94548163004400f80b101764bdc0ef84e4818b004400f8107018a02c405d92f711c621ac42581df00d206fc3e18e4c818b010c06286df0dc6193484440c58086031410981c300ce0b9c17286690dc21aec31841c3808603140e182190426211426d84dd0dc21b740f886bf139d07c6abb82ea83870864109884512be203a062c1c305e20ba409182d91682031417482d905b60bc20e1c8bf003e1afc36084ad2822019c96881f103862d120f8c12305c6259c48c8d031dd5070e45f87f506be286c0174043801e33340e1801f00861bc40f2ccc716e21a2c66441c3864606ae0078ccc8303004400f86251bcd010e0078043199904ce104813280870c8c02192b3008600441618b1d181a08740d58d972551010e021850b030222aa021c011181a010c3a08c9880872c7434a93892551003e02181d3001e4e24466400f8a72070c00781e5006e087c10b8649022a0e4ca51850b083a22aa0f2c1c3142a057640a8114801f1b440e180430d32003c611801f10020794906881502b9070e95981c303a623320e1c0430357118458e4043808606ac611880b0f1e2f2c0f88aa52b1a280a0d5c04303a6233402988aa82bb074c5518f97192d010e0ae8a3f03a6003c5b78bc7035600440b2889d1f56070c466923d008628520e1c62b197d057651f82650d32074c0e1800f16de2f1c5508975196a06ac16691150022008464a84fd220a486c69e92d510021ffc2b487790eda3eac17b862b02b9070e0f983371846202c3c781d303ee)) (q (ReplayFast.packedGroup 6 0xcac46687cf194d023e6f78c2326ee004c348809d15d61be400980890656306a044c01317a901ee00992ab111901de27e86b910121e7c40087bf0f5e1192028c6f31afa076c2ad85212536518c173883903323704072403d843e00da009c03d00a2004c0298076807b00f403b85c10d62000c0094077869a00f403b808f00f602245d9408f80ee308c9bb803d0b821a446f7807b0112323404786f906562fda047cc2310021f54485837507064cc434c87ff007a130c0f782d517ee308c405878f0ffe487c96193791a5e059423480df034e0a7c486809a8113308c40087af0faa1ac437f810303a501ee01e8077184620043ea81bb298208240e98c8c80ef00f46348077007a01ec16b8013264e297c61188010faa558c03394c10412084c99885c70b5a24846bb407b85ae01dc0099327007a297c61188010fda1f549bb869100ba230c38f800f1946058c9ba8caf12164cc421282091aa218cc5c6824b0c0608443694077807a096461188010faa08249988cae80e35134007403d869a00f408a8815002601dc047802d184620043ea87ed05ae0e14044864d00e2125498b800f00f62aea038c013069a308c40087d50fda0b5c08a8815007a0e140448077011e00b45f194c50d220164050402d870a00ac2b08097025250bc0b7836d003200b416b8070811f00b440a82d70c9a0bbc5f180972a95022631e85b126620824177940f17c500f61a68077022a205416b8013184620043f687d50c9a170401e863d0b62242c99883710412503c1778dc32a96025401780f9011e4c2c044408f85ae0bbc07c864d2a96530418e8ceb055202260339513204501ee34c8a190d6e32ba01ec6b100260d3461188010faa045403b803d102a202c3c7864d0d22023c03d8d812ac202843688abb1f2e0222050d56110161e3c9bb85c10df2567cace8abb2b1a2f6203dc115011e12542ac8013102a1ac41a68c2310021f5403b803d018a028404a802f0c9a01ec224928524de3d5203dc11500f6004a047c6b10026045440a834d184620043ea8077007a03140508095005e004c0478115102a193435880b50d9a4abc2a986f52982531418993391f6249341a440b580b2308c404879f016902860098115102a1ac41a68c2310021f5403b803d018a20243cf864d2a9602847e9805901ba154c05ac0b5130632bc66c8543035502d600780590d62004c6118801298a064c05a88cd12f20cbc10540dd8c9a3f4c83d92af0dea0c4c5a440a18026086403d8114811327dc5df958d180500f61e782d70c9a106c13285c102ea158404b81d5264e0c4c050857d092a49acaf7837102621b34957947b081a2c6401782e7114e0d74b0a8a1f261a4c2c102819b019e21c451b91cf0c3e00f42e68a492b3900f67c88657007a022438d8735090e117418640a18626019c33c4077822a20540098c2310021f5432685c100f201dc4d6866301e60824033933110ae23444a0851b11ce53149a780a1247102d608687af1f8632ba03dc2df024a2c62009c07b0026014461188010faa02d49988b2e816b0824a6040b18a5e003a03dc0dd002601442e086f329820c4c16b834b29ca44e418392e72b05004e61188010faa004c03d87112a1a2f6203dc01301ba0d3403d800f1486301461188010d622e6491d87d50b820454442944d098e187c8e4407b80f62e642e0815d03ed01ee00980dd0afa02d2009cb990b821a4408a80130afa308c400880b11861e3c03d81e5102a01640fd407b802615f408a8b990b8247b407480b11199004e5778013164602d45cc8adf1846202c3c78339022a205458b85c102ca0a7cae280df1fd211a40d385650ffe20043ea81bd0d3201ec24a85a7119a07c436f800f03a203cc98b9425005e07ac597890b09860dd41c182d5112e026a074cb9901ba2ba46118ae51186200205ac013069a02d4611880b0f1e200416b80e9180a22a45fb40e981d222a42fb40e985962eca05ac5c1013b3b7404e407b8b824d82009c07b1732045405a881504b208240098189184620043ea86910b9a0dc43b380e9001d06262e08b0a8027045405a88150b82004c321818880271a445cc8c2326ee20043ea80b5022a205412c82090b9a07cc00940b5984620043ea80b50402288ca868a6a840302d451a8c230e2e202a0fdd3610e3d01ee5cc85c101ba2ba403d95c483ef47b40f88c04816b2e6461188010b824d8405a87d50a9607dc4c8950d13ed07de5cc8c23100217049b080b50a963014405878f037e272c19f41f386e252c4725800e83e314f4466401386e217042dd8013161607c40f9939303c907ce60288dd1bae233404e84af12fd07c62dd80dd160a2b94568887b2b8a16147f440138b7617045858bf70026079420f84c713110796009833883a7190c13441c389ee0fac2d141ab89fa163a0d4c377020d05be17381a882c7163400888cb0ab635f4a3185750925055e8f19299024e055a0a8c2f30dfa339a09ac02d0ea9044e37a92d081b7054c12580a11169035e3c387850f7e487c913409d82421e6406d93f7013a235ca0f8bea81a3014c65340cd838e2872062c2131b85030e71c85191d6903064fd83ef020d02c640a805880ff041c2ee8b4d13c216dc2da8cfa80c7154c007401385722c32007c0b11b8a30340098cc100c602c43788b1d001e02c43dc833700c6) (q (ReplayFast.packedGroup 6 0x864109827900ce494c32388cf033a04044d342798426025c2b0864d04f2488a13ed61506ba52142e1427b8f0a025c2b0864d022a04c404c8d2f26f20ad40de80cd198a229c91180ab04f33fb41739549023909de30f81db02ce197c8d88ff506260b9c4be42758462091411780b12682003a0edc5931b8a01dc6e281db03f2043c06841dba8c604340ed86f3069e526494d81db0ab606640db806728460e9c33d42738d9607e41398ea1235e09ec2cc859f003e376a139d1ad1d4209748d74055879e0152094c3cf025109c61e783b6820f0f94083426f8766041a136c3d5020d09ae1ec810684d30f6c083426787be041a034c069020d098e1be810684c3140c083425f87a6041a12ec3e3020d096e27d810684b3144c2bd42558a264bf2129c513259d05c62898170801f14c400742518a6a003a126c537001d092e207800e849314ac00742458ade003a11dc555001d08d62a8800e8463153c007422f896a003a116c6cd001d03863388a0e8087190c0214017802e286a000c0e1000108ae195885480bb1a4c02e4221802a1cca051c8c70145087e987857a843b15fc976400188ba0002108c6e30811082e1ca83a4840f1a1c58741e5821e07e2032c20b040e08440f284af00ca363a108c20b040e265c007854101a1082e03b854b01a1081e0688547015508168b490670a3245ba101cca3180a2e0403d40d58ace0352100c33d03f105460df81f88027004c0a841fb8026338a066c013019905ae009816a823b004c08e40a38026028a0fcc0131439042e009810a83ef004c4c341f38026339a0f8c01311d907be00995f483d7004c51341e580262b3a0e9c013136907460098432839f004c3974173802605ca0ddc013166106ae00985d2813f004c04f40b3802602ca0c4c01316f905f60098d4682df004c3a14167802656220b2c0132709057600989f08263004c4b541298026143a092c013173504660098c16822b004c6124105802631aa081c01317f103ce0098c9081db004c63f40e98026244a072c013151d03760098ab081a3004c55f40b580262cca055c01319b502860098bb4813b004c570409980262f7204ac0131785023e0098b888113004c53740838026296a03dc013153901de0098cb280a3004ca55403d80260dc41bf8ce304362a544958167015500de0098ce880472054312914880372cb415c8c1e8027008c00993070036008c009892d0229006e34c8023003601dc08a881506d2023a011c0370046141400940378046006c02c803700ee437c4488f7b165900de011801b002628fc61188070ffe1dac3b68037165e00f4a148acc806f00dc5ec9115170900de61188070ed601643208037112100f64578ac0806f22bc8f340238036308c404879f10021efc3d7805900a2004c3488a3f007a0b5c18994c5021a01ec041871f006e022401184cf001d02263588b13065a082a011c1150046308c3ff921f10021ebc7e183fb194500de02894c500f6045c0098313007a00dc00d85611ca624a421d4083822e00f451f81150c764dc4995849d01da4e740828393117a24a4007840f06dd01ee0288013062653140868037042e00f451f801b184620043d780590d22517c38f9371265603b49ce8fc3001e350c23f40518036004c01b80510c7619242ed8083006e085c27088cc80a30144009801b00f614e451f9371119a020e0098a3f173101ee29c8a3f022a308c4008691102a15842a9800f00f61ea438f407b81da573424e405180361ac437a88f880371a64028807700f6020c00d937125660262041c013006e004c01e807b022a020c36684b50d5e07e42a7856f262212d4231407b8d32004c028807700f6045401e8089011f4dc4a2f8fa481131bcc32483931fa647bc41c407b806e085c08a86f300f63b8454992b280f7205490988aa80ef28fc0094051802628fc028401b822a004c00d807a80a3004c08a807700a201eea838393092a4a14060405180264c1c01b803d022a4dc452e88cd00a22e6203bc01b0a42327c041401b822a1254009864907263f4c2a7856f290e168c6c886b28027004c00d8ab5011e022403d8077119a0574585408f80f612b400d80130a721504007808f25ca3634032c0652b79023e0ae807a811301dc00d8013145d01ee009801b00ee28bc03d8089119a006c009854b156902260098ca680f74d8403bc01319be006c03b811500f6004c5ea8def00262ad46c28c8480f7205424a807b01121b34a26856f0d5e521c25a85cb28dd022634c800f00262ad42608ca680f7020c24a8559107501de00d807b011e308c40080130d622ad404a84bf00ee003c04486f52a2a4abc6f7408980262ad42a38c2310021a440c98088812b01ec00d801301a2023e0098c2310021de43488ab516fe151c5ea832f1346530a044d4c317a901ee0098cd08037023c00d806702c6045400986b1184620043d78cdf129e2f5404494c1298a50f41898f5b0ea201ec109810d022e05f425d86d328ca197c30f8f9f1c0102260098cd118461ffc90f8b7f255a4454798856519ba003c1e286ab26b5006e044801b0026025461188010ef2004c66f83211651025666f8b2916fe073c7ad8058811f004c04789511846202c3c78013012a306a047c013011e306c08c8088812b34bc044408f9bde004c08a808f26ea21240448c1b0026) (ReplayFast.packedGroup 6 0x5c07985490df61e0c00e8043008a02d401f8011000e48bc30b8132808b005c03b869501e6152436b8703003a281c10d81f32982023ca14809880870ad401b801700ee1a5407985490df61e0c36b8781003a004402180b5000e026419080ff011d00fe01f8036800f02d400380368087007401b80170c96281c10d81f302ce03f4148400783e6001c01fc24f0131007600b803f00ca01dc08a80d10d2a007404c403f80ee04540988045002e007c04c803f01e6033405a8043041208344f181fa808718b401b403f813206ac0fc81150d2a04c42a489e50e42544448b87610f2a0ad40f781c70156012401f821b03f60dfc02184c50296132a01fc6950a921c843ca89e50ec20884a20803d021a010c01f4049856a1a542a487210f2a27943b082090442510401e810d0dfe00fe01f81fb031a442a022c099022a023c022804900b20c6c02881050a7a012a028c0590a7e012e08e807100250126166832b002e07e418d8da50e3e1eec3b781bd0d4234fc64d4045802e01140668189058623f2022c059008a193407d89c5063607543e28627232501160c480b51c0e00da01fc4d1107a129c337823127ae003a00ec151122d005e028815d03ee18ec0988017007e08b4031822f02ca086c4d586e510de1bd400e82450302003c24a8458807f04540688099010604344d58164802f07dc0088fe103e6059403382a10436064c062896f0156197c0b38237002e07e2018c2530335009e0308296804709443b1800e803b08bcabe4017a982034404781c10452425c86d8e7d06822ab2002c22f048a13c40584003804e001400b801d255600fc18d81e302fa355c0014017803a005c00280110101007600e8017000a00fc008862703120b0c51991648007007400280030102044a010d0a11d2e326c0a483fd1fa100760028017007e28cc00b8005003a363c6d381cf14c900760028017007e0084324839d003a28cc03f401d803a174417280211dc6001402582e70436085c0bd80e7004500860908005003a005c0108005002e00fcade849b039e004401840218bb20b9c139849b039e46b200ec027003a0082018c31b03c605f48544027802e0042010c00503f200fc18d847a803b00fc00b800514660ba400e803f25ee4a5200eccf9007e12b437184d7003a0084763860f0b724bdc7974021803a03e426b86e3007e012c01085dd25ee24a2010c6dd0562005c0028624803b001400b908109ae1b8c2f1855f0aae0b9c00881e30425005e00b803f095a2764002802103e6028c9558065016607ec0f680b4802f363436e84ad27ee366c6ce8021000a00fc00b86ab2a824f8c45f401783f61a4c0328371102a06ec0f992ff0ec202cc37d4005804e1a9c6e2803f095a4aac0028123002e0074530802103c6019c16187f329760a9c720401d802e00fc353800506a612b400e835f00de1faa00ec017004e33e4370862124d9005e01f86a7000a0d4c25689d913020f2c00b8cf90dc21b74334926d05c61eb200bc03f0d4e00141a983cb095a276408d8123004e135c03394bf00f201f405d92f709e6087c947801d1d31001695580270d4e371401f8d8f1b1a1f446cd904903c61b8c29c823506e201d44ae94fb14d21fd402983c91236256c01781710062012424d80171616076402287a90852001455d93cb148a2aa410e8a6680eb363436e8d9b0fa2009c353803f095a00841f493e30dd5014e8248d9b0fa2009c353803f12c5009e353803f118e014c01387d11b36257467683a3071e176405f8898804f014c46386a7007e12b4091811b06a6019c95b868f05b20d9c0138eea80df03241fe945c80a71d0446386a7080e0e3430a85b50dbe1b643e889a10bb901163988de104ba05e201fc03f008a231c00f404582d600fe3578053095a0114091806f00ea53040fd8053255612b43578045024601bc0e884ad00a61abc16b8045003e048c08d806f102a05bc0f8803f128e056201fc1f30d264aac03286f90f4600fc67c837125fd01d6a3687f280df22243f99578808b1abc02984ad05ae36346cd86dd008900fe0f9810103e6074c037803f0f4a01d201fc03f00de01ec2ab8559020a040c07281e5010707e40df88c480f701bc01f86dd0dc21b8c03d881901da040c07285672b5a056c06b407b83e600fc037807b01120374aec882b0f1e05f49bc407b807e01bc0ad807b180a328c2b380d72b5901ee100811903ca05f446240758c861a4c03a855700f6301441781f880eb14e408a86430d2605f448b403f80de074c349823500c608c401f81050c86080a01fc06303e600fc3d28102807f08c4031823503e614e403a80e901da039408581ed0d3e4ff4ad6865b0f0e1e143c687450f5e487c3cf86ed0ad607940c381f90532535401f859080eb1e940f9406f83a607cc037823500c602543d280a080df07cc041806f0aba156404a820117a101be29c812500ea02740e985c101421e940378094820316bc29c823b0ac2156c2af810102562f4410c809482570404321812b023207ac19587ee82571a7c3218693025657641958823180a1f54aba4101820a03b408185672bb220a43cf810084331f640fc4213993607e2080d18103f1033607d81fb0d26193408a8099035604040558705019a08b49bc815d0a761f8a080c0990356025c2b0864d026209ec0fc934504fa)))) (q (q (ReplayFast.packedGroup 6 0xb0a025c61b000d01260138c14808b0b9c00840439e2e067c3728091245100fe00380270395007e013801e803b007454d403b8076010c8e0802700220b9c8798021007e0114754815504b609a415a823f137a30144d291c5237208ac89185fd13e9010e01d8043238201160038021002245ac75482430482471487991230d82388c46486e704d246e2021c027004215f402c82b5238236cc7ec8ea9029a26f40218c05134a0cac91f86a10eee413c31589f68087001c0138ea9029a1084010857d0022096c2648043236a0b8469491c522461afc360861b0c32267c144803115f242dc91c8214807700ec8e0403f80863aa201dc03f00763aa400882e70042010e00390f3048608fc8b59123238a1864713403b808600fc022803b0282051c708403b804e3f6409487b50e4a4c4c38694711d86029483b86b31ec200ec02a8ea8808b3aa40248fd901e242dc4de95f9008a036401a815300aa1c1c38693130e4604b40d681cd255a347ca334049828205147d74043804e00fc024804b004240ac0d8831f01de010c7ec8ea9025200d43db872525d61c34088805502ea033c0ef404b804210048154049804e0084008804905ce40ac1fe930d1d5243cc121916a80933aa402480212056206c0224049829e05347d74045a16e3f6406c9077006a068c0bb881100a9010e021902b00421004754814d1fb1010e0a38ea8807f008401f8bd11d5201a44d491c1004e01a44e481e704d247148da91b90fbe43cc121823f0456448c2fe8a08807f001c01094d91d5247040f38269236a46e43ef90f3048608fc8b591230bfa389a01ec447032900e61308155194500b61308eaa803f20743b2401d803a01642a08018803b007465380070646007c0038323004e30141998b6d178227e435082cd2b1a01a469d878719ee1de438f8caf0c56483a010c007062a004200ec0270d2630144fc81bf2bda18f46574019800e009c35386ef046208bc1228f9c8023001c008801f0646535c30c95790412007400c8a17142628f450c401d800e004400f94d70c32007466b80070022007cabc82090646007466c8a3d19a10066003918f0022007ca6b8619000655e4104832309fe32b46538a3d195d0046010801104724464016801d0cbe465446980071b8a179467787652731004600393db00723a5c0108003007a461c0218011231a09ac8c9803f23110046010801119de0062021c0071cea08cc0af9538803300842f280191cea446201ec0391d2e0044010826d04ce46248c6919319de17f43ba916080733a5c00880210472446401e918704ce00e201ec03d2312000c0108239232600fe3ef8a52807b008411c91191d2e00441358039a31a33bc2f2402d805a004401085e7047244648c9862114a60e6c2f2402d800e00842f38239223200746e2866929ae1b84016918f007a37248ca9031054a0f0c67683eb09d609644918e9708f6461c8c69025019e00e422e8e2d0e0e41ac3c8824906ae462a01ec5e7019206840db81b903664c34333906b204a42848b09195206203d40a280df053a0fac027845d231900b600385e70cbe535c19186691b8a000c0108239223200748c7903123220f0c67683eb230e46342c18ca301520dfc52985e504524e542298b5c80430084016918e8043001c01094d70c3215e401bca17006308a44d7402d819602dc00e84a31d2e09748c64021800e371400e8f21018e0082013cdc5000d008e01180271d4a079c8dd402784be09b47554023a36e3a8c13491b2803b3a6400340199d2e43ac1219160802f0b9c14b401383c623ec4be845b0429001e0018006801700c41174007800e002c068832f0131002e00e800700221b5403b8131002e026419680b502c602ac01380f3001607544b7802b03f600f400994c1298a082408680f72782134a009c099011e0b3400984b702ad002e00e813100ee001c36a8099065a02d40b180ab004e03cc18981f901ee023c16686a10016159c06a881f0f4223fc94c81c509060e041b98225044e01aa005c01d000e004404c832d016a058c0558313011e1a8416680f7026201dc36a802701e6019c00b800b00560064097803d03f628b46d681f30ede208c9e682f9255a049c2b294ca80170074003801101320cb405a8163015607e4189808f045e08ec35082cd01ee04c403b86d5004e019c005914b03f600dc011817302da206c0f986ab078a13e42b292ad253245cc3d9882280170074003809906260cb405a816301ee04c403b86d50156009c36f83450686002c048802d140e0614a02402d83f207ec1d681731d461ba48b382e7048643c2013c06700223c5c04b81f900e6009c00581d4804f092c434400b868a0d0caaf82e7004d001e00580ab00b2001c03b8695003a005c04c802d01a21b5c38f871d0f021f2c3de818f00c600fc0a9935f011e5314a1e8e5c807f02ac117800f0aca07e407b92c4805b02640058059000e01dc34a801d002e1b5c3c0803f00ce025c78b802d011e3eac06d935e805b04c400894c1062600b40ea403f8016026400e80b5006e027c12783130ea203dc8a6400b800e156400e86f303b601dc0088495007e09dc005883900e24a6c0de80990a7a168406881830aca056c28e403f8022029c7f081671265002e2548070800f03cc01b8077000e07ec00b86950a92002a003c0770d2a) (q (ReplayFast.packedGroup 6 0x18c034807100f702740674071800e043402780b7244601c416481b5027e04f40a48e2080e300840ee8221027501a6034806b8042001c0868747103650b40404069804200144dd8e23289d018e03180070092043c0108a4714b201cc1158d2f23a6414455c87870f0a19442b28005013a43843bc921f155e029ca3394a72136054c117824d01964ad2031c0070092043c0108a470d420ad452c8073059a02740538063044655ca031c06b014e3a02024c003000e00845b68bc1009201760a48eae8093000c03886a127fa00040248cac803b000c00e400f845e003a024c0052179001e02d80b7056a018c0248007013a02d2003c05d217a02740018059014e071c0038bd103ae1234a88406380d23aba024c003004201c404e804909fe016c06780b71fb60ff44df405d809e016e4dd80451fb9003e03b8517001d015e0728252809b3ab471081ad1c1900ee0008b8300a22dfc4d78b3b0d260cacad1803b01222de40e387bb0097000c02c403b935e000c0068b6c804b000c5b64013800601c2000c0010ca600845c240018002194c031400180020cc415c905106721e243b887a70452058409385650d3e07841d884f68003194c000832b17b100063298b2f0026000432985e7004a193464687a5005b000c301402584520bcc2f38185224d004e000813705e6194c2f38651165e027410d8dcd11b208dc00940018ca600040258003143232bc006c0690059000609b85af0d3e08a4000805700b6549a000c07b045200ec0b081270d2616bc03e82cd05a20b3c11486590cb61a7c001800d0bde1f843f487e70ed61e9c3d7878f0f26209c19c833b255a0aec0de81a7010a1594026813d028605140e3873d0ada01747e180011946070c083400d824e00fc1d884f709ea159411792b120a24ab40d280850576208c41281bf028600943df8759048e4c24107800d08be148a01dc6930b5e01ec03e82d1059e08a401f82f30ca6196432d869f0bce1dbc3b987030ee21f543b5882b0f123de4956833906760ec42b282bb034e0134592879d000613bc117805d2bb2000401d807f04de026c10782630b9101fe13883ed06aa17241218e7109123a0a03ec69f0e961dbc945407b807e1a7c253867704524a2c47f87730aca1daca8f8f7880f301dc32e4011815e0042029c1ff002100fe03c8010807b0b84008401785c60042002c003007e005c0298055007a0e94751807b002e014c002825d007501ee00b8053007a01541d291b7007f005c0298055007e00f603380110006001400b807d007a008403580b1003e02944c080190ab257ac062885f0112517c029863b0546112c1b8807b007645b412e8e8a807b0044001801700a6015403f873f00420c7c03e803d1e2e1f740278075039207644d3893f133501fe0108011002e014c00280c107920f2c2f985fd166a01f478b80750e76036c91c807f010e024c21c88b31296038411780c3009e5012043c0110ac2067422582e301c24ad203fc005018201d40d780d5089621c412b4005800603ac00b80530c0a01d4002816900fd00fe1bc8c850352329a002c01700a6027c2368fbf000a019c06240058022005c93d8053007e00148b681e71d15001601f8011002e014c93d808701d6027c23695511f7e18142f9805500ea008439d800509e6532c25c80a322ce119c3e39263297a0812051cc5122cd00fe008801700a6027c02a807d007e02fc03680a318a202ec13091b68147004400b805324f617f405d826115f5027e00b80530c0a01d403fc0210cb901ee05d80bf04c2213a00bc011013e01d403f807b0dbe01ac06780a30322005a051c02100ea01fc03d80d7013e04d411980cf00d6028c05580990dbe1994103860b264e0bbc53c818b05e9027e001809e815701ec03586e10155027e04f807101fe019427f91c8813f01d403f807b01ae438c04f80fd22e1027e03a807f01f601ec03580ff00b206f404f80d721c603cc27f80bb22e103ce19580f522d9027e03a807f00f6028c04f93610d2a1eea04fc0110dc21b6436f8075013e16d407987c110a60b9c0728b5281ff01d403f807b00b206f4651869501fe2c8c03a807f00f612748d440ff80ea01fc03d804881fb0ae458b40fb80ea03ea074c03901d2283207dc07f009e01ec8b880bb007203e60348eaa81b31b8c06c40f780f6263207ac2b915bd03ce025907e81df32343298c8a81db01ec2d240ab880202aa074c25b13f10396084929e818704e412e80c31d75037e03e801081bb008418f40dba36a47040f38ea8804f071c27f80708027009c00940d9804e37ea00dc0270035035e0138f2081ab009c3594007916e001a068c323000d033e013899e819b009c14440cb804e1fea062c995000d02fe01389ca8177009c4e140b7804e4c3205ac02728f902ce0138b988163009c2cd40ab804e37a2054c11f000d029e01382a6814b009c40e40a3804e3e2a050c02729c1027e1568006813b53640034099804e38d204bd3fb000d0256a19800681231c04003408f8dce001a044cdb7000d020e77e8006810349b4003407f8d86001a03ec6c1000d01ee377800680f31afc00340778d4e001a03ac6a5000d01ce013921880e3009c602406f804e29b2035c02703c5019601389d080c7009c6104061804e307a02ac615000d014e30c800680a3009c5a5404f804e) (ReplayFast.packedGroup 5 0xbba00fc0170052007c0338095019a088406e8e20805302dc01080171c42002e1fe800a8047000c002804f012e008c05b80770ab6025401490550516094c8224023804209d200bc127002e000c0188e8b004200f44d380451cb208f47379137004500c6001803d0142008e0008eb0802f000c002812700ee00f44df8067134e005c02f80231d16013c06580b7014203146848eb10826018c6f880ef1d4e109c75140238006011472c8067004200f400d823d018a39bc071828e8027000c75581290f6e1ed497593130025007601080311cdd004e0018077004200f403380131c42539c01b8e6e8027000c0038eab024e3b0c71b80130386344c02640138006001c03b8eab0aea0914294825504a613d40ba811707d238340208ea2801b008400a89a8800b0344001c003002600340324003806a010c0028021000e015402d803300460f2c2f98003007200740398049003200344de89af078e4c944c240038066126c06d8485000603e201cc06700ee156c04a8f5101da53ac1088057048900d602180050042001c02a80671302016c0348047006a158402e80b3009e18ec01185fd0796501401c805901da110c07080170fad00e60258039017648fa034c043000e015400e8073001a284c4c2806d0a964f2c50c4043808601a40108015004901a60218021001a00544d74043805e003450b4003800603a2013c003004d00e60018038805300a4021406380062be202ec0030415016e00181d680b300a461b404980063b82023c0291e2d00f6014808e806b00a491c403380060e92017c003195900a606f8006802b000411490330b2a209433a956e8017002c5128fa9029a391a005ceab0d8e42e2003c007004200a440d800b002a513c022804f050e027406781971e3a261200acccb0017000c00a8029013a016400580210446001c4de81271376086c220959d00920cac38e8927135d0056005802900ee008497b800701763664a7389bb007a4b5c0fa813b002a039a014c033001600844dd8067007a388c73a81f500ea02f40148047279a11140178601298d00a60018033000e002c4dd809d00b20114029805b137a00a405d901f1b2e3a2c84d8f4901e2069401a80d302fe0444978872b2a221c540f440298042002c0fe82930dbe0202005c003004207f406580b7009e389c69486f71a5a0aa40338075000a03640148dc300164b22019c021000e00cc01b912680670174a27804f04ca001c0028ccb050e3d947ee902f217a00cc28f817f011901760228cca80930194003c05d00c6001c024810f021a513c029806b00dd014e002802100a6388c177405d80f642f402e800680c7))) (q (ReplayFast.packedGroup 4 0x3e0028ab919162bcc41740078042002c003800d0012156c0088575001e008c00a89d5015a01141218422802b156c40d83fd0331003e00580010042156c007853d001a002404a863b0d2a06f448b8bd6802703dc5c14011800602a407683eb00f1003e122800e80170004017800119ae0004030801109fe002c0868011038e42e402980cf2809002e000804b002200840e384ff000e00fc0068009120a08bca5d8b830d4245cc2b284f300165012008ca170003003400a80210d3e000400895a10026008401280510012083411f8acd0bda1f843ea8e672aea291c0238b628027004400083c0802300140108b7e801b000c002800d0afa0084755803d0026088c11c913701ae3ac40088e47007626f42c280b88027000c01e8011003a285a008c003001a15f4755803d09fe009c72380d70132199c0168eb08017008405b80cf001500360018011001a00f401080d7002500360018eab007a00440068017005238840a28e46802f000c01e8021018e004e11c8012801b0034504401380060044010803d011639ba008c003000e0084755803d0026005c00f80111c42206c01480c7019215d433385a31a560fb41f58e471d1638dc7518ead08323a92014c0210015004600980171c42000c002802100ce01dc01e80dd0022100401584b916ae) (q (ReplayFast.packedGroup 1 0xbc50b800100c2000c0008695001600340048007003200142b28083001d0016002853d00421a5400880c50ab2006c518801320a223d45bd40118d2a) (ReplayFast.packedGroup 0 0x1803d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35454 : (runProg 6 (evenMask 217) (s35454,get4 s35454 0) p35454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h93 h94 h95 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35454 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,Z7191,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4879 u76 76) u117 117),(R Z7846 u52 52),(R u65 Z853 65)⟩,⟨Z1885,Z5612,Z1885,Z1885⟩,⟨Z2655,(R Z6732 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z267,Z4207,(R Z7379 u108 108),Z267⟩,⟨Z1108,Z5002,Z1108,Z1108⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u121 Z2957 121),(R (R (R Z6820 u31 31) u68 68) u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R (R Z7562 u52 52) u108 108),(R u65 Z424 65)⟩,⟨Z1375,Z5256,Z1375,Z1375⟩,⟨Z2256,(R Z6020 u68 68),Z2256,Z2256⟩,⟨Z3337,Z6919,Z3337,Z3337⟩⟩,⟨⟨Z673,(R Z4746 u76 76),(R Z7727 u108 108),Z673⟩,⟨Z1730,(R Z5499 u117 117),Z1730,Z1730⟩,⟨Z2458,Z6440,Z2458,Z2458⟩,⟨Z3596,(R (R Z7044 u31 31) u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7244 u108 108),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4923 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1927,Z1927⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R (R Z6755 u31 31) u68 68) u95 95),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z298,(R Z4315 u93 93),(R (R (R Z7444 u28 28) u31 31) u95 95),Z298⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R Z5770 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4576 u117 117),(R Z7596 u28 28),(R u90 Z485 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5294 u117 117),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2320 u61 61),(R (R Z6136 u31 31) u95 95),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4801 u76 76),(R Z7749 u28 28),Z705⟩,⟨Z1757,(R Z5525 u93 93),Z1757,Z1757⟩,⟨(R Z2501 u108 108),Z6516,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3661,Z7068,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u76 76),Z7295,(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z4958,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1965,Z5670,Z1965,Z1965⟩,⟨(R u62 Z2781 62),(R Z6780 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),(R Z7464 u108 108),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5208 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2138,(R (R Z5825 u56 56) u120 120),Z2138,Z2138⟩,⟨Z3115,(R Z6863 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z550,(R Z4660 u117 117),(R Z7632 u52 52),Z550⟩,⟨Z1649,Z5435,Z1649,Z1649⟩,⟨(R u62 Z2358 62),Z6248,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3449,Z6974,Z3449,Z3449⟩⟩,⟨⟨Z771,(R Z4826 u76 76),(R (R (R Z7787 u31 31) u95 95) u108 108),Z771⟩,⟨Z1794,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1794,Z1794⟩,⟨Z2560,Z6628,Z2560,Z2560⟩,⟨Z3737,(R Z7103 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u76 76),Z7335,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4981,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6802 u68 68) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R Z7510 u52 52),(R u7 Z344 7)⟩,⟨(R u90 Z1316 90),(R Z5233 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5858 u117 117),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 Z3202 126),Z6888,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R (R Z7688 u28 28) u31 31) u95 95),Z620⟩,⟨(R u65 Z1692 65),(R Z5460 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6328,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R (R Z7004 u31 31) u95 95),Z3519,Z3519⟩⟩,⟨⟨(R Z806 u76 76),(R Z4847 u76 76),(R (R Z7813 u52 52) u108 108),(R Z806 u76 76)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R Z2610 u122 122),(R Z6713 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3786,Z7147,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7200 u52 52),(R u1 Z15 1)⟩,⟨Z864,(R Z4884 u76 76),(R Z7852 u52 52),Z864⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨Z2660,(R Z6737 u68 68),Z2660,Z2660⟩⟩,⟨⟨Z272,Z4216,Z7398,Z272⟩,⟨Z1115,Z5007,Z1115,Z1115⟩,⟨(R Z2053 u56 56),(R Z5743 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2961 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4532,Z7567,(R u65 Z431 65)⟩,⟨(R Z1389 u95 95),Z5263,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2260,Z6048,Z2260,Z2260⟩,⟨Z3352,(R (R Z6923 u31 31) u95 95),Z3352,Z3352⟩⟩,⟨⟨Z679,(R (R Z4770 u76 76) u93 93),(R (R (R Z7734 u28 28) u31 31) u95 95),Z679⟩,⟨Z1741,(R (R Z5506 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2467,Z6472,Z2467,Z2467⟩,⟨Z3616,Z7053,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R (R Z7258 u31 31) u95 95),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),Z4927,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨Z2722,(R (R Z6760 u68 68) u108 108),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z308 7),Z4330,(R Z7448 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5777,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R (R Z6851 u31 31) u68 68) u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,Z4582,Z7605,Z496⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5300 u56 56) u120 120),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2334,Z6176,Z2334,Z2334⟩,⟨Z3413,(R (R Z6950 u31 31) u95 95),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4806 u76 76),(R (R Z7757 u28 28) u52 52),(R u7 Z716 7)⟩,⟨Z1761,(R Z5534 u93 93),Z1761,Z1761⟩,⟨(R Z2505 u108 108),(R (R Z6564 u28 28) u52 52),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3689,(R (R Z7073 u31 31) u95 95),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4018 u76 76),Z7300,(R u65 Z68 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4967 u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1971,Z5685,Z1971,Z1971⟩,⟨(R u126 Z2815 126),(R Z6785 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4390 u93 93),(R Z7481 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5214,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2151,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2151,Z2151⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6867 u52 52) u68 68),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z557,Z4668,(R Z7641 u52 52),Z557⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5439 u117 117),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2365 62),Z6268,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3456,(R (R Z6983 u31 31) u95 95),Z3456,Z3456⟩⟩,⟨⟨Z779,(R Z4831 u76 76),(R (R (R (R Z7792 u31 31) u52 52) u95 95) u108 108),Z779⟩,⟨(R u107 Z1805 107),(R (R Z5562 u93 93) u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2584 u52 52),Z6644,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3757,(R Z7108 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4080,Z7346,(R u20 Z161 20)⟩,⟨Z1079,Z4986,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6806 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4458 u56 56) u120 120),(R Z7520 u52 52),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5240,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u107 Z2232 107),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6894,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R (R Z4723 u56 56) u120 120),(R (R Z7699 u31 31) u95 95),Z632⟩,⟨(R u65 Z1700 65),Z5468,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2409 63),Z6360,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3528,Z7010,Z3528,Z3528⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4855 u76 76) u117 117),Z7824,(R Z810 u76 76)⟩,⟨Z1847,(R (R Z5595 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2632,(R Z6718 u68 68),Z2632,Z2632⟩,⟨Z3792,Z7153,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R Z7211 u108 108),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),(R (R Z4890 u76 76) u117 117),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1919,Z5633,Z1919,Z1919⟩,⟨Z2664,(R Z6743 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z290,Z4228,Z7412,Z290⟩,⟨(R Z1124 u94 94),Z5013,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,(R (R Z5750 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6834 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4544 u56 56) u120 120),Z7583,(R Z461 u26 26)⟩,⟨(R Z1393 u95 95),Z5269,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2268,(R (R Z6068 u31 31) u95 95),Z2268,Z2268⟩,⟨Z3372,Z6927,Z3372,Z3372⟩⟩,⟨⟨Z689,(R Z4774 u76 76),(R (R (R Z7738 u28 28) u31 31) u95 95),Z689⟩,⟨Z1749,(R Z5513 u93 93),Z1749,Z1749⟩,⟨(R Z2480 u64 64),Z6492,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3620,(R Z7058 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,(R Z3983 u76 76),(R (R Z7264 u31 31) u95 95),Z35⟩,⟨Z961,Z4932,Z961,Z961⟩,⟨Z1954,(R Z5659 u117 117),Z1954,Z1954⟩,⟨Z2735,(R Z6766 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4343,(R (R Z7453 u31 31) u95 95),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5040,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5784 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R (R Z6855 u31 31) u68 68) u95 95),Z3071,Z3071⟩⟩,⟨⟨(R Z518 u43 43),Z4630,(R Z7614 u108 108),(R Z518 u43 43)⟩,⟨(R u62 Z1515 62),(R Z5308 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2344,(R (R Z6200 u31 31) u95 95),Z2344,Z2344⟩,⟨Z3424,Z6959,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4813 u76 76) u93 93),(R (R Z7768 u28 28) u52 52),(R u71 Z736 71)⟩,⟨Z1765,(R (R Z5538 u93 93) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R (R Z6580 u31 31) u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z7078 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4028 u76 76),Z7309,(R Z87 u68 68)⟩,⟨Z1038,(R Z4972 u93 93),Z1038,Z1038⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨Z2825,(R Z6793 u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4408 u93 93) u117 117),(R Z7491 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1251 57),(R Z5224 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,(R (R Z5840 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u62 Z3191 62),(R (R Z6876 u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z572 u28 28),Z4686,(R (R Z7654 u31 31) u95 95),(R Z572 u28 28)⟩,⟨(R Z1658 u94 94),Z5448,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2380 126),Z6300,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,(R Z6988 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z787,(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7799 u108 108),Z787⟩,⟨Z1819,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1819,Z1819⟩,⟨Z2590,(R Z6660 u108 108),Z2590,Z2590⟩,⟨Z3763,(R (R (R Z7128 u28 28) u31 31) u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4110 u56 56) u120 120),(R (R Z7358 u28 28) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4991,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5728 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R Z6810 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4475,(R (R Z7531 u31 31) u95 95),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5245,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5972 u68 68),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3303 126),Z6901,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4737 u76 76) u93 93),(R (R (R Z7703 u31 31) u52 52) u95 95),(R Z650 u93 93)⟩,⟨Z1712,(R (R Z5485 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2429,Z6400,Z2429,Z2429⟩,⟨Z3575,(R Z7023 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R Z4861 u76 76),(R Z7829 u108 108),(R u1 Z823 1)⟩,⟨(R Z1867 u68 68),Z5601,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2640,(R (R (R Z6722 u31 31) u68 68) u95 95),Z2640,Z2640⟩,⟨Z3806,(R Z7165 u52 52),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,Z7220,(R u65 Z23 65)⟩,⟨(R u90 Z907 90),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1923 u117 117),(R Z5639 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2700,(R Z6750 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z294,(R (R Z4242 u56 56) u120 120),Z7428,Z294⟩,⟨Z1129,(R Z5017 u117 117),Z1129,Z1129⟩,⟨Z2074,(R (R Z5765 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6840 u28 28) u68 68),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z473,Z4560,(R (R (R Z7588 u28 28) u31 31) u95 95),Z473⟩,⟨(R u90 Z1433 90),Z5275,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2310,Z6084,Z2310,Z2310⟩,⟨Z3378,Z6934,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4780 u76 76) u117 117),(R Z7743 u28 28),(R Z701 u94 94)⟩,⟨Z1753,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1753,Z1753⟩,⟨Z2489,(R (R Z6500 u31 31) u95 95),Z2489,Z2489⟩,⟨Z3647,Z7062,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3992 u76 76),(R Z7283 u108 108),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4952 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨(R Z2745 u61 61),(R Z6771 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4358 u56 56) u120 120),(R (R (R Z7457 u31 31) u95 95) u108 108),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R (R Z5048 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5820 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6859 u68 68) u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4642,(R Z7625 u52 52),(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5427 u93 93) u117 117),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2348,Z6232,Z2348,Z2348⟩,⟨Z3434,(R Z6969 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4820 u76 76) u93 93),(R (R Z7777 u31 31) u95 95),(R u71 Z749 71)⟩,⟨Z1788,(R Z5544 u93 93),Z1788,Z1788⟩,⟨(R u121 Z2542 121),(R (R Z6592 u31 31) u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z7092,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4038 u56 56) u76 76) u120 120),Z7325,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2842 63),(R (R (R Z6797 u31 31) u68 68) u95 95),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4416 u93 93),(R Z7499 u52 52),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5229 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3195 126),(R (R Z6881 u52 52) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z606,(R (R Z4700 u56 56) u120 120),(R Z7665 u52 52),Z606⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),(R (R Z6313 u31 31) u95 95),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3510,(R Z6995 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z799,(R Z4843 u76 76),(R Z7806 u52 52),Z799⟩,⟨Z1825,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2602,Z6688,Z2602,Z2602⟩,⟨Z3780,(R (R Z7140 u31 31) u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R (R (R Z7366 u31 31) u95 95) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,Z4996,Z1102,Z1102⟩,⟨(R u71 Z2021 71),Z5733,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6815 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4501 u56 56) u120 120),Z7547,(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5251,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2241 107),(R (R (R Z5996 u31 31) u68 68) u95 95),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z7713,Z654⟩,⟨Z1724,(R (R Z5491 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u107 Z2440 107),Z6424,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,Z7038,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z7840 u52 52),(R u65 Z845 65)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨Z2646,(R Z6726 u68 68),Z2646,Z2646⟩,⟨Z3833,Z7176,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R Z7192 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z7848 u52 52),(R u65 Z854 65)⟩,⟨Z1893,(R Z5613 u117 117),Z1893,Z1893⟩,⟨Z2656,(R Z6733 u68 68),Z2656,Z2656⟩⟩,⟨⟨Z268,Z4208,(R Z7384 u108 108),Z268⟩,⟨Z1109,Z5004,Z1109,Z1109⟩,⟨Z2032,(R Z5739 u117 117),Z2032,Z2032⟩,⟨(R u121 Z2958 121),(R Z6821 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4516,(R Z7563 u108 108),(R u65 Z427 65)⟩,⟨Z1376,Z5260,Z1376,Z1376⟩,⟨Z2257,(R (R Z6024 u52 52) u68 68),Z2257,Z2257⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨Z675,(R (R Z4747 u76 76) u117 117),(R (R Z7728 u52 52) u108 108),Z675⟩,⟨Z1732,(R (R Z5500 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2459,Z6452,Z2459,Z2459⟩,⟨Z3613,Z7046,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7246 u52 52),(R u65 Z28 65)⟩,⟨Z917,Z4924,Z917,Z917⟩,⟨Z1928,(R Z5648 u117 117),Z1928,Z1928⟩,⟨(R Z2716 u84 84),(R Z6756 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4316 u93 93),(R Z7445 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z5032 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R (R Z5771 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),(R (R (R Z6848 u31 31) u68 68) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4578 u56 56) u120 120),(R (R Z7600 u31 31) u95 95),(R u90 Z486 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5295 u56 56) u120 120),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2321 u61 61),Z6148,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4802 u76 76),(R (R Z7750 u28 28) u108 108),(R u7 Z707 7)⟩,⟨Z1758,(R (R Z5528 u93 93) u117 117),Z1758,Z1758⟩,⟨(R Z2502 u108 108),(R Z6528 u52 52),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3663,Z7069,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4008 u76 76),(R Z7297 u28 28),(R u1 Z45 1)⟩,⟨(R u20 Z982 20),Z4959,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1966,Z5681,Z1966,Z1966⟩,⟨(R u62 Z2789 62),(R Z6782 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4380 u93 93),(R Z7466 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5210,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2141,Z5826,Z2141,Z2141⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6864 u68 68),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z551,(R (R Z4662 u56 56) u120 120),(R Z7633 u28 28),Z551⟩,⟨Z1650,Z5436,Z1650,Z1650⟩,⟨(R u62 Z2360 62),Z6252,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,Z6976,Z3451,Z3451⟩⟩,⟨⟨Z774,(R Z4827 u76 76),(R (R Z7788 u31 31) u95 95),Z774⟩,⟨(R u107 Z1796 107),(R Z5549 u93 93),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2566,Z6632,Z2566,Z2566⟩,⟨Z3739,Z7104,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4056,Z7337,(R u20 Z157 20)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4983,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6803 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4440,(R Z7512 u28 28),(R u71 Z362 71)⟩,⟨(R u90 Z1317 90),Z5235,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2226 107),(R (R Z5860 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7693 u28 28) u108 108),Z621⟩,⟨(R u65 Z1694 65),(R (R Z5461 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z6332,Z2396,Z2396⟩,⟨Z3521,(R (R (R Z7005 u31 31) u95 95) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z807 u76 76),(R Z4851 u76 76),(R Z7817 u52 52),(R Z807 u76 76)⟩,⟨Z1836,Z5591,Z1836,Z1836⟩,⟨(R Z2611 u122 122),(R Z6715 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3787,(R Z7148 u108 108),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,Z7202,(R u1 Z16 1)⟩,⟨(R u20 Z868 20),(R (R Z4885 u76 76) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1898,(R Z5628 u117 117),Z1898,Z1898⟩,⟨Z2661,(R (R Z6738 u28 28) u68 68),Z2661,Z2661⟩⟩,⟨⟨Z287,Z4223,Z7400,Z287⟩,⟨Z1118,(R Z5008 u117 117),Z1118,Z1118⟩,⟨(R Z2054 u56 56),(R (R Z5744 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2962 121),(R (R (R Z6830 u31 31) u68 68) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4540 u117 117),(R Z7568 u28 28),Z436⟩,⟨(R Z1390 u95 95),(R Z5264 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2261,Z6052,Z2261,Z2261⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4771 u76 76),(R (R (R Z7735 u28 28) u31 31) u95 95),Z680⟩,⟨Z1743,(R Z5509 u93 93),Z1743,Z1743⟩,⟨Z2472,Z6476,Z2472,Z2472⟩,⟨Z3617,Z7054,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R (R Z7260 u31 31) u95 95),(R u65 Z32 65)⟩,⟨Z943,Z4929,Z943,Z943⟩,⟨Z1951,Z5656,Z1951,Z1951⟩,⟨Z2723,(R (R Z6762 u52 52) u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z310 7),Z4332,(R (R Z7449 u28 28) u108 108),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z5779 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z6852 u31 31) u68 68) u95 95) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z499,Z4584,(R Z7608 u108 108),Z499⟩,⟨(R u62 Z1504 62),Z5301,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2336,Z6180,Z2336,Z2336⟩,⟨Z3415,Z6953,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R (R Z7759 u28 28) u108 108),(R u7 Z720 7)⟩,⟨Z1762,(R Z5535 u93 93),Z1762,Z1762⟩,⟨(R Z2506 u108 108),(R (R Z6572 u31 31) u95 95),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3691,Z7074,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4020 u76 76),Z7302,(R u65 Z69 65)⟩,⟨Z1023,(R Z4968 u93 93),Z1023,Z1023⟩,⟨Z1972,(R (R Z5690 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u126 Z2816 126),(R Z6786 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4392 u93 93),(R (R Z7484 u52 52) u108 108),(R u71 Z332 71)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨Z2157,(R Z5833 u117 117),Z2157,Z2157⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z6870 u68 68) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z559,(R (R Z4682 u56 56) u120 120),(R Z7646 u28 28),Z559⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z5440 u56 56) u120 120),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u62 Z2367 62),Z6272,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,Z6984,Z3469,Z3469⟩⟩,⟨⟨Z780,(R Z4832 u76 76),(R (R (R Z7793 u31 31) u95 95) u108 108),Z780⟩,⟨(R u107 Z1808 107),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2585,(R Z6648 u52 52),Z2585,Z2585⟩,⟨Z3759,Z7112,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,Z4092,(R (R (R Z7353 u28 28) u31 31) u95 95),Z163⟩,⟨Z1080,(R Z4987 u117 117),Z1080,Z1080⟩,⟨(R u71 Z2007 71),Z5715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2935 57),(R Z6807 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4459 u56 56) u120 120),(R (R (R Z7522 u28 28) u31 31) u95 95),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5241,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2233 107),(R (R Z5918 u31 31) u95 95),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6895,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4724 u56 56) u120 120),(R (R Z7700 u31 31) u95 95),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5469 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2411 63),(R (R Z6368 u31 31) u95 95),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3531,(R Z7012 u108 108),Z3531,Z3531⟩⟩,⟨⟨Z811,(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z7825 u52 52),Z811⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨Z2633,(R Z6719 u68 68),Z2633,Z2633⟩,⟨Z3801,(R Z7154 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R Z7213 u52 52),(R u65 Z20 65)⟩,⟨(R u90 Z895 90),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u117 117),(R Z5634 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2665,(R (R Z6744 u68 68) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z291,Z4234,(R Z7419 u108 108),Z291⟩,⟨(R Z1126 u94 94),Z5014,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2061,Z5761,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6835 u68 68) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z462,Z4545,(R Z7584 u108 108),Z462⟩,⟨(R u90 Z1421 90),Z5270,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2295,Z6072,Z2295,Z2295⟩,⟨Z3373,(R Z6928 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z691,(R Z4777 u76 76),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u95 95),Z691⟩,⟨Z1750,(R Z5514 u93 93),Z1750,Z1750⟩,⟨Z2482,(R Z6493 u28 28),Z2482,Z2482⟩,⟨Z3642,(R (R Z7059 u31 31) u95 95),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u76 76),(R Z7268 u108 108),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4933 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,(R (R Z5660 u56 56) u120 120),Z1955,Z1955⟩,⟨(R Z2740 u61 61),(R Z6767 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4344,(R (R Z7454 u31 31) u95 95),(R u71 Z319 71)⟩,⟨(R Z1177 u95 95),(R Z5043 u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2119 121),(R (R Z5786 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6856 u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4636 u117 117),Z7615,(R Z519 u43 43)⟩,⟨(R u62 Z1516 62),(R (R Z5310 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3425,Z6963,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4814 u76 76) u93 93),(R (R Z7769 u31 31) u95 95),(R u71 Z740 71)⟩,⟨Z1768,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1768,Z1768⟩,⟨(R u57 Z2518 57),(R (R Z6581 u31 31) u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,(R Z7080 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4030 u76 76),Z7312,Z88⟩,⟨Z1044,(R Z4973 u93 93),Z1044,Z1044⟩,⟨Z1976,(R Z5698 u117 117),Z1976,Z1976⟩,⟨(R u63 Z2836 63),(R Z6794 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4409 u56 56) u93 93) u120 120),(R (R Z7492 u31 31) u95 95),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),(R Z5225 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨(R u62 Z3192 62),(R Z6877 u68 68),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z4688,(R (R (R Z7656 u31 31) u95 95) u108 108),Z599⟩,⟨Z1659,(R Z5450 u117 117),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6304,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,(R Z6990 u52 52),Z3495,Z3495⟩⟩,⟨⟨Z788,(R Z4839 u76 76),Z7800,Z788⟩,⟨Z1820,(R (R Z5573 u93 93) u117 117),Z1820,Z1820⟩,⟨Z2592,Z6664,Z2592,Z2592⟩,⟨Z3775,(R (R Z7133 u28 28) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4111 u56 56) u120 120),(R Z7359 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,Z4992,Z1098,Z1098⟩,⟨(R u71 Z2016 71),(R (R Z5729 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6811 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4484,(R (R Z7534 u31 31) u95 95),(R u1 Z392 1)⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5988 u68 68),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3306 126),Z6903,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4738 u76 76),Z7705,(R Z651 u93 93)⟩,⟨Z1717,Z5488,Z1717,Z1717⟩,⟨(R u107 Z2432 107),Z6408,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3577,Z7026,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z827 1),(R Z4862 u76 76),(R Z7832 u52 52),(R u1 Z827 1)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5602,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2642,(R Z6723 u68 68),Z2642,Z2642⟩,⟨Z3823,(R (R Z7168 u52 52) u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R Z7223 u108 108),(R u65 Z24 65)⟩,⟨(R u90 Z908 90),(R (R Z4899 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,(R (R Z5640 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2706,(R Z6751 u68 68),Z2706,Z2706⟩⟩,⟨⟨Z295,(R (R Z4243 u56 56) u120 120),(R (R Z7435 u31 31) u95 95),Z295⟩,⟨(R u7 Z1132 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u120 120),Z5766,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),(R (R Z6841 u28 28) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4562,(R Z7591 u28 28),(R u90 Z476 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5286,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2316 u61 61),Z6100,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,(R Z6936 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z7744 u28 28) u108 108),(R Z702 u94 94)⟩,⟨Z1754,(R Z5519 u93 93),Z1754,Z1754⟩,⟨Z2490,Z6504,Z2490,Z2490⟩,⟨Z3649,Z7063,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3994 u76 76) u93 93),(R (R Z7288 u52 52) u108 108),(R u1 Z40 1)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨Z1961,Z5666,Z1961,Z1961⟩,⟨Z2772,(R Z6772 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4359 u56 56) u120 120),(R (R Z7458 u31 31) u95 95),(R u71 Z324 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3102,(R Z6860 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R Z540 u76 76),Z4644,(R Z7627 u108 108),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2351 62),Z6240,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,Z6971,Z3443,Z3443⟩⟩,⟨⟨(R Z754 u95 95),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R (R Z7778 u31 31) u95 95) u108 108),(R Z754 u95 95)⟩,⟨(R Z1790 u43 43),(R Z5545 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2547 121),(R (R (R Z6596 u31 31) u52 52) u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,Z7096,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7332,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1050,(R Z4977 u93 93),Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R Z5703 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2843 63),(R Z6798 u68 68),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4423,Z7500,(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5230 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5850 u56 56) u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R (R Z6883 u52 52) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z609,Z4702,(R Z7674 u108 108),Z609⟩,⟨(R u1 Z1677 1),Z5456,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2390 126),(R (R Z6316 u31 31) u95 95),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,(R Z6996 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z800,(R Z4844 u76 76),(R Z7808 u108 108),Z800⟩,⟨Z1827,(R (R Z5582 u93 93) u117 117),Z1827,Z1827⟩,⟨Z2605,(R Z6704 u52 52),Z2605,Z2605⟩,⟨Z3782,(R (R (R Z7141 u31 31) u95 95) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4196,Z7370,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z4998 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5734 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2954 121),(R (R Z6816 u52 52) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4502 u56 56) u120 120),(R Z7548 u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5253,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2253,(R Z6004 u68 68),Z2253,Z2253⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨Z656,(R Z4743 u76 76),(R Z7714 u108 108),Z656⟩,⟨Z1726,Z5494,Z1726,Z1726⟩,⟨(R Z2451 u127 127),Z6428,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,Z7039,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z847 65),(R Z4866 u76 76),(R Z7842 u52 52),(R u65 Z847 65)⟩,⟨Z1873,Z5609,Z1873,Z1873⟩,⟨Z2647,(R (R Z6727 u68 68) u108 108),Z2647,Z2647⟩,⟨Z3835,(R Z7178 u28 28),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R (R Z7193 u31 31) u95 95),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R Z4881 u76 76),(R (R Z7849 u52 52) u108 108),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5614 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2658,(R Z6734 u68 68),Z2658,Z2658⟩⟩,⟨⟨Z269,Z4212,(R (R Z7393 u52 52) u108 108),Z269⟩,⟨Z1112,Z5005,Z1112,Z1112⟩,⟨Z2041,(R (R Z5740 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2959 121),(R Z6823 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4524,(R Z7564 u52 52),(R u65 Z428 65)⟩,⟨Z1377,Z5261,Z1377,Z1377⟩,⟨Z2258,Z6036,Z2258,Z2258⟩,⟨Z3341,Z6921,Z3341,Z3341⟩⟩,⟨⟨Z676,(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7732 u52 52),Z676⟩,⟨Z1739,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1739,Z1739⟩,⟨Z2461,(R (R Z6460 u31 31) u95 95),Z2461,Z2461⟩,⟨Z3614,(R Z7049 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R (R (R Z7248 u28 28) u31 31) u95 95),(R u65 Z29 65)⟩,⟨(R u20 Z919 20),Z4925,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1929,(R (R Z5650 u56 56) u120 120),Z1929,Z1929⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6757 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4319,(R Z7446 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R Z5033 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),Z5772,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),(R (R (R Z6849 u31 31) u68 68) u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4579 u56 56) u120 120),(R (R (R Z7601 u31 31) u95 95) u108 108),(R Z488 u76 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5296,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2323,Z6152,Z2323,Z2323⟩,⟨Z3390,Z6941,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z4803 u76 76),(R (R Z7752 u28 28) u52 52),(R u7 Z710 7)⟩,⟨Z1759,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1759,Z1759⟩,⟨(R Z2503 u108 108),(R (R (R Z6533 u28 28) u31 31) u95 95),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3665,Z7070,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4010 u76 76),(R (R Z7298 u31 31) u95 95),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4960,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1968,(R Z5683 u117 117),Z1968,Z1968⟩,⟨(R u62 Z2790 62),(R (R Z6783 u28 28) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4382 u93 93),(R Z7470 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5211,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2145,(R Z5828 u117 117),Z2145,Z2145⟩,⟨(R Z3119 u122 122),(R (R Z6865 u68 68) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z553,(R (R Z4663 u56 56) u120 120),(R (R Z7634 u31 31) u95 95),Z553⟩,⟨Z1651,Z5437,Z1651,Z1651⟩,⟨(R u62 Z2362 62),(R (R Z6260 u31 31) u95 95),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3452,(R Z6978 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z776,(R Z4828 u76 76),(R (R (R Z7789 u31 31) u52 52) u95 95),Z776⟩,⟨(R u107 Z1799 107),(R Z5559 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2581 u52 52),Z6636,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3752,(R Z7105 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4064,(R Z7339 u108 108),(R u20 Z158 20)⟩,⟨Z1076,Z4984,Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6804 u52 52) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R (R Z7513 u31 31) u95 95),(R u71 Z363 71)⟩,⟨(R u90 Z1322 90),Z5236,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u107 Z2228 107),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6891 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z625,(R Z4716 u117 117),(R (R Z7695 u28 28) u52 52),Z625⟩,⟨(R u65 Z1695 65),Z5466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z6336 u108 108),Z2401,Z2401⟩,⟨Z3524,(R (R (R Z7007 u31 31) u52 52) u95 95),Z3524,Z3524⟩⟩,⟨⟨Z808,(R Z4852 u76 76),(R Z7821 u52 52),Z808⟩,⟨(R Z1843 u52 52),Z5592,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2612 u122 122),(R Z6716 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3789,Z7149,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7203,(R u1 Z17 1)⟩,⟨(R u20 Z877 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1899,(R (R Z5629 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2662,(R (R (R Z6739 u31 31) u68 68) u95 95),Z2662,Z2662⟩⟩,⟨⟨Z288,Z4224,(R Z7407 u108 108),Z288⟩,⟨Z1121,(R (R Z5009 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2055 u56 56),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),(R Z6831 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R (R Z4541 u56 56) u120 120),(R (R Z7569 u31 31) u95 95),Z440⟩,⟨Z1391,(R (R Z5265 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2262,Z6056,Z2262,Z2262⟩,⟨Z3355,Z6925,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4772 u76 76),(R (R (R Z7736 u28 28) u31 31) u95 95),Z683⟩,⟨Z1744,(R Z5510 u93 93),Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6484,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3974 u76 76),(R (R (R Z7261 u31 31) u95 95) u108 108),(R u65 Z33 65)⟩,⟨Z954,Z4930,Z954,Z954⟩,⟨Z1952,Z5657,Z1952,Z1952⟩,⟨Z2725,(R Z6764 u68 68),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R Z7450 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5038 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5780 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3059 121),(R (R (R Z6853 u31 31) u68 68) u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,Z4624,(R Z7610 u52 52),Z514⟩,⟨(R u62 Z1509 62),(R (R Z5304 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3420,(R Z6955 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4809 u76 76) u117 117),(R (R Z7761 u28 28) u52 52),(R u7 Z723 7)⟩,⟨Z1763,(R Z5536 u93 93),Z1763,Z1763⟩,⟨Z2507,(R (R Z6576 u31 31) u95 95),Z2507,Z2507⟩,⟨Z3696,Z7075,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4022 u76 76),(R Z7303 u108 108),(R u65 Z70 65)⟩,⟨Z1027,(R Z4969 u93 93),Z1027,Z1027⟩,⟨Z1973,Z5691,Z1973,Z1973⟩,⟨(R u126 Z2818 126),(R (R Z6789 u68 68) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4396 u93 93),(R Z7486 u52 52),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5219 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R (R Z5835 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6872 u52 52) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z561,(R (R Z4683 u56 56) u120 120),(R (R Z7648 u28 28) u108 108),Z561⟩,⟨(R (R Z1655 u94 94) u95 95),Z5443,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u62 Z2368 62),Z6292,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,Z6985,Z3470,Z3470⟩⟩,⟨⟨Z783,(R Z4833 u76 76),(R (R (R Z7796 u31 31) u52 52) u95 95),Z783⟩,⟨Z1814,(R Z5564 u93 93),Z1814,Z1814⟩,⟨(R Z2586 u52 52),Z6652,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3760,(R Z7124 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,Z4100,(R Z7355 u28 28),Z194⟩,⟨Z1082,(R (R Z4988 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z5725,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R (R Z6808 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4464,(R (R Z7527 u28 28) u108 108),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5243 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u107 Z2235 107),(R Z5960 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6897 u108 108),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z647,(R Z4734 u76 76),(R (R (R Z7701 u31 31) u95 95) u108 108),Z647⟩,⟨(R u65 Z1704 65),(R (R Z5470 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2423 u43 43),Z6376,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3572,Z7017,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R Z4857 u76 76),(R Z7827 u108 108),(R u1 Z817 1)⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R Z2635 u52 52),(R Z6720 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,Z7155,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7216,(R u65 Z21 65)⟩,⟨Z897,(R (R Z4894 u76 76) u117 117),Z897,Z897⟩,⟨(R Z1921 u117 117),(R (R Z5635 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2694,(R (R Z6746 u52 52) u68 68),Z2694,Z2694⟩⟩,⟨⟨Z292,(R Z4240 u117 117),(R Z7421 u52 52),Z292⟩,⟨(R Z1127 u94 94),Z5015,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2067,Z5762,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6837 u52 52) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4548,(R Z7586 u52 52),(R Z466 u26 26)⟩,⟨(R u90 Z1424 90),Z5272,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2297,Z6076,Z2297,Z2297⟩,⟨Z3375,Z6932,Z3375,Z3375⟩⟩,⟨⟨Z693,(R Z4778 u76 76),(R (R (R Z7740 u28 28) u31 31) u95 95),Z693⟩,⟨Z1751,(R Z5515 u93 93),Z1751,Z1751⟩,⟨Z2484,(R Z6496 u28 28),Z2484,Z2484⟩,⟨Z3644,Z7060,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u76 76),(R Z7274 u108 108),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4934 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,Z5661,Z1956,Z1956⟩,⟨(R Z2741 u61 61),(R (R Z6769 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4348,(R (R Z7455 u31 31) u95 95),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5044 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5817,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6857 u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4639 u56 56) u120 120),(R Z7621 u52 52),(R u107 Z532 107)⟩,⟨(R u62 Z1520 62),(R Z5419 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2346,Z6216,Z2346,Z2346⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4816 u76 76) u93 93),(R (R Z7771 u31 31) u95 95),(R u71 Z742 71)⟩,⟨Z1771,(R Z5540 u93 93),Z1771,Z1771⟩,⟨(R u121 Z2535 121),(R (R Z6584 u31 31) u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,Z7081,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4035 u76 76) u117 117),Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4974 u93 93),Z1046,Z1046⟩,⟨Z1977,(R (R Z5699 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2837,(R Z6795 u68 68),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7496,(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R Z5227 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2171,(R Z5843 u117 117),Z2171,Z2171⟩,⟨(R u62 Z3193 62),(R (R (R Z6879 u52 52) u68 68) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z602,(R (R Z4698 u56 56) u120 120),(R (R Z7657 u31 31) u95 95),Z602⟩,⟨(R u1 Z1663 1),(R (R Z5451 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z6308,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,(R (R (R Z6992 u28 28) u31 31) u95 95),Z3501,Z3501⟩⟩,⟨⟨Z794,(R Z4841 u76 76),(R Z7801 u52 52),Z794⟩,⟨Z1822,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1822,Z1822⟩,⟨Z2596,Z6672,Z2596,Z2596⟩,⟨Z3776,(R (R Z7137 u31 31) u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4112 u56 56) u120 120),(R (R Z7364 u31 31) u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,Z4994,Z1100,Z1100⟩,⟨(R u71 Z2018 71),Z5730,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6813 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4488,(R (R (R Z7535 u31 31) u95 95) u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5248,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z5992 u28 28) u68 68),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6905,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z652,(R Z4739 u76 76),(R Z7708 u108 108),Z652⟩,⟨Z1720,Z5489,Z1720,Z1720⟩,⟨(R u107 Z2434 107),(R (R Z6416 u31 31) u95 95),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3579,(R (R Z7032 u52 52) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),(R Z4863 u76 76),(R (R Z7838 u52 52) u108 108),(R u65 Z840 65)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5604 u117 117),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2643,(R Z6724 u68 68),Z2643,Z2643⟩,⟨Z3825,(R Z7172 u52 52),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,Z7227,(R u65 Z25 65)⟩,⟨Z909,(R (R (R Z4901 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨Z1925,(R Z5643 u117 117),Z1925,Z1925⟩,⟨(R Z2713 u120 120),(R Z6753 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z296,(R (R Z4244 u56 56) u120 120),(R Z7440 u108 108),Z296⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2078,Z5768,Z2078,Z2078⟩,⟨(R u57 Z3022 57),(R (R Z6843 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4564,(R (R Z7593 u28 28) u108 108),(R u90 Z483 90)⟩,⟨Z1455,(R (R Z5289 u56 56) u120 120),Z1455,Z1455⟩,⟨(R Z2318 u61 61),Z6104,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,(R (R Z6937 u31 31) u95 95),Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),(R Z4782 u76 76),(R (R Z7746 u28 28) u52 52),(R Z703 u94 94)⟩,⟨Z1755,(R Z5522 u93 93),Z1755,Z1755⟩,⟨Z2495,Z6508,Z2495,Z2495⟩,⟨Z3651,(R Z7064 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3996 u76 76) u93 93),Z7293,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),Z4955,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1962,(R Z5668 u117 117),Z1962,Z1962⟩,⟨(R u62 Z2777 62),(R Z6773 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4360 u56 56) u120 120),(R (R (R Z7459 u31 31) u52 52) u95 95),(R u71 Z325 71)⟩,⟨Z1210,(R Z5052 u117 117),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3104,(R (R Z6861 u52 52) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z547,Z4652,(R (R Z7628 u52 52) u108 108),Z547⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5431,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u62 Z2354 62),Z6244,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z758,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R (R (R Z7780 u31 31) u52 52) u95 95),Z758⟩,⟨(R Z1791 u43 43),(R Z5546 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2548 121),(R (R Z6600 u31 31) u95 95),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R (R Z7098 u31 31) u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7333 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z4979,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),(R Z6799 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4428,(R (R Z7503 u31 31) u95 95),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5231 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5854 u56 56) u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z615,Z4704,(R (R Z7683 u52 52) u108 108),Z615⟩,⟨(R u1 Z1678 1),Z5457,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2391 126),Z6320,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3515,(R (R Z6997 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z804,(R (R Z4845 u76 76) u117 117),(R Z7810 u52 52),Z804⟩,⟨Z1829,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1829,Z1829⟩,⟨(R Z2607 u122 122),Z6708,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3783,(R (R (R Z7143 u31 31) u52 52) u95 95),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4199 u93 93),Z7371,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z4999 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5735 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z6817 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4503 u56 56) u120 120),(R Z7557 u108 108),(R u65 Z421 65)⟩,⟨Z1369,(R Z5254 u117 117),Z1369,Z1369⟩,⟨Z2254,(R Z6012 u68 68),Z2254,Z2254⟩,⟨Z3328,(R Z6913 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4744 u76 76),Z7715,Z657⟩,⟨Z1728,(R Z5495 u117 117),Z1728,Z1728⟩,⟨Z2454,Z6432,Z2454,Z2454⟩,⟨Z3594,Z7040,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z849 65),(R Z4876 u76 76),(R Z7843 u108 108),(R u65 Z849 65)⟩,⟨Z1876,Z5610,Z1876,Z1876⟩,⟨Z2649,(R (R Z6729 u52 52) u68 68),Z2649,Z2649⟩,⟨Z3854,(R (R Z7179 u31 31) u95 95),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R Z7198 u108 108),(R u1 Z12 1)⟩,⟨Z859,(R Z4883 u76 76),(R (R Z7851 u52 52) u108 108),Z859⟩,⟨Z1895,Z5625,Z1895,Z1895⟩,⟨Z2659,(R Z6735 u68 68),Z2659,Z2659⟩⟩,⟨⟨Z270,Z4215,(R Z7397 u52 52),Z270⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z2052,Z5741,Z2052,Z2052⟩,⟨(R u121 Z2960 121),(R (R Z6827 u52 52) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4528,(R Z7566 u52 52),(R u65 Z430 65)⟩,⟨(R Z1388 u95 95),Z5262,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2259,Z6044,Z2259,Z2259⟩,⟨Z3351,(R Z6922 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z678,(R Z4749 u76 76),(R (R (R Z7733 u28 28) u31 31) u95 95),Z678⟩,⟨Z1740,(R Z5504 u117 117),Z1740,Z1740⟩,⟨Z2463,Z6468,Z2463,Z2463⟩,⟨Z3615,(R Z7051 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z7253 u28 28) u108 108),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),Z4926,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6759 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4328,(R Z7447 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z5776 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z6850 u31 31) u68 68) u95 95),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,(R (R Z4580 u56 56) u120 120),(R (R (R Z7603 u31 31) u52 52) u95 95),Z493⟩,⟨(R Z1472 u61 61),(R Z5299 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2325,Z6168,Z2325,Z2325⟩,⟨Z3412,(R Z6942 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R Z4805 u76 76),(R Z7754 u28 28),(R u7 Z714 7)⟩,⟨Z1760,(R Z5530 u93 93),Z1760,Z1760⟩,⟨Z2504,(R (R (R Z6536 u28 28) u31 31) u95 95),Z2504,Z2504⟩,⟨Z3670,(R Z7072 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u76 76),Z7299,(R u65 Z67 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4963 u56 56) u120 120),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1969,(R (R Z5684 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u62 Z2792 62),(R (R (R Z6784 u31 31) u68 68) u95 95),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4384 u93 93),(R Z7479 u108 108),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5212,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2147,(R (R Z5829 u56 56) u120 120),Z2147,Z2147⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6866 u68 68),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z555,Z4666,(R Z7639 u108 108),Z555⟩,⟨Z1652,Z5438,Z1652,Z1652⟩,⟨(R u62 Z2364 62),Z6264,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3454,(R Z6980 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z777,(R Z4830 u76 76),(R (R (R Z7791 u31 31) u95 95) u108 108),Z777⟩,⟨(R u107 Z1802 107),(R Z5560 u93 93),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2582 u52 52),(R Z6640 u108 108),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3756,Z7107,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4068 u93 93),(R (R Z7344 u31 31) u95 95),(R u20 Z160 20)⟩,⟨Z1077,Z4985,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5713 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6805 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4456 u117 117),(R Z7518 u108 108),(R u71 Z364 71)⟩,⟨(R u90 Z1328 90),Z5237,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u107 Z2230 107),(R (R Z5866 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 Z3228 63),(R (R Z6892 u31 31) u95 95),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z629,(R (R Z4722 u56 56) u120 120),(R (R Z7697 u31 31) u95 95),Z629⟩,⟨(R u65 Z1698 65),Z5467,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2404 63),Z6348,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3525,Z7009,Z3525,Z3525⟩⟩,⟨⟨(R Z809 u76 76),(R Z4853 u76 76),(R Z7823 u108 108),(R Z809 u76 76)⟩,⟨Z1845,(R Z5594 u117 117),Z1845,Z1845⟩,⟨Z2613,(R Z6717 u68 68),Z2613,Z2613⟩,⟨Z3791,(R Z7150 u52 52),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7204,(R u1 Z18 1)⟩,⟨(R u20 Z880 20),(R Z4887 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1902,Z5632,Z1902,Z1902⟩,⟨Z2663,(R Z6741 u68 68),Z2663,Z2663⟩⟩,⟨⟨Z289,Z4227,(R Z7409 u52 52),Z289⟩,⟨(R Z1123 u94 94),Z5010,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2057,(R Z5748 u117 117),Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6832 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z453,(R (R Z4542 u56 56) u120 120),(R Z7578 u28 28),Z453⟩,⟨(R Z1392 u95 95),Z5266,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2267 u43 43),Z6060,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨Z687,(R Z4773 u76 76),(R (R (R (R Z7737 u28 28) u31 31) u95 95) u108 108),Z687⟩,⟨Z1746,(R Z5511 u93 93),Z1746,Z1746⟩,⟨(R Z2477 u64 64),(R Z6488 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3619,Z7056,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),(R (R (R Z7263 u31 31) u52 52) u95 95),(R u65 Z34 65)⟩,⟨Z958,Z4931,Z958,Z958⟩,⟨Z1953,Z5658,Z1953,Z1953⟩,⟨Z2726,(R Z6765 u68 68),Z2726,Z2726⟩⟩,⟨⟨(R u7 Z317 7),Z4340,(R (R Z7451 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R (R (R Z6854 u31 31) u52 52) u68 68) u95 95),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4628,Z7613,(R Z515 u43 43)⟩,⟨(R u62 Z1510 62),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨Z3422,(R Z6957 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u71 Z733 71)⟩,⟨Z1764,(R Z5537 u93 93),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R (R Z6577 u31 31) u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z7077,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4024 u76 76),Z7308,(R u65 Z71 65)⟩,⟨Z1032,(R Z4971 u93 93),Z1032,Z1032⟩,⟨Z1974,(R (R Z5695 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6791 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z334,(R Z4402 u93 93),(R Z7488 u52 52),Z334⟩,⟨(R u57 Z1250 57),(R Z5223 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2160,Z5838,Z2160,Z2160⟩,⟨(R u62 Z3189 62),(R (R Z6874 u68 68) u108 108),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z564,(R (R Z4684 u56 56) u120 120),(R (R Z7650 u28 28) u52 52),Z564⟩,⟨(R (R Z1656 u94 94) u95 95),Z5447,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u126 Z2377 126),Z6296,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩,⟨⟨Z784,(R (R Z4834 u76 76) u117 117),Z7798,Z784⟩,⟨Z1818,(R Z5566 u93 93),Z1818,Z1818⟩,⟨Z2589,Z6656,Z2589,Z2589⟩,⟨Z3762,(R Z7126 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u117 117),(R Z7356 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,Z4989,Z1086,Z1086⟩,⟨(R u71 Z2012 71),Z5726,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z6809 u31 31) u68 68) u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,Z4471,(R (R Z7529 u28 28) u52 52),Z387⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5244 u56 56) u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5964 u68 68),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3302 126),Z6900,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4736 u76 76),(R (R Z7702 u31 31) u95 95),(R Z649 u93 93)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R u107 Z2428 107),Z6380,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3574,(R Z7018 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z819 1),(R Z4860 u76 76),(R (R Z7828 u52 52) u108 108),(R u1 Z819 1)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5600,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2637 u52 52),(R (R Z6721 u28 28) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,(R Z7163 u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R (R Z7218 u31 31) u95 95),(R u65 Z22 65)⟩,⟨(R u90 Z899 90),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1922 u117 117),Z5636,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2695,(R Z6749 u68 68),Z2695,Z2695⟩⟩,⟨⟨Z293,(R (R Z4241 u56 56) u120 120),Z7422,Z293⟩,⟨(R Z1128 u94 94),Z5016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,(R Z5764 u117 117),Z2071,Z2071⟩,⟨Z3018,(R (R (R (R Z6839 u28 28) u31 31) u68 68) u95 95),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z472 90),Z4558,Z7587,(R u90 Z472 90)⟩,⟨Z1427,(R (R Z5274 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2308,Z6080,Z2308,Z2308⟩,⟨Z3376,Z6933,Z3376,Z3376⟩⟩,⟨⟨(R Z699 u94 94),(R Z4779 u76 76),(R Z7742 u28 28),(R Z699 u94 94)⟩,⟨Z1752,(R (R Z5517 u93 93) u117 117),Z1752,Z1752⟩,⟨Z2488,(R (R Z6497 u31 31) u95 95),Z2488,Z2488⟩,⟨Z3645,Z7061,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3991 u76 76),Z7275,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4935,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5664,Z1957,Z1957⟩,⟨(R Z2744 u61 61),(R (R (R Z6770 u31 31) u68 68) u95 95),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4356 u117 117),(R (R Z7456 u31 31) u95 95),(R u71 Z321 71)⟩,⟨(R u20 Z1187 20),(R Z5047 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6858 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4640 u56 56) u120 120),(R Z7623 u108 108),(R u107 Z535 107)⟩,⟨Z1606,(R Z5423 u93 93),Z1606,Z1606⟩,⟨Z2347,(R Z6220 u108 108),Z2347,Z2347⟩,⟨Z3430,(R Z6967 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4819 u76 76) u93 93),(R (R (R Z7772 u31 31) u95 95) u108 108),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z5543 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2541 121),(R (R (R Z6588 u31 31) u95 95) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3726,Z7090,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4036 u76 76) u117 117),Z7324,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R Z4975 u93 93) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2839 63),(R (R Z6796 u28 28) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7497 u108 108),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5228 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2180,(R (R Z5844 u56 56) u120 120),Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z6880 u68 68) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4699 u56 56) u120 120),(R Z7663 u108 108),Z605⟩,⟨(R u1 Z1666 1),Z5452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),(R Z6312 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z798,(R Z4842 u76 76),(R Z7804 u108 108),Z798⟩,⟨Z1823,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1823,Z1823⟩,⟨Z2598,Z6680,Z2598,Z2598⟩,⟨Z3778,(R (R Z7139 u31 31) u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R (R Z7365 u31 31) u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1101,Z4995,Z1101,Z1101⟩,⟨(R u71 Z2019 71),Z5732,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R (R Z6814 u68 68) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4500 u117 117),(R (R (R Z7537 u31 31) u52 52) u95 95),(R u1 Z405 1)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5250,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R (R Z5993 u31 31) u68 68) u95 95),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3319,Z6906,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4740 u76 76),(R Z7710 u52 52),Z653⟩,⟨Z1723,(R Z5490 u117 117),Z1723,Z1723⟩,⟨(R u107 Z2438 107),Z6420,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,(R Z7033 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4864 u76 76) u117 117),(R Z7839 u108 108),(R u65 Z843 65)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5605 u56 56) u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2645,(R Z6725 u68 68),Z2645,Z2645⟩,⟨Z3830,Z7173,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R (R Z7239 u31 31) u95 95),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),Z4922,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1926,(R (R Z5644 u56 56) u120 120),Z1926,Z1926⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6754 u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z297,Z4248,(R Z7442 u52 52),Z297⟩,⟨(R u7 Z1139 7),Z5029,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z5769,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z484,Z4568,(R (R Z7595 u28 28) u52 52),Z484⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨(R Z2319 u61 61),Z6112,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u94 94),(R Z4800 u76 76),(R Z7747 u28 28),(R Z704 u94 94)⟩,⟨Z1756,(R Z5524 u93 93),Z1756,Z1756⟩,⟨Z2500,Z6512,Z2500,Z2500⟩,⟨Z3658,Z7067,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3999 u76 76),Z7294,(R u1 Z42 1)⟩,⟨(R u20 Z973 20),Z4956,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1963,(R (R Z5669 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u62 Z2780 62),(R Z6779 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R (R Z7460 u31 31) u95 95),(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5054 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2136,(R Z5824 u117 117),Z2136,Z2136⟩,⟨Z3106,(R Z6862 u68 68),Z3106,Z3106⟩⟩,⟨⟨Z548,Z4654,(R Z7630 u52 52),Z548⟩,⟨(R (R Z1632 u28 28) u64 64),Z5432,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),Z6245,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,(R (R Z6973 u31 31) u95 95),Z3446,Z3446⟩⟩,⟨⟨Z770,(R (R Z4824 u76 76) u93 93),(R (R (R Z7783 u31 31) u95 95) u108 108),Z770⟩,⟨(R u107 Z1793 107),(R (R Z5547 u93 93) u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2556 u117 117),Z6604,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3735,Z7102,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u76 76),(R (R Z7334 u31 31) u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4980,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6801 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4431,(R Z7508 u108 108),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2187 u122 122),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3201 126),Z6887,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z618,(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7685 u52 52),Z618⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z6324,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R (R Z7003 u31 31) u95 95),Z3517,Z3517⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z7812 u108 108),(R Z805 u76 76)⟩,⟨Z1831,Z5587,Z1831,Z1831⟩,⟨(R Z2608 u122 122),(R Z6712 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3784,Z7145,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z247,Z4203,(R Z7375 u52 52),Z247⟩,⟨Z1106,Z5000,Z1106,Z1106⟩,⟨Z2024,Z5736,Z2024,Z2024⟩,⟨(R u121 Z2956 121),(R Z6818 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4504 u56 56) u120 120),(R Z7559 u52 52),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5255 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2255,(R (R Z6016 u68 68) u108 108),Z2255,Z2255⟩,⟨Z3333,Z6918,Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4745 u76 76),(R Z7723 u108 108),Z663⟩,⟨Z1729,(R (R Z5496 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2455,(R Z6436 u108 108),Z2455,Z2455⟩,⟨Z3595,(R Z7043 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z851 65),(R Z4877 u76 76),(R (R Z7844 u52 52) u108 108),(R u65 Z851 65)⟩,⟨Z1879,Z5611,Z1879,Z1879⟩,⟨Z2651,(R Z6731 u68 68),Z2651,Z2651⟩,⟨Z3858,Z7188,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35454 ok35454)
