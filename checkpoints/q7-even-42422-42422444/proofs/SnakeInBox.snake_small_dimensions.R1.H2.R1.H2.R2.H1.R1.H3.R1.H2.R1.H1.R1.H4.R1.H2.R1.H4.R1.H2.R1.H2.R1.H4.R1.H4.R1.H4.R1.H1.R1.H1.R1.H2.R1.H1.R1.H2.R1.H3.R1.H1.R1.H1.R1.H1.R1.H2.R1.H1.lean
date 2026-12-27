import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 7674755346455666966554) (lf 57349)) (node (lf 12013838499) (lf 7896161312436369653788) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 8486466160781729382484) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 738665112659066888) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576454) (lf 1138746) (lf 104464611065892) (lf 109960827576454)) (node (lf 59926403964941) (lf 7896161321232462676012) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 137997836943368) (lf 14430150867) (lf 14430150867)) (node (lf 136356019618006) (lf 104463000043532) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 10805715085) (lf 918820090991050776) (lf 972881984525893674) (lf 10805715085)) (node (lf 1414163272303001626) (lf 1035953265466703926) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1117012018962530504) (lf 1130496975964553252) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178773) (lf 909804097522712588) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 1053962166686400536) (lf 999917877283504216) (lf 120407060603027)) (node (lf 125908377182403) (lf 8412679173491640680512) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 138002668781648) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 118754235842580) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 9059893259) (lf 7453277327278972731424) (lf 1138823)) (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114897932) (lf 119861129461846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411994799) (lf 855780695350837256) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000833945388945089052676) (lf 1035937874786959432) (lf 7969786164642314584102) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1130534357749841932) (lf 119311307530437) (lf 119311307530437)) (node (lf 958573) (lf 6272586616372495335436) (lf 958573) (lf 958573))) (node (node (lf 14161207443) (lf 105557411676184) (lf 882802290967740464) (lf 14161207443)) (node (lf 1581121) (lf 1026930672914726970) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 999890384593862694) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 84667093172244) (lf 3326235) (lf 3326235))) (node (node (lf 88521223397517) (lf 7895981168451274506268) (lf 999917870841004102) (lf 88521223397517)) (node (lf 8412670172896167501956) (lf 7896125307828606435400) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369781412) (lf 693629111150739464) (lf 15369781412) (lf 15369781412)) (node (lf 3424597) (lf 7969741119849947774998) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 85771235541020) (lf 7453367399271520305184) (lf 1409392645)) (node (lf 7046750245) (lf 1116987273641377836) (lf 7046750245) (lf 7046750245)) (node (lf 1695823) (lf 136354072559706) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 909831587460890632) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1026938371845161046) (lf 936853187238428710) (lf 253969)) (node (lf 1450033) (lf 12885426230) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 1130511268676403222) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105537) (lf 855774098549407756) (lf 2105537) (lf 2105537))) (node (node (lf 84022336846697872777953286) (lf 136347495383064) (lf 130854635896942) (lf 84022336846697872777953286)) (node (lf 1153027620231119008) (lf 1026940568519524410) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832853149) (lf 138000521019440) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 792724797103849492) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 864776894657544220) (lf 10805829787) (lf 10805829787)) (node (lf 48933166964745) (lf 128656283091016) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255434215590) (lf 828744803935240200) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 104463671820310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 11543085067) (lf 7969741127546529169444) (lf 319495)) (node (lf 58827831861283) (lf 7527172396562072010796) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 137997836255240) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 7674755336560062316552) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 15704580202) (lf 909818391173873702) (lf 1433759)) (node (lf 1466515) (lf 1026937269984591926) (lf 1466515) (lf 1466515)) (node (lf 66526426882121) (lf 1130514567479771162) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1026932871938015256) (lf 107764890779716) (lf 48929945329673)) (node (lf 1613893) (lf 8486403099391829803072) (lf 1613893) (lf 1613893)) (node (lf 122610177982622) (lf 118760007442520) (lf 122610177982622) (lf 122610177982622)) (node (lf 3350935) (lf 12751536148) (lf 3350935) (lf 3350935))) (node (node (lf 10625473221738958618640) (lf 8633941003393546321948) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311039013001) (lf 9150548943038434689100) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030076604459) (lf 828750301493461000) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 7453205266386399789082) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 972862188887408666) (lf 548869)) (node (lf 15235080355) (lf 8486457122796149047324) (lf 15235080355) (lf 15235080355)) (node (lf 8634004080183119200394) (lf 8412697198885266473044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 747672309632122888) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 900825487650652224) (lf 90166933372964) (lf 221195)) (node (lf 90673421238059478307651596) (lf 8486457131592242069548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 1130491476795719692) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264583256) (lf 936825693675880460) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 1026906483658555416) (lf 93465468256298) (lf 11879456905)) (node (lf 4362575931) (lf 1117021358502264886) (lf 4362575931) (lf 4362575931)) (node (lf 52233044189211) (lf 1130514568150859812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326229) (lf 720658405899026452) (lf 3326229) (lf 3326229))) (node (node (lf 981871590655615114) (lf 15704342552) (lf 936856480001867844) (lf 981871590655615114)) (node (lf 125908377215173) (lf 8412697187890150195264) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430972003) (lf 5534653800828964536328) (lf 59930430972003) (lf 59930430972003)) (node (lf 3195211) (lf 6125039690877872898070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 9060139032) (lf 101165807747104) (lf 1204363)) (node (lf 6912532515) (lf 8634103132980131954716) (lf 6912532515) (lf 6912532515)) (node (lf 121509793849541) (lf 9150566962934502342742) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 8191147077034557440008) (lf 16040730801) (lf 16040730801))) (node (node (lf 95118293082253) (lf 13690830859) (lf 104465954029606) (lf 95118293082253)) (node (lf 7449468971) (lf 8634103141776224976940) (lf 7449468971) (lf 7449468971)) (node (lf 120960776315090) (lf 137999849668628) (lf 120960776315090) (lf 120960776315090)) (node (lf 1711431637323710524) (lf 693631313126834188) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 46730922074131) (lf 119852807667736) (lf 7969903263730184568880) (lf 46730922074131)) (node (lf 1441187618913386528) (lf 13690830906) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 9224371956933029609626) (lf 1130500274902138922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 747685501624123412) (lf 3211553) (lf 3211553))) (node (node (lf 87971467575436) (lf 8486276978811053899804) (lf 130849266532422) (lf 87971467575436)) (node (lf 98531217821732469624815622) (lf 8633995070778330677320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 101164196724744) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 7453277321781414592534) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 10469212171) (lf 87967910117408) (lf 4630683653)) (node (lf 3288637449) (lf 981879282807029804) (lf 3288637449) (lf 3288637449)) (node (lf 7449747535) (lf 8634112174264247173210) (lf 7449747535) (lf 7449747535)) (node (lf 13651122103079349665842) (lf 104462732296200) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 1071961176059789350) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 13422362678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 135804250415255) (lf 137998776467478) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 6494001588452941152268) (lf 3219847) (lf 3219847))) (node (node (lf 86871553228934) (lf 981890277923356696) (lf 111063023042630) (lf 86871553228934)) (node (lf 4765294659) (lf 15301640250) (lf 4765294659) (lf 4765294659)) (node (lf 995415378645057692) (lf 138000521297968) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3309873) (lf 972868784883023892) (lf 3309873) (lf 3309873))) (node (node (lf 10671579287) (lf 981870486714007580) (lf 10671579287) (lf 10671579287)) (node (lf 44535120437257) (lf 9150611991234194735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 7453160220494521352200) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457381) (lf 936831191234428950) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1116987274916986924) (lf 7453250307880231714852) (lf 1368199)) (node (lf 129204227498147) (lf 8412616112101741101100) (lf 129204227498147) (lf 129204227498147)) (node (lf 1513254010252525584) (lf 1130493675550572552) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 991351) (lf 936823496263729160) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 16644104312) (lf 972868785957175334) (lf 1187857)) (node (lf 1458340) (lf 14362001462) (lf 1458340) (lf 1458340)) (node (lf 48933972287513) (lf 1130493677161185312) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 14227767320) (lf 999906882167226436) (lf 1269787)) (node (lf 55530505183301) (lf 8043699256020504772672) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 138001863196740) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 107759119400980) (lf 3473729) (lf 3473729))) (node (node (lf 864779649745649808) (lf 7896107269240841109532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 118761216090248) (lf 8634058123372137234508) (lf 118761216090248) (lf 118761216090248)) (node (lf 13355929156955920744490) (lf 7453205256490795139080) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 855775199000576026) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 855775199403229216) (lf 286739)) (node (lf 6778363941) (lf 8412679153700431380508) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 125358553464916) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 8191102041038283653128) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269899) (lf 918844284475113544) (lf 972867686445547556) (lf 1269899)) (node (lf 97318390292621) (lf 117659287601196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1130500272888872972) (lf 14698569875) (lf 14698569875)) (node (lf 141303956054201) (lf 1071933684510261260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027202705) (lf 94561892663320) (lf 909828291610361904) (lf 14027202705)) (node (lf 4362575901) (lf 981890277923356730) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625000986) (lf 1130496976098770982) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3277079) (lf 104463671148564) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1117018059967332376) (lf 7969930296323065118788) (lf 18143888236565)) (node (lf 117111747289221) (lf 125357211287616) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162274341) (lf 6493884492663606050824) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457357) (lf 7969714098252183502870) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 1105944) (lf 101165808025632) (lf 1597587)) (node (lf 127005338427555) (lf 94561892745260) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 136353804124246) (lf 114912724033677) (lf 114912724033677)) (node (lf 15973613744) (lf 101164197134344) (lf 15973613744) (lf 15973613744))) (node (node (lf 112710479093893) (lf 14228185172) (lf 936849888703545382) (lf 112710479093893)) (node (lf 12819243183) (lf 109955995090998) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 138004682096660) (lf 1761367) (lf 1761367)) (node (lf 17181917404) (lf 6272613637970259607564) (lf 17181917404) (lf 17181917404))) (node (node (lf 83418980732527781374738436) (lf 136347495350296) (lf 972874283515314224) (lf 83418980732527781374738436)) (node (lf 106115691323553) (lf 14227767354) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869909) (lf 138000118366250) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 104464342319124) (lf 3260711) (lf 3260711))) (node (node (lf 120957017759884) (lf 864776894657511452) (lf 999917871512141912) (lf 120957017759884)) (node (lf 44535120453701) (lf 8412670170690432434248) (lf 44535120453701) (lf 44535120453701)) (node (lf 65427854647335) (lf 909801896485748744) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227993) (lf 936849887629803542) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 1035913685531148316) (lf 8191327234213792120864) (lf 13221568645)) (node (lf 1333122667527847972) (lf 1053936877918699564) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6375989319) (lf 128658296356966) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 7674728314962298044424) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1117012563684425818) (lf 882796793409601574) (lf 1433745)) (node (lf 11879686289) (lf 954875276826345526) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571222) (lf 1130494776270176282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 1053947873035026456) (lf 130854232637510) (lf 18143619768341)) (node (lf 5570650179) (lf 1035953265466703930) (lf 5570650179) (lf 5570650179)) (node (lf 6376087631) (lf 138002266783818) (lf 6376087631) (lf 6376087631)) (node (lf 3473719) (lf 909823886718533652) (lf 3473719) (lf 3473719))) (node (node (lf 14966579351) (lf 1053928081825677340) (lf 14966579351) (lf 14966579351)) (node (lf 57730333810761) (lf 8043735291414593568844) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 675614717875765256) (lf 7047274569) (lf 7047274569)) (node (lf 3408231) (lf 972859989864153110) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1677860873) (lf 1138742) (lf 855780697229885476) (lf 1677860873)) (node (lf 1053936882281627786) (lf 7822338316140471222316) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432137) (lf 138001058430984) (lf 14027432137) (lf 14027432137)) (node (lf 974951) (lf 1071931485487693832) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 1035953267949748324) (lf 855780697632538666) (lf 5435957261)) (node (lf 1396180759362289686) (lf 14630469686) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 103972048106303450790821912) (lf 138001058627616) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293453) (lf 104463000731660) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1117009263874179096) (lf 118760007204934) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 8633995066380284166208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 138002668585030) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 6979895316) (lf 3178821) (lf 3178821))) (node (node (lf 105563922088080) (lf 8633977032190565351452) (lf 105563922088080) (lf 105563922088080)) (node (lf 99739700883462732043010058) (lf 128656551526476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 720650714149552136) (lf 131407411765419) (lf 131407411765419)) (node (lf 3252619) (lf 7453277323980437848090) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 8191102054232423186464) (lf 1138821)) (node (lf 11611185285) (lf 8486484144393913319452) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 8486529211176512684116) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 7453250292487068925960) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 13422878792) (lf 828759099599880230) (lf 42333143965709)) (node (lf 96768634470540) (lf 8412697176895033917484) (lf 96768634470540) (lf 96768634470540)) (node (lf 102762974726248130400632852) (lf 137998105100300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708208312) (lf 7453160222693544607756) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1812127763) (lf 981879282806915096) (lf 972881984928546864) (lf 1812127763)) (node (lf 12886466718) (lf 918844280247222330) (lf 12886466718) (lf 12886466718)) (node (lf 121510733439179) (lf 138001461329958) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 747682203089190932) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 7084324429206577840156) (lf 1071964470836527172) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 8486529200181396406336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 7453115184498247565320) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260753) (lf 828753600967917590) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 125353654517784) (lf 972881983854805024) (lf 872488965)) (node (lf 126455515504774) (lf 981879282806997036) (lf 126455515504774) (lf 126455515504774)) (node (lf 936861435992506508) (lf 9150639020528540401750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958547) (lf 999900281473581064) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 981902375839809622) (lf 1071957877524906022) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 136347495383094) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 1130496975025029142) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636552798) (lf 720652910891106316) (lf 25636552798) (lf 25636552798))) (node (node (lf 30238650343447) (lf 116553870163992) (lf 114361961480272) (lf 30238650343447)) (node (lf 141300197695665) (lf 14362001466) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820701) (lf 138000118644778) (lf 6241820701) (lf 6241820701)) (node (lf 3162411) (lf 972865486348091412) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 981870486713974812) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 8634040106774604464200) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941351) (lf 74773770174472) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 104463671541782) (lf 3490139) (lf 3490139)))) (node (node (node (lf 882795696314450053) (lf 94561624227851) (lf 6494001601647080685604) (lf 882795696314450053)) (node (lf 32438613270563) (lf 105564659515436) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966989007) (lf 9150621013826612281444) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 936823494653034504) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 15301959780) (lf 91266445000742) (lf 1695883)) (node (lf 3959873587) (lf 1035940071326974006) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 138001058578458) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233367) (lf 1035937872303685656) (lf 999913478834339920) (lf 48930482233367)) (node (lf 15235326147) (lf 7527172407557188288576) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099727) (lf 138001864179780) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440955) (lf 111063023042580) (lf 3440955) (lf 3440955))) (node (node (lf 35736342749213) (lf 7822284264148849655836) (lf 35736342749213) (lf 35736342749213)) (node (lf 99135754527527676485861384) (lf 8634031101774372962380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032777) (lf 7453178234893030866952) (lf 8121032777) (lf 8121032777)) (node (lf 3359083) (lf 6272613645666841002010) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79174032212100) (lf 126453166161974) (lf 104465954013220) (lf 79174032212100)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1130514566271811592) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 738667307118788620) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 774704900767711256) (lf 909828291207708714) (lf 3288604689)) (node (lf 16644571321) (lf 15301640246) (lf 16644571321) (lf 16644571321)) (node (lf 136903762026697) (lf 1130517866417356832) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 76972793839628) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 1053959967663112216) (lf 936859785918808138) (lf 85232590831888008332066826)) (node (lf 117111478853827) (lf 8412670166292385923136) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 999910175803162698) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 111057654333460) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 8412634117704157593628) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 855774098280972296) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3449251) (lf 104463940255770) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8191264180520473935898) (lf 90117)) (node (lf 15235063971) (lf 8043735265026314502172) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 8634040113371674230868) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315693645) (lf 6494001586253917896712) (lf 7315693645) (lf 7315693645))) (node (node (lf 109960827576452) (lf 126453166161978) (lf 909831589339938852) (lf 109960827576452)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130534357481406472) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 882782497342128140) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 954848888546885656) (lf 104465013997610) (lf 11879456909)) (node (lf 1414163272302936090) (lf 1053967664244621366) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136354006221000) (lf 1130500274499485732) (lf 136354006221000) (lf 136354006221000)) (node (lf 3195157) (lf 8781559983183671934988) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 1117012562409111576) (lf 118760007336024) (lf 120407194820755)) (node (lf 117111747322053) (lf 8634040102376557953088) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 138003608305758) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 122052770775060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 85770966892555) (lf 792721502327144480) (lf 1204359)) (node (lf 1368103) (lf 128653330300956) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 8412697199984778100822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1076488969238724782) (lf 792708305905909768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 8191147093527231856678) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 128654404042796) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 137999044263956) (lf 121510330785989) (lf 121510330785989)) (node (lf 893021) (lf 828747003226963980) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 109955995058200) (lf 909823886718713904) (lf 12013756563)) (node (lf 175926223011888) (lf 1053952271081603130) (lf 175926223011888) (lf 175926223011888)) (node (lf 120410684874907) (lf 1130525563401519142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 909811792090447892) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682651) (lf 8043555121041219354652) (lf 118754235842630) (lf 121506840682651)) (node (lf 56630687899719) (lf 8043699260418551283784) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909249589412) (lf 720650709317615624) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473749) (lf 8191102048734865047574) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 900805696709787676) (lf 7674728328156437577760) (lf 2483134469)) (node (lf 3288653833) (lf 900814488306401324) (lf 3288653833) (lf 3288653833)) (node (lf 5436465227) (lf 8486529214475047567450) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 936853185225162760) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 1035945571099918422) (lf 972881984257458214) (lf 385041)) (node (lf 4362477615) (lf 1026926274868150326) (lf 4362477615) (lf 4362477615)) (node (lf 122610110882003) (lf 1130514567211335702) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 7453223273088327909388) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 900825483422728216) (lf 107764488126532) (lf 84023517438318590189256710)) (node (lf 1153027620231053472) (lf 1035947767908483130) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832804045) (lf 1130514568956166192) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 101166210138132) (lf 3326251) (lf 3326251))) (node (node (lf 10805829783) (lf 900805692213379100) (lf 10805829783) (lf 10805829783)) (node (lf 57729259986953) (lf 136352864600136) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255904018598) (lf 855766401699463176) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375461) (lf 7674728322658879438870) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 11543863340) (lf 8191102056431446442020) (lf 581639)) (node (lf 90067113590792198824411146) (lf 7822320301741961707564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1130485978969063432) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 7969903241739952013320) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 15704342539) (lf 8781559997477323096102) (lf 1695903)) (node (lf 12416606373) (lf 1035944469373550646) (lf 12416606373) (lf 12416606373)) (node (lf 48934106505241) (lf 1130517866014703642) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 792710507210866700) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 1035940071326973976) (lf 909834889619652676) (lf 48930482233353)) (node (lf 46734143692867) (lf 8633977051981774651456) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610177917086) (lf 138003609010270) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375425) (lf 107756837699604) (lf 3375425) (lf 3375425))) (node (node (lf 10625612834976808763408) (lf 9150449837458353291292) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 118761216090308) (lf 119860458373196) (lf 118761216090308) (lf 118761216090308)) (node (lf 13355938164705535475786) (lf 855771899257683976) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3342703) (lf 7969714100451206758426) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548871) (lf 3441021) (lf 1071941381092343834) (lf 548871)) (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478226456714) (lf 8486484175180238897236) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960551) (lf 7453232278088559411208) (lf 7449960551) (lf 7449960551))) (node (node (lf 352267) (lf 12885426187) (lf 909817291662245924) (lf 352267)) (node (lf 90673421238057828838834188) (lf 8634031084182186917932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 1130493675819008012) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 972854491231715340) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940553) (lf 1053928081825431576) (lf 909820590197129258) (lf 14026940553)) (node (lf 4094124077) (lf 900825483422728250) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 1130525563267301412) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 747680004065902612) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 16643981336) (lf 972885277557702724) (lf 981870491076804746)) (node (lf 117111478853765) (lf 8486484164185122619456) (lf 117111478853765) (lf 117111478853765)) (node (lf 59930162520133) (lf 5682227753418909384712) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244363) (lf 6493974572352735019030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335435) (lf 109960223064088) (lf 909828290536620064) (lf 1335435)) (node (lf 3691372583) (lf 9150611967044938924060) (lf 3691372583) (lf 3691372583)) (node (lf 112713566560397) (lf 125358687682646) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248690353) (lf 792708308187611144) (lf 17248690353) (lf 17248690353))) (node (node (lf 112710479126669) (lf 13691347020) (lf 882806693175001126) (lf 112710479126669)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 16845881364) (lf 118761551708356) (lf 118761551708356)) (node (lf 2105595) (lf 7453178237092054122508) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 442392) (lf 8191264192615101841456) (lf 46731190542357)) (node (lf 106115691389105) (lf 1026932871938015290) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224362949183415074970) (lf 138001058709546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 765699900402040852) (lf 3244321) (lf 3244321))) (node (node (lf 120957017759898) (lf 8633850931400998748188) (lf 972888577166475338) (lf 120957017759898)) (node (lf 98531217821735768226848774) (lf 9150503904843137646664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 104462731608072) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 104465953898518) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 10470121500) (lf 7674755349754201849888) (lf 4630814725)) (node (lf 7046832165) (lf 11543199788) (lf 7046832165) (lf 7046832165)) (node (lf 5302214727) (lf 126459138850916) (lf 5302214727) (lf 5302214727)) (node (lf 2056439) (lf 1071961174046523400) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 1035947770391609434) (lf 882796791127900198) (lf 1187979)) (node (lf 11879702701) (lf 1035937872303685686) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1130534358420930582) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 963857191810515078) (lf 12885426200) (lf 114361557975110) (lf 963857191810515078)) (node (lf 5033730115) (lf 15435874362) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1130534360165761072) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 91266444738580) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 10469457948) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745221) (lf 8634112164368642523208) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274597) (lf 7674521149379438624776) (lf 7047274597) (lf 7047274597)) (node (lf 3506533) (lf 999881586957139990) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 112155286749195) (lf 7969759141945038684196) (lf 1122313)) (node (lf 783720904639398026) (lf 8486403088396713525292) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513254010252492816) (lf 1130494775062216712) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 16643981323) (lf 999890383721447462) (lf 1140957193)) (node (lf 1507492) (lf 1026938369496236086) (lf 1507492) (lf 1507492)) (node (lf 66526426865689) (lf 1130494776672829472) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195149) (lf 104463000453132) (lf 3195149) (lf 3195149))) (node (node (lf 32437673631771) (lf 1026937269984591896) (lf 107764891058244) (lf 32437673631771)) (node (lf 55531042054213) (lf 112163071557696) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 999906877268279364) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 114354578571284) (lf 3506497) (lf 3506497))) (node (node (lf 88521290514576) (lf 8043681221830785957916) (lf 88521290514576) (lf 88521290514576)) (node (lf 972891882211803272) (lf 9150566957436944203852) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13355938164155175485482) (lf 7674566185375712411656) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 7453232287984164061210) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 747685503771656224) (lf 548883)) (node (lf 11611185315) (lf 9150548916650155622428) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 126458065109076) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 747672311913824264) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 954873081225707592) (lf 828755801064947750) (lf 1400971)) (node (lf 95119232770189) (lf 8412679162496524402732) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 138001058463756) (lf 1744981) (lf 1744981)) (node (lf 140754200477912) (lf 6124994649384040972300) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1204243) (lf 900814488306286616) (lf 972878686393663536) (lf 1204243)) (node (lf 4094009373) (lf 12885426234) (lf 4094009373) (lf 4094009373)) (node (lf 12765561280206010400794) (lf 1130500274633703462) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326231) (lf 82468069883924) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 1117019159478976536) (lf 936856481612562500) (lf 18143888236557)) (node (lf 125907840311429) (lf 126456722931776) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076773038304280644) (lf 855760904141242376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178833) (lf 8191075027137100775446) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 196619) (lf 882809991307231264) (lf 1597603)) (node (lf 95668720124038) (lf 900814488306368556) (lf 95668720124038) (lf 95668720124038)) (node (lf 121510062301325) (lf 9150611998930776129622) (lf 121510062301325) (lf 121510062301325)) (node (lf 140753461969072) (lf 909828288926007304) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 112711552835717) (lf 14228217940) (lf 972878685722574886) (lf 112711552835717)) (node (lf 16040468655) (lf 119852807700534) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1130488178931875862) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864223) (lf 828750301761896460) (lf 7986864223) (lf 7986864223))) (node (node (lf 10182981044251920580612) (lf 105557411708952) (lf 107764891713604) (lf 10182981044251920580612)) (node (lf 141300197744817) (lf 1035944469373550650) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869901) (lf 1130514568553513002) (lf 6241869901) (lf 6241869901)) (node (lf 3408169) (lf 882793492458504212) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 900805692213346332) (lf 1071978764487688286) (lf 1302559)) (node (lf 48933166964805) (lf 8486457146985404858440) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214782563847118798886) (lf 936823494652624904) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 972878684648833046) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 1053928084040663068) (lf 972865487422292000) (lf 11074117765)) (node (lf 1333122666856742920) (lf 1116987273641410604) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731143) (lf 136354877866086) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 7969876220142187741192) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 15301640199) (lf 909818389160575014) (lf 1695889)) (node (lf 12953460881) (lf 981896874993221686) (lf 12953460881) (lf 12953460881)) (node (lf 1108004270019068054) (lf 765696606900404250) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3318163) (lf 747674510937079820) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 954873077803057176) (lf 936859785516154954) (lf 13745439023113)) (node (lf 6644392003) (lf 1053967664244621370) (lf 6644392003) (lf 6644392003)) (node (lf 6376087583) (lf 138003608961118) (lf 6376087583) (lf 6376087583)) (node (lf 3522871) (lf 972874282441244692) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 1116978477548388380) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 116561923440716) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 5903651732698609958920) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424615) (lf 999881587628425238) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899086345) (lf 125351036895243) (lf 7453277329477995986980) (lf 4899086345)) (node (lf 1053937981793255562) (lf 7896125292435443646508) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027432081) (lf 138001461084168) (lf 14027432081) (lf 14027432081)) (node (lf 974935) (lf 675616911396077580) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 1053968765970890854) (lf 7453277332776530870314) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 1026940568519524406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441764553) (lf 138001461280800) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326221) (lf 882782497476739084) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 14362001432) (lf 122058542137414) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 138003608223814) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 936859778536783892) (lf 3195205) (lf 3195205))) (node (node (lf 105563922071696) (lf 9150485866255372320796) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291179273090748661770) (lf 136353133035596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 6125057697579801018376) (lf 129207851638955) (lf 129207851638955)) (node (lf 3375481) (lf 909828290133966874) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 747685506053357600) (lf 1204357)) (node (lf 15369347237) (lf 8634058096983858167836) (lf 15369347237) (lf 15369347237)) (node (lf 51132727140365) (lf 8634103163766457532500) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 7969759126551875895304) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143932933) (lf 1026930675263766600) (lf 855780697364103206) (lf 42333143932933)) (node (lf 95119165653132) (lf 8486484153190006341676) (lf 95119165653132) (lf 95119165653132)) (node (lf 102762974708232082422267924) (lf 1130514566540247052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200232120) (lf 7674521151578461880332) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3422740499) (lf 11543085080) (lf 104465416650800) (lf 3422740499)) (node (lf 105565935485086) (lf 954873077803057210) (lf 105565935485086) (lf 105565935485086)) (node (lf 121510733373595) (lf 1130511269750145062) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 765696601867108372) (lf 3195163) (lf 3195163))) (node (node (lf 33537319477261) (lf 7379472334386467536924) (lf 111057654333510) (lf 33537319477261)) (node (lf 8412634141899923931268) (lf 8634103152771341254720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304034852) (lf 7674476113383164837896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 855775198732140566) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 126452897726488) (lf 999903581619077152) (lf 1409359877)) (node (lf 1035923583015338118) (lf 11543167020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990906280989769868) (lf 125358956118106) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 958515) (lf 101164197412872) (lf 958515) (lf 958515))) (node (node (lf 7527046280383705464964) (lf 14362402902) (lf 882809991709884454) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 900825483422728246) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470487) (lf 1130500273559961622) (lf 52232641470487) (lf 52232641470487)) (node (lf 25636487262) (lf 7453205258689818394636) (lf 25636487262) (lf 25636487262))) (node (node (lf 47832447000599) (lf 475160) (lf 118760007991384) (lf 47832447000599)) (node (lf 141300197695649) (lf 1053959967663112250) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241755165) (lf 1130534359763107882) (lf 6241755165) (lf 6241755165)) (node (lf 3195179) (lf 87967909806100) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 10469425180) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 119860189937736) (lf 57729796874311) (lf 57729796874311)) (node (lf 135255904018658) (lf 5903633718300100444168) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211615) (lf 909831588400414742) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1105927) (lf 900814492534374444) (lf 828753601907441700) (lf 1105927)) (node (lf 58826892337187) (lf 8412580083304722071596) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 9150639028225121796196) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 972852292208869384) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 15436144742) (lf 7674755353052736733222) (lf 1302663)) (node (lf 3691405347) (lf 1117004865827602486) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603593) (lf 138001461231642) (lf 48934106603593) (lf 48934106603593)) (node (lf 3547567) (lf 7969759128750899150860) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 1053952271081603096) (lf 114361558171728) (lf 48929945346057)) (node (lf 14161633475) (lf 7822320312737077985344) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 16845881414) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473723) (lf 111063425695764) (lf 3473723) (lf 3473723))) (node (node (lf 35736342732825) (lf 8043645193033766928412) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013061) (lf 9150539935839179931724) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 693629116385280008) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 855771900465643546) (lf 3391851) (lf 3391851)))) (node (node (node (lf 900799099506311300) (lf 119856096297018) (lf 909828290805055524) (lf 900799099506311300)) (node (lf 59926672416811) (lf 8486421102795223040044) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 1130517864806744072) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 747674506507747340) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 85765799510040) (lf 101166479114282) (lf 5436088337)) (node (lf 33539064422427) (lf 15435874358) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117012018962530504) (lf 1130525562998865952) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260687) (lf 7674755338759085572108) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 14630469656) (lf 972888582937837642) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 9150539929242110165056) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772475619) (lf 138002266128458) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 1071967769371164692) (lf 3211591) (lf 3211591))) (node (node (lf 6644129827) (lf 8486421093999130017820) (lf 6644129827) (lf 6644129827)) (node (lf 129206509478091) (lf 8634112166567665778764) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126029114627145898) (lf 738665110377365512) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3473785) (lf 882790194058133530) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 909811794104107034) (lf 155653)) (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 9150548947436481200212) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315693613) (lf 828753600028393480) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 128652189450298) (lf 999903581887512612) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 116559775957036) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916739) (lf 137998104690700) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 76970511728652) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940557) (lf 981870486713761816) (lf 1071961176328224810) (lf 14026940557)) (node (lf 11584825526706189451290) (lf 1117018059967332406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136354006204616) (lf 138001058660388) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227925) (lf 8191327223218675843084) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 15301640216) (lf 122058542219358) (lf 711654513434574986)) (node (lf 125907840344261) (lf 9150548936441364922432) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 1130534363252768862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408201) (lf 130849266532372) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335431) (lf 136348770959367) (lf 104465953980448) (lf 1335431)) (node (lf 3154436131) (lf 136349911810076) (lf 3154436131) (lf 3154436131)) (node (lf 121510062301387) (lf 8486484176279750525014) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936145) (lf 7453277314084833198088) (lf 17248936145) (lf 17248936145))) (node (node (lf 81000834017453136398098442) (lf 13690830855) (lf 792724800862027814) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 137999446966292) (lf 121510599237829) (lf 121510599237829)) (node (lf 892989) (lf 855768600991186956) (lf 892989) (lf 892989))) (node (node (lf 14161240211) (lf 112155286749208) (lf 96764003139632) (lf 14161240211)) (node (lf 175926223011872) (lf 1117002666804314170) (lf 175926223011872) (lf 175926223011872)) (node (lf 9224371956933029675210) (lf 91267317694502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 972862187813158932) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 94568469331996) (lf 122052770775110) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 112163608428616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369535652) (lf 747672307484491784) (lf 15369535652) (lf 15369535652)) (node (lf 3490133) (lf 747680008495218710) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 954848891969896476) (lf 882793494874718240) (lf 4630618117)) (node (lf 7046832167) (lf 918828887084318764) (lf 7046832167) (lf 7046832167)) (node (lf 5436465223) (lf 8634103167064992415834) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 972881982244192264) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 14630469643) (lf 999903582021730342) (lf 647185)) (node (lf 4362477613) (lf 1116998268757737526) (lf 4362477613) (lf 4362477613)) (node (lf 135804653084887) (lf 1130517865746268182) (lf 135804653084887) (lf 135804653084887)) (node (lf 3187075) (lf 7969732107153134878732) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 954868679756480536) (lf 909834889216999492) (lf 84023517546408279781031942)) (node (lf 1153027619828400288) (lf 1053962166686400570) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832803997) (lf 1130517867491098672) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 104464745021460) (lf 3391789) (lf 3391789))) (node (node (lf 12819112095) (lf 918820090991296540) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852101) (lf 8486529204579442917448) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 7231799291609604079624) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 882787997316579350) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 747687705076613156) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 7896107278036934131756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 1130488177992351752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 909801898499457032) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 15704612970) (lf 936839988938145830) (lf 1695919)) (node (lf 12349489316) (lf 1117009263874179126) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882073) (lf 137999044902938) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 104465953816588) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421454856) (lf 1117004865827602456) (lf 936856487383924804) (lf 10330573015638421454856)) (node (lf 55530505150531) (lf 9150485886046581620800) (lf 55530505150531) (lf 55530505150531)) (node (lf 122609909481630) (lf 16845881448) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408193) (lf 909834881834975252) (lf 3408193) (lf 3408193))) (node (node (lf 106113677910173) (lf 7527172387765978988572) (lf 106113677910173) (lf 106113677910173)) (node (lf 114362699776136) (lf 8412697194487219961932) (lf 114362699776136) (lf 114362699776136)) (node (lf 13355938164705535475754) (lf 7231844327605877866504) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 7453223280784909303834) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3473789) (lf 6494001599448057430048) (lf 155659)) (node (lf 15235113123) (lf 8043744272225569259548) (lf 15235113123) (lf 15235113123)) (node (lf 8634058123378647646346) (lf 8634058127770183745620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833871) (lf 7674593206973476683784) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 1035933476740448320) (lf 936838889426518052) (lf 614411)) (node (lf 90673421238059478307602444) (lf 9150539918246993887276) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 141303956299961) (lf 999876089398591500) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879587985) (lf 1116978477548142616) (lf 972870984980430890) (lf 11879587985)) (node (lf 4094124061) (lf 918839882200645690) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 137999715991588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 792716001010696212) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 1035953265466703896) (lf 107759119417412) (lf 981871590588432522)) (node (lf 125907571875973) (lf 8634058116775067467840) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930430971973) (lf 5903588682303826657288) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260747) (lf 828750302432985110) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597579) (lf 116557292929048) (lf 936849888300892192) (lf 1597579)) (node (lf 6912663591) (lf 8634112140179386712092) (lf 6912663591) (lf 6912663591)) (node (lf 121509793849485) (lf 126458199326806) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181819088) (lf 104465953783816) (lf 17181819088) (lf 17181819088))) (node (node (lf 112711552868493) (lf 1026932874287022156) (lf 101166210400294) (lf 112711552868493)) (node (lf 11879702699) (lf 8634112148975479734316) (lf 11879702699) (lf 11879702699)) (node (lf 120960574963908) (lf 138002668584980) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056413) (lf 7969687071156861091852) (lf 2056413) (lf 2056413))) (node (node (lf 46730922074117) (lf 125351036895256) (lf 909823888732012592) (lf 46730922074117)) (node (lf 106115691389089) (lf 1035940071326974010) (lf 106115691389089) (lf 106115691389089)) (node (lf 9224371956382669815962) (lf 138001461362730) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 792721498568917012) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489084556) (lf 9150359765465805717532) (lf 1071967769371410506) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 8043735289215570313288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 882780298318872584) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490135) (lf 882806692101259286) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 1026906486276390940) (lf 909815092638990368) (lf 9463472261)) (node (lf 7046733833) (lf 1026915279751823404) (lf 7046733833) (lf 7046733833)) (node (lf 6375989323) (lf 128658162139236) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 882780298453483528) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 1053962166686400519) (lf 7453367402570055188518) (lf 1187975)) (node (lf 12953460911) (lf 1053952271081603126) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621101266) (lf 1130491477735243802) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3252619) (lf 855775198061051916) (lf 3252619) (lf 3252619))) (node (node (lf 117657878806662) (lf 1026926274868150296) (lf 122058139484230) (lf 117657878806662)) (node (lf 6644342851) (lf 15704342586) (lf 6644342851) (lf 6644342851)) (node (lf 52232909938767) (lf 16845881528) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408183) (lf 909820588183601172) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 1026906483658801180) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 9150620998433449492552) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 7969669054559328321544) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 82470351978518) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1677795333) (lf 1105974) (lf 765702103586127908) (lf 1677795333)) (node (lf 8633859947400709554314) (lf 8633977040986658373676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448525) (lf 1130496974085505032) (lf 14027448525) (lf 14027448525)) (node (lf 8121147479) (lf 972852293282758664) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 16644137080) (lf 8781650069469870669862) (lf 2214731789)) (node (lf 1396146124410372118) (lf 1053959967663112246) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 66526426767385) (lf 1130496975696117792) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 909831587729326092) (lf 3244301) (lf 3244301))) (node (node (lf 32437539397651) (lf 1035944469373550616) (lf 111063425695814) (lf 32437539397651)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 138001863475268) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 118753161953300) (lf 3522881) (lf 3522881))) (node (node (lf 105563922088092) (lf 109961632350236) (lf 105563922088092) (lf 105563922088092)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 7969714090555602108424) (lf 131407411962059) (lf 131407411962059)) (node (lf 3506547) (lf 828755800259641370) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7453232291282698944544) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 128657088397396) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 855777396815904776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 954873081494143048) (lf 855777398829170726) (lf 1663115)) (node (lf 97318390243469) (lf 9150548925446248644652) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 138001461116940) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477880) (lf 855766401967898636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1543675923) (lf 954857684640038936) (lf 101166881767472) (lf 1543675923)) (node (lf 105565935485086) (lf 1026926274868150330) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610379350219) (lf 101166210785318) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424537) (lf 972859988789870612) (lf 3424537) (lf 3424537))) (node (node (lf 51129505521691) (lf 774704901438930972) (lf 8191327254005001420868) (lf 51129505521691)) (node (lf 125908377182341) (lf 128655746220096) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 7231754255613330292744) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211601) (lf 720658410730946582) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 1138712) (lf 104464342630432) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 918828887084285996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 8634112172065223917654) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181573296) (lf 936849886690279432) (lf 17181573296) (lf 17181573296))) (node (node (lf 112711552966797) (lf 1035944471588290644) (lf 999900283486847014) (lf 112711552966797)) (node (lf 11745452199) (lf 475190) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 1130493676490096662) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 855771899526119436) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 109955995090968) (lf 12752191558) (lf 1237015)) (node (lf 141300197744801) (lf 1053958868151468090) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241869853) (lf 1130517867088445482) (lf 6241869853) (lf 6241869853)) (node (lf 3457321) (lf 87965628104724) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 918820090991263772) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 8634031099575349706824) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214755541699262988326) (lf 972852292208459784) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 999900282413105174) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 1116978477548142599) (lf 999887085186564128) (lf 13221601413)) (node (lf 1333122667527847944) (lf 7379562415175108132908) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 7449862223) (lf 136355146301546) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 882780300735184904) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 15301927012) (lf 936839987327451174) (lf 1302667)) (node (lf 864788446912544912) (lf 13690830902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568621101206) (lf 1130496975293464602) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326211) (lf 828755799320117260) (lf 3326211) (lf 3326211))) (node (node (lf 48929945346069) (lf 963880277192015896) (lf 972888582535184458) (lf 48929945346069)) (node (lf 13624713411) (lf 1117018059967332410) (lf 13624713411) (lf 13624713411)) (node (lf 6376054863) (lf 16845832296) (lf 6376054863) (lf 6376054863)) (node (lf 3359035) (lf 96764002959380) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 7379562406379015110684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 8412670172889455689804) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 855768600722751496) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 1071939182069088278) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4899151881) (lf 125353654517814) (lf 7969786163542802956324) (lf 4899151881)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 1130511267736879112) (lf 14027399313) (lf 14027399313)) (node (lf 974903) (lf 693631310173995020) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 1117019160485757030) (lf 7969786166841337839658) (lf 3288473609)) (node (lf 1396180759362191382) (lf 1035947767908483126) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 136903762043093) (lf 1130511269347491872) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 7453367388276404027404) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 1026938369496236056) (lf 12751536198) (lf 50031738707987)) (node (lf 97926681115943860034904068) (lf 8043735284817523802176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15772459235) (lf 16845176902) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 972888576092618772) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 8043699236229295472668) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 8486529206778466173004) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1126030764498763978) (lf 6493992579054663139336) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3408249) (lf 909831588668850202) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 7453250305681208459296) (lf 1335429)) (node (lf 125905692565637) (lf 9150566931048665137180) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162573) (lf 9150611997831264501844) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911055) (lf 765686710423339016) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 1026930675532202056) (lf 792724798580326438) (lf 42334217805837)) (node (lf 96768634421388) (lf 8634058105779951190060) (lf 96768634421388) (lf 96768634421388)) (node (lf 102762974726246480931749908) (lf 1130517865075179532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 675616916899020812) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 1026915279751708696) (lf 7453367408067613327408) (lf 10403111059)) (node (lf 105565935485086) (lf 981894675969933370) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245066955) (lf 137999849930790) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 104463939616788) (lf 3244315) (lf 3244315))) (node (node (lf 85837127663781805736280084) (lf 7527046286976412385308) (lf 972891874627551302) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 9150620994035402981440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 630578721601978376) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 747680006213517334) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 136348770959384) (lf 104464342908960) (lf 2483101701)) (node (lf 3288653861) (lf 1026915279751790636) (lf 3288653861) (lf 3288653861)) (node (lf 990904631520952460) (lf 126458467762266) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 882809989696618504) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 14362001419) (lf 104464745283622) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 918839882200645686) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 138001058545686) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105593) (lf 7969714092754625363980) (lf 2105593) (lf 2105593))) (node (node (lf 47832446984211) (lf 125351036928024) (lf 122058542874718) (lf 47832446984211)) (node (lf 141300197630113) (lf 1117010363385823290) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853205) (lf 138001461411888) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 1071944679626637332) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1026906483658768412) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 125357748158536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 6124994647185017716744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 972881983183716374) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 981879286095626284) (lf 855775199671664676) (lf 73735)) (node (lf 58827831877675) (lf 8633941012189639344172) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 16845881461) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 999873890375745544) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 15435874315) (lf 7969903258232626429990) (lf 1433735)) (node (lf 3691405331) (lf 981901273039798326) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882133) (lf 1130511268944838682) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 855780695619272716) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 1117002666804314136) (lf 999917876880851032) (lf 18143619751945)) (node (lf 15235375299) (lf 7896107289032050409536) (lf 15235375299) (lf 15235375299)) (node (lf 122610177982670) (lf 138002266832970) (lf 122610177982670) (lf 122610177982670)) (node (lf 3506491) (lf 118760007204884) (lf 3506491) (lf 3506491))) (node (node (lf 35736342700049) (lf 105563585773596) (lf 35736342700049) (lf 35736342700049)) (node (lf 114912455598217) (lf 117661435084876) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030211084331) (lf 6125039683181291503624) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457387) (lf 7231844337501482516506) (lf 3457387) (lf 3457387)))) (node (node (node (lf 900799099506311300) (lf 475143) (lf 101166076461092) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130522262853320712) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 765688905285664780) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 864776894657298456) (lf 104465013719082) (lf 5436219409)) (node (lf 32439015923739) (lf 15704342582) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311374647496) (lf 137999447556128) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293455) (lf 7969903243938975268876) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 1026940568519524376) (lf 111063425941578) (lf 87421711769747)) (node (lf 117111747289283) (lf 8043744292016778559552) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 114356189265940) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 8633995046589074866204) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 9150639015030982262860) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 7969732104954111623176) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 936833390257684506) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 8781559990880253329434) (lf 286725)) (node (lf 12013854883) (lf 8412670146501176623132) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 119860995244116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 855775197792616456) (lf 7315497005) (lf 7315497005))) (node (node (lf 106507) (lf 136348770959418) (lf 104464611344420) (lf 106507)) (node (lf 90673421238059478307651620) (lf 8412670155297269645356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 1130488178260787212) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 909804095509004300) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805715081) (lf 10469212184) (lf 882798992432857130) (lf 10805715081)) (node (lf 1414162721943142426) (lf 1117019159478976566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 138001461313572) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 1071933684510949388) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 15435874328) (lf 130854635290728) (lf 8043492070650799079562)) (node (lf 112713432342661) (lf 119859653066816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 630578715964833800) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7453178242589612261398) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 882806692772347936) (lf 1597575)) (node (lf 3691307043) (lf 8486529180390187106332) (lf 3691307043) (lf 3691307043)) (node (lf 114912724082829) (lf 8634058128869695373398) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936113) (lf 7969786148149640167432) (lf 17248936113) (lf 17248936113))) (node (node (lf 81000834017453136196747268) (lf 13691314252) (lf 8781442903887011250214) (lf 81000834017453136196747268)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573217476) (lf 137999715434516) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 761917) (lf 7231817308207136849932) (lf 761917) (lf 761917))) (node (node (lf 945853788618670227) (lf 117653515976728) (lf 7674755358550294872112) (lf 945853788618670227)) (node (lf 175926222913568) (lf 981896874993221690) (lf 175926222913568) (lf 175926222913568)) (node (lf 9224371956933029675162) (lf 1130534359494672422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 1071941381091704852) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682637) (lf 8412490002516081475612) (lf 1071978764487606342) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 8486421118188385828936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 792708304429285384) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 7453250300183650320406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 10470088732) (lf 936836688792567840) (lf 2483200005)) (node (lf 7046750217) (lf 954857684640153644) (lf 7046750217) (lf 7046750217)) (node (lf 6376005711) (lf 9150612001129799385178) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 999903580008464392) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 14630871130) (lf 104464745562150) (lf 647199)) (node (lf 4362477585) (lf 918844280247222326) (lf 4362477585) (lf 4362477585)) (node (lf 122610110881943) (lf 1130525562327777302) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 738667311682322444) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532435) (lf 963875879145439256) (lf 107764488405060) (lf 118208171532435)) (node (lf 1597507) (lf 1117012562409111610) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1130525564072607792) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 909818389160312852) (lf 3457325) (lf 3457325))) (node (node (lf 14966595743) (lf 954848888547131420) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874309) (lf 8634103157169387765832) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 675614715594063880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424613) (lf 8781532967083465801750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1053936880133685292) (lf 855777398694952996) (lf 1237127)) (node (lf 129204361732267) (lf 109962706092076) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396576851988690042896) (lf 1130491476527284232) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 7969930263337716285448) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 16643981319) (lf 8191327237512327004198) (lf 7600842271574581133446)) (node (lf 1507506) (lf 981902372551442486) (lf 1507506) (lf 1507506)) (node (lf 66526426865737) (lf 1130534358689366042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 10330573015638421438472) (lf 981901273039798296) (lf 972885284402954308) (lf 10330573015638421438472)) (node (lf 46734412161093) (lf 7822338327135587500096) (lf 46734412161093) (lf 46734412161093)) (node (lf 1004422578034032798) (lf 138004682752110) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3440961) (lf 936856480001851412) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 7822320292945868685340) (lf 106113677893777) (lf 106113677893777)) (node (lf 118760746287240) (lf 8486484170782192386124) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535279146) (lf 720650711867850760) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 828753601236353050) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 828753601639006240) (lf 548875)) (node (lf 1351717) (lf 117658213859356) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 9150566961834990714964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 7969741112153366380552) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 918844284206678088) (lf 8191327236412815376420) (lf 1155211)) (node (lf 97318390292645) (lf 8043744281021662281772) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 136905775325369) (lf 76972793430028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027071633) (lf 94561624227864) (lf 104465954111536) (lf 14027071633)) (node (lf 4362575917) (lf 954868679756480570) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625001034) (lf 1130534359360454692) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227927) (lf 101165136265236) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 1053967664244621336) (lf 909834883848290372) (lf 1286173)) (node (lf 125908377247941) (lf 9150566950839874437184) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 6124949611188743929864) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 7453205264187376533526) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 117656804573208) (lf 972878685319921696) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9150620974244193681436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 128657222615126) (lf 121510062301381) (lf 121510062301381)) (node (lf 17181819056) (lf 882806691161735176) (lf 17181819056) (lf 17181819056))) (node (node (lf 95118293049477) (lf 1117004867103031372) (lf 909828290939273254) (lf 95118293049477)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 120960776315076) (lf 122053643190292) (lf 120960776315076) (lf 120960776315076)) (node (lf 2105565) (lf 6125039685380314759180) (lf 2105565) (lf 2105565))) (node (node (lf 10182728842672787832836) (lf 126450682740760) (lf 8191327243009885143088) (lf 10182728842672787832836)) (node (lf 141300197744825) (lf 1053954470104891450) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810525) (lf 1130511270018580522) (lf 1810525) (lf 1810525)) (node (lf 3326241) (lf 101165807435796) (lf 3326241) (lf 3326241))) (node (node (lf 120956816408716) (lf 85765799723036) (lf 972891875701358672) (lf 120956816408716)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 74771488473096) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 909828289865531414) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 1035913685262712860) (lf 936836690403262496) (lf 11074084997)) (node (lf 7046832137) (lf 1035922479140782124) (lf 7046832137) (lf 7046832137)) (node (lf 7449731147) (lf 136354743648356) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7453367386077380771848) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 1053962168901124186) (lf 7969876236634862157862) (lf 1302673)) (node (lf 12953460909) (lf 1117002666804314166) (lf 12953460909) (lf 12953460909)) (node (lf 999917878962176150) (lf 1130493676758532122) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260675) (lf 747674508655378444) (lf 3260675) (lf 3260675))) (node (node (lf 117658348609670) (lf 1035933474257109016) (lf 12348883014) (lf 117658348609670)) (node (lf 5033746499) (lf 16643981370) (lf 5033746499) (lf 5033746499)) (node (lf 6376087639) (lf 16845832262) (lf 6376087639) (lf 6376087639)) (node (lf 3424567) (lf 93465468026900) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 1035913683047759900) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 9150639012831959007304) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 8191029983444245594120) (lf 8121032807) (lf 8121032807)) (node (lf 3359079) (lf 936831192845123606) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4899020805) (lf 442379) (lf 828759099465662500) (lf 4899020805)) (node (lf 1053937981860438154) (lf 9150485875051465343020) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448521) (lf 1130500272620437512) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 999873891047030792) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 1035953267681312868) (lf 1071947978162110502) (lf 3288473613)) (node (lf 1396180759362289702) (lf 1117010363385823286) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12691760790363645214744) (lf 1130500274231050272) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260685) (lf 999903580276899852) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 1053958868151468056) (lf 114361960628294) (lf 50029725442067)) (node (lf 55531042021381) (lf 8486421113790339317824) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778806307) (lf 138002265882694) (lf 6778806307) (lf 6778806307)) (node (lf 3547567) (lf 122052099489812) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 8412616103305648078876) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979623499) (lf 126457528238156) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962027) (lf 8191075019440519381000) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539315) (lf 7453250302382673575962) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 7674593220167616217120) (lf 1106053)) (node (lf 15369281699) (lf 8412697168098940895260) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 136353669906516) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 765686708141637640) (lf 16040943847) (lf 16040943847))) (node (node (lf 1155085) (lf 981894679258415176) (lf 7453250308979743342630) (lf 1155085)) (node (lf 96768634470564) (lf 119858310889516) (lf 96768634470564) (lf 96768634470564)) (node (lf 102762974726248130400632900) (lf 1130511268005314572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315055288) (lf 7231799293808627335180) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812111379) (lf 963864884028997656) (lf 909831590145245232) (lf 1812111379)) (node (lf 12886466734) (lf 1116998268757737530) (lf 12886466734) (lf 12886466734)) (node (lf 122610379350171) (lf 138001058676774) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 82470351585300) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 774704901707366428) (lf 972885278631592004) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 136352327729216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678058756990325784612) (lf 630578719320277000) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244369) (lf 855774099220496406) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 125353386082328) (lf 909831589071503392) (lf 1089541)) (node (lf 126455045701766) (lf 954857684640120876) (lf 126455045701766) (lf 126455045701766)) (node (lf 990906280989769924) (lf 9150621006130030886998) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974965) (lf 972878683709308936) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 981902375571374166) (lf 101166210678822) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 125351036928054) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552814) (lf 7231844329804901122060) (lf 25636552814) (lf 25636552814))) (node (node (lf 30238247673875) (lf 112155286781976) (lf 111063426596938) (lf 30238247673875)) (node (lf 106115288670369) (lf 1117009263874179130) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 1130525563669954602) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 909815090625380372) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 954848888547098652) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 999873890375335944) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473755) (lf 101165136936982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 1116978478823964700) (lf 1071944679627227168) (lf 13221798021)) (node (lf 1400875) (lf 8043645201829859950636) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8634112179761805312100) (lf 14027448523) (lf 14027448523)) (node (lf 2056371) (lf 909801896486158344) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 15301640203) (lf 999890383050162214) (lf 1433739)) (node (lf 1466419) (lf 1026932871938015286) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1130500273828397082) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 855777397084340236) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 13422362648) (lf 111063023288394) (lf 18143619768329)) (node (lf 14161584323) (lf 1053968763756265530) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 138004682702958) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391803) (lf 12752191508) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 7527136358968959959068) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 8486457149184428113996) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 693629114103578632) (lf 7047258185) (lf 7047258185)) (node (lf 3539303) (lf 6125039693076896153626) (lf 3539303) (lf 3539303)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726518) (lf 792723701350400036) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 941365585509941392) (lf 137997836664840) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 720652908340871180) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 1117021359777448042) (lf 104465954062378) (lf 5435957257)) (node (lf 16711688377) (lf 1117012562409111606) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 137999447277600) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211535) (lf 909804095509413900) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1035945568885194776) (lf 130854635290694) (lf 85231410240267290920763402)) (node (lf 112713432342723) (lf 116561118134336) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 138004682096710) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 999910174259494932) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8634103159368411021388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498763946) (lf 828752500516749320) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3424633) (lf 999903581216423962) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 855780696961450016) (lf 1597573)) (node (lf 15369281669) (lf 125354795368476) (lf 15369281669) (lf 15369281669)) (node (lf 51132458639373) (lf 9150621005030519259220) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911023) (lf 828759097586614280) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 1035937874518523976) (lf 7453277330577507614758) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 999876090942701580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056411) (lf 6125012663782550487052) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 1116987273641295896) (lf 7969876242132420296752) (lf 12013723795)) (node (lf 12819218590) (lf 13422362682) (lf 12819218590) (lf 12819218590)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 882790193923571732) (lf 3277083) (lf 3277083))) (node (node (lf 85837127663781805736280076) (lf 7822194192156302082076) (lf 114356189265990) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 9150639008433912496192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369781444) (lf 675614712372822024) (lf 15369781444) (lf 15369781444)) (node (lf 3391829) (lf 7453232285785140805654) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 774704907143184412) (lf 1071961175657136160) (lf 4630585349)) (node (lf 2617548809) (lf 1053936877918666796) (lf 2617548809) (lf 2617548809)) (node (lf 990906280989720716) (lf 128657491050586) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 104462732017672) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 14362435670) (lf 909831589474156582) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 981890277923356726) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 138001461198870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 720652913172807692) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832447049751) (lf 128649974464536) (lf 12752191592) (lf 47832447049751)) (node (lf 1153027620231119024) (lf 14630469690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832853197) (lf 1130511270421233712) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 104464610787348) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 1116978477548355612) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 126457259802696) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857387704486) (lf 6493929528659879837704) (lf 130857387704486) (lf 130857387704486)) (node (lf 3318163) (lf 999903580947988502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 11543830572) (lf 7453232293481722200100) (lf 188423)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1130480481410842632) (lf 16040714443) (lf 16040714443)) (node (lf 1126035161941164210) (lf 74773770584072) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 15436177510) (lf 8191264187117543702566) (lf 1695879)) (node (lf 1466531) (lf 14227767350) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 137999044624410) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178761) (lf 7453277316283856453644) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 13690830872) (lf 122058139566174) (lf 48930482233365)) (node (lf 1017928978064244931) (lf 109964048269376) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1004422578034032798) (lf 138002669486160) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522875) (lf 122058542137364) (lf 3522875) (lf 3522875))) (node (node (lf 87045020344130017658339344) (lf 8412580074508629049372) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 119310502109321) (lf 8412679180088710447180) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801067) (lf 6493974564656153624584) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 720660607472500762) (lf 3285391) (lf 3285391)))) (node (node (node (lf 109960357789828) (lf 475147) (lf 882809991575666724) (lf 109960357789828)) (node (lf 33538124898317) (lf 9150503889449974857772) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107619411) (lf 1130525561388253192) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 792710503452540940) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 900805692213133336) (lf 909831589742592042) (lf 9731940489)) (node (lf 1414163272303001642) (lf 16643981366) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136354006221012) (lf 1130534359092019232) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 1035947767908483096) (lf 114361960824912) (lf 120407194837147)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 1130525566220091472) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 999917870841004052) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 9150503880653881835548) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 117661971955796) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 8191093033839028895752) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 84669375234074) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p37522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ade3f8870ea56b01a403c52b38e1e1fc437c47498df648640a0400b8576002c0fe8069046a1b4e329864b0b750b2606486fd05921b4c3a452b1a3e218ca956c0890116335294ec8010e15002e0058ca0a4eb017c94a4d57a4ea1b7a650c2bb190701a4119400b8576023c64182970f1a1a7c34e801d005e00cc9488cff019e038c0d981d3038a02ec05b840f0822063c00581cf1941002e017929103ea007415d8c83052e01a404582a91aae017c0058d0b19ae351c6a1811908aa14342f083f5253a05e293dc7df0e3d342e12482770d9201e463c46c98552022c34f869d089e178454e82650e761b2437b80c901f233342868cfa8017340c6678ce91a16342408c80f90015355e15d8c83052e0c7c659c02f252200cc34f869d01c6074c0e7840f197632d46598cc3198e09dc2f0850d1539328665c8ced1a52335469b8d3301f20a94044811900171154286800a99071a74956478d8d3a355c3c6808f1942320c15d927b052e4ab610282729a4f169c1d64d0f86560c5a641cca11a1e1e349378d27047e320a944c2b7063d320e641804d23f549ee94483169a770c8418b4cff85760c7a650c78d1aae0a546a5805324de49ac69382431941332e0d0929a996301949378078994347ec641478d8f1a0354958478d9942355c955929f19fe03b41588087255a34ec3c692b101b6074c0e781cb1b0a332c673819324f60544658527b80be49cc93d929301920a9c1198d26a563355c95582b125611e366ab92ab05621e34958d28906351e366508d5725564a7c67f802f2522339c0c992ad1a760a6c0fe8d27054e018401980ed24f6021c34f869d01c6074c0e7840f1b0a332c6be9273023214343c652af90061c6a956cca11aae4aac94f8cff01da49ec158808704ea1a7c34e828f04e6343c017803300864a446738193013e1ba43628719255a0c6c07181d3039e103c6c28ccb1afa04642868178a55b355c94492ab8d3a0a6414e8093056e4aa60ff8272a54f11742b152a590021de2951c44500c606f406486f50d8a4a863c984648f1b05e4064871b0da3200c37b400b82f21c6c38f86c90da21bdc3c680c900160fc294fc1c5250b0ac4198831a9aaf4a146ab529d8e3e1f7c3c6529b8d3e06260488188a533033c16a5297838a0cb418d529581924a4e37a86c50e4e0782948c1cb24bd4a1694292811a761ab418b926f24e20c84196832b19fe352c93d80f904ee09e46878ca1011e014c05b8cb100f2063c0d58c830396497c0ae803b0226077c947c12f251b1ca4945c8030e054a169429271063e03449465285a50a4a2a946c2bb0562349c6a58243047a320c687804f00f14a2e34f86550c96074c0e78d85199635dc26b84bd151d4a261958d56a5031a740499280a50f109c205520f812a483a942c6550c96074c0e78d850a9e135c5485283809a01e23edc8090fb549de34f9276a5030adc137527f865a0c5a93ec3df00fd49ee0d9869f036a06dc6738ccb24f3024493bc11d031949d640086f4a4e711446bb527181b6037418f526f819e49b6068831ea4d701a415d926983fa08ca03fc06500fd499e17b8694a4cb19a435b91c90d09498e02891eca4c3041c03c525f8d3e4976048818ca39b19a48e643198ca6192c2de43178632038418b47538706150c25346db8db61d4a92dc2070412197a3fec22305dd1b6627c86928d1312643d286890db21ff292cc7630649495e055843e833b05c40ce46dd8fe61b7440992558cd21ae236bc7f70dae1d9c19152538ed60c92928c6bd0d25493e36e8762a49b1d8c36e8813248d492e0ff80530441492624084f50951491e33a86b8a48b1204921c545095149063b1874b902a1d2a91fc6610d1148f629f86b08fd704ec17847b98fd61922391c7230f431fe43d0475d8f721f043ae523b8f3a1ece40a87b2a473043416a47a9902a1ea22c2c5850cbd48de16982cd01cd161601780310b0948d609d84bea467194c8f15231856e09aa917c543071e10da916c53f080210da915c67505dd48a600d80310731489e032810900f148965ed85d517a9488e9118e670776396a911d21f1cd20efc72c522181a6038c0f5521f87a20ee472f521d80ca041c03d4001801200140008445077212dc1d2814324371dfc90cc7df0e21485e0e38562a42b036406f8034a4271aa43e387f91015484610082030cbd483e22e840ea41b19f42ae520b80ca043c1f0807aa41318b431a82b3240f118407352058c9a19642685203838e157a900c6bf0d3511a62218468a3ff041c0e181eaa3fb041c8fdc06500f107ce083806507be01ea0f6c1f3019e07b28fcc0e103dd47de032810900f947d6400879289ab135432784cea3e731e42868c7ea3d7071c0f54561812a0d548f5455d8ac2038c2ae51f1838e47be22c8562a3db019408583dd00f547ae2118457080d47a63548323100e20243b251e7843e085c01a51e58caa478e2a386b0a3c314cc1f785ff23bf143c35487b323bb205440251db857209ba8ecc20504d5475e33086870b2a47563fa87c590121f128e9c28723a31aa43a387e51019473e32e82e6a39b1a1c8e5c6b723931fcc8e3c81510254716330866d09ca1a228e1c6590c9e17042dd91c1857a08ca8dfc6610cde1a228dec485090e00d28ddc2d923730c2417f51b7840a0ad411d51b5845a0942342c6610d09) (ReplayFast.packedGroup 6 0x8bc93b85a70c46352a9b5c4511ab534c63258655011634c425e84d711794d861508d3c9a4f4d840e58d271a314c5602e803f079e01da693c1cb262a072c9348d068477038c07080db01aa1a7c34e8d5d081e356c0198347097a349c11d526981c2036c9344d0d8492093c6865369876e0e9a9b3c5a7046949ce22a9272a6cb170431153639a1a4cfc69c536183964d7e1238d64a6bb09d416a4d85854e07e4045869d0df61cc4064822f0b4e183431192731b094d6e95b871c8da3005406486d10d8d4d663df87409a071a746818d292553024c95453578566188a99fc1ff267d4d5640093538f2611aa9a8c06703a2131c0a5534f881e350a3bac7f10ee91e0e3b08782a69b023c34e829104dd4b4e96980c8a6971bdc0645349888e4d1e06491f588d647d437a5345856618b29a1c03b00ba03cc0c880770e0604ba6abc0931aad4d060c7819325b2324a99fc69d01260a3c138533d857a18ba99dc05d01d6027c03b933994361bb299bc119028124fe034893ea66b0ac418d42638116098a128cc8904a21cd43fd4c898cc23222999c61d0da54cc618782c506514cbe1848324a65b0c241914d578d3a355a995c8170eaf20243ab532980ba03cc0db81df02824adc39553278fbe1cfa992c79b0ec21bca991c265013e4c863a087bf0de14c7e081829505a94b660478103052a4b6298ec7f70ecd4c6e08681f0a627083c1744d57840a0ad41394233855e08ca666c6870d521fd440488068e6b1f9439a4cb18192355c03b4ca3803601340d8818a8d13198423e84eb0a621a2249fc2af24d11d56684869d0eaa195c1748ca3103a32ac666893e9947195c174869d0eaa0c5c49f8cb119451d563aa9312991319a434347558eaa4c5c6448317103a1a746558ccd12a1322668493170d3a322440e8cab199a2622644d3170cea0cb4938832b1962322298cc6c51a25322616c86ad0d3a328c0d58cd712160c34644830100a64bd43ac8c650ff2090c3a782eea62f195c1745315849a3592988c8170f6b20243da4ccda62a054c0278c7299630cac0e59311063d328e66d8ca3065a33340ae8c65009e32c23aad31306420c5c98b830905b20c043aa88150ec62074192815119554c5e34e8988a62b05440a98cf323fa31ca989c69d15f949669808755102a49623fbc7f90fed1bf637e80c8a6230afc972481d99b61b2465f47ad8f5a1f0440e479f90121e7a987c40f1ab94c361398d2ca49f0c8c9278754a617171c8eb46c983921b22982c03b19554c0616c8300a583088417447038e06200c3704d5599aa17846704ca785824b040058ca71a2e09146aa51f3a3e63192960c2bf063e329c16086ab038a4b02968c45b01cd33a615082a31a2132a62308562994f0b0465386c519d20afc96892970d5a1a7c3258655035632a4034926f063e08cc06a81d3003a135c05b8c8911f2268c4ca89a10276153c6634ca98d5a06ac65b8ceb19a232a40a8819111f14b460e7831e99d30b0436282bf196b072c18f4ca581fe4b42644cc89194a32140c88c86994b06640c98ca29913329466681971911329e98092fb057e4a5c16093090036013c6749291260e4c1411e8ca702a232d2982c23d26094c2603286ab00f2042c31a530592221a7c48c804f259e333c0b888f8a6034c04982930780ce073c0a45305a6024a4497d82bf252e090c6338c6318ca4c140a88c60a60b1ab434f8919122205c40d588f8a603195c32a9301039e4c0e0e58126a6034bec97fc2bf063d4bf6196810703d14bee16092e4a5ef099406486d10e751ce64008738a5e71a7c34e840b25d21044978c03901414af611e824318d133a6027823d19d14ac63958a1b8fe21b8a362c78d00161b1403381cf24fe0c7c06b80e5056e34440a486c919a233ac356869f0d3a00c42078ca90356347c0c885e1143614342b18d228d8b002c95e92f10d561a7c65b86c5036e06fc9588ceaa57b1a7404280890116334468881cb25794bc607480f518d6019497846c5801632dc02f878d25e60a9406486f50d8a1c9c97b927f19d54be606881f0a5ef4bdc0a88ca8a5ef0c5c19081e2a5eb03fc03c52f388a63472958d2b11a454bc607a80ef18d64a0c64652ef902a1d52976c10f03e14bae071831ea5d31a7c34e8095081632642138d70a5cf03e407a8c66a5cb1aac31752e3831e05e2970c1c5063d1bae40186eaa5bf33442d78cdea3bb192435491dd0fcd4b7640986b8a5b7198492a88138d52477440952d980a602da96bc8030e754b560da819301920284969c6f510021ba2968c08f009a02da03dc06700f64b3e35692cd809a06ba943c457250d35be22784531add1b3636692cb8df20322964c7f10ef94b1e03080631a394b1622e8566a50f023c34f869d250d4b0e35592c1868a0c5a95fc34f097a0eb295ed25f056e4aee0178272a573332c677527788a63502685c5e1069e14341fb46c9812249da005c78d00161b24684c65705cd340604a8cb388ae039a364d2ab25020aec03486ad0d3e1a7494b926f063e08cc06a80e30366074c0e5801d006607d40fe81ad081e32cc3648cef19ae32446818d291a8e350c0c9850d04fa268a364c05f1a023424364827704f2322a684c05f1a163422680c6ad035a1a7c6478d0119aa33b46998d370506064c28689a29967073c06a9281196632e23a4c7490191)) (q (ReplayFast.packedGroup 6 0x3302685ccd90e16349c0378d57255a06cc02e8135039e324c6968d670552032437b88030f1208ec6858d5c8477349c0378d57255a33640d9805d0e16359c69682a90192038c07080db01aa1a7c34e840f19ea0d546ac416d8e16349c0378d57255a017434f864b0d3a19540b8816d1aaa075c0e181c5038e339465f84d71a5a359c25e82a9184e178411d4d559a9a074c3858d4d0f1a073c0378d570d3e192c34e865509ae32f4307c2a9197234dc25e860f184d32f66a681cf045e01bc6878cd91a4e355c95681b300ba032437c87f10e1e33c465e8d05097a354a6a6d37919e5337666c870b00de349c07180e101b6035434f869d19fa103c67a835519b93526208840a9a1b054c0a14d0580ba055c0a14cfd80de355c6938cfb8eaa35546734cf78bc20fda67ac6f90fe21df41a3803300ba0edc9b383a699b31c2c2298cc98f1a359a64cc15726d91c2e11786290e1611442228d7f03a6357a385c22f1a4e1c2c66d8d0f19b11c2e11780e30d3a038431486230b4e06cc3858d651b0207140e781d3077a33f46648c991b051c2e11780e30d3a038431486230b4e349c0378d57255a06cc06a805d0d3e0f0c3858ce519ea33cc6af81c3197e046425e83ab0ef21dec40088030f261c6c2338411081635346ae83370a1a4b8c0f64cf5845e343c0e28cf099cb1b146b181c519f51c2e1e180e30d3a038431185a70366017434f8ce50a96074c649815702321c2c1d3877f0fbe1c449b1470b80121c2a672c22f19ca358c675cd0f1aa533961e1822f01c61a7407086290c46169c0d9805d19d6073c6728c9982323262675c0e301aa1a7c34e8d5f08d61e5c3f8877d074e0d1c1a7930e99cb075c1178d2703aa333e6878cbc9977286c3cb4c9980ba055c64c422f80de349c0d980e301c2017434e822f19ae34f40e281cf03a6002c6778cbb1a8e188c0ab81190b4e35246a083c308a2326625e814324360eaa11dc1b326d6032437c87f10efa08ea64bcd6f1aee112c6be4c939ac6074465f4c5d8dea0322359d2871ab918361278d6486a34d84696422f80de49a4686406f992608bc0e7806f05f7359c1558d1880df08bc0e78d67045e073c6728d63045e073c17d806f1a320384121823f1a0501be11781cf1a4e01bc66d42fb88aa341469381b301c6035402e869f0d3a0bec3aa8cd106a24ab46aa80c9081e1be496f8cdf068e0d543f88cdd0efa4da21a8cd27267e08fc66742fb845e070c0e78cf308aa34140d9805d0112032403786f510021ba411781cf0112038406a869d1a5a09bc9a682750c1a3252037c4551a0a06cc02e808901921be43f8877d0dee200c3c4873b0e361bd440086e9045e070c0e780e301aa1a7c34e82fb0816103c208834706a20d5423192870d6631740378c9903264bca62ec0891a36323401f8193014101be044805d0b5e0e9c03783b725aa325a359c05d19d633dc67a83f58b5e4da21a8c22f03861a7406a869f01c6073c22a81b300ba022406486f710061c6c39d878905f6102c20886f510021e4c6af8d5b05fb0ef423242fb811211540d9869f0d3a33cc68c930d18ba357428685e1168a09941fa83f705f60bf435983509a0b08bc0e181cf06a703cc679422f845e341465b43518c0e004c1a8835323ba06540bc4d05848e3322672c22f03a2074c65f4c9381c61a7407086230ca6192c2e047e9859e4a02362c1c703a633ca117c6c5045e03841238d6525c233f2398c8090fd21922362c22f01c233ac9708d18845f3394978822f0d8a343c68b46c5a5e2339411781d701c60384329864b0d3a344c96193650d8908be0e980f31a4e06cc07180d500ba1a7c34e822f0e62324c395872d0fe21f7c365870f0df63414121822b044e335c6a380890232032400a844d068e4d3a682c15701e606cc071805d0006001401c8143048608ac6a380c9097a111c22692e91a85324e0ab80f30366078a398c1d31a1e354c398823f1a091cc66938cd90112055c07981b301c6035402e933f268234ac0ef9293054e1cb406487df088e113422886ef25e63542117cd2704861cc466b8cd9065608ba398c1b30486055c079805d0112046499b93290e22063c0c987df045e1bec398823f24ee0cac64992d91a094bc667292f11a314db608c808926de05da978c1d7026a349c0ea815701e606cc02e869f19b60464978818f26da077a672c321062e33949ba92f1a5e21c2c01c803d192a341c96c9373848634f2385cd2719b604640eb813503aa055c07981b300ba1a7c03b86df10021c2c9b1530d81c2035434e81f503f24c32978c3af26e6357c9788d59076e356a978cd2719b6046404481d7026a07540ab80f30366038c067805d26ee050c38588010dd24de423b841108624bc464a5379832232aa9bbc69f1b094dd6693831719b604640eb813503aa055c07981b300ba1a7c0c781e126db4db43955373877a356a9b8c43108ed4dbe34f871d26db1fc4387936382863616258855c99cb0c8418b8d188c1b00e4306422f9a4e08bc1238ce4845f06cc121815701e6017404493370e221f7c37d8731045e08fc93b422f845e08fc12393628c1b064c04f422f80ba055c0d993370e221f7c39f87310df6022407980e3019e038434e81f9054e032411785a705aa188c13a82651b0a18340e98d66a4ef06cc07180e10d3a340c0fc82a70192) (q (ReplayFast.packedGroup 6 0x346c17d93469a3711140b6808900ba117c6ae834f1a3632f42d68d649a371dec3be88030fe21e2437c83f1019210541538d11992a0d4c6964cd981924acc0a1416d82da1a7c0378cd90ac5342e0da831f19e533f60818c8c99eb1a7c8f8929f1abd33b634f869d19d702542074cdda4e2039a3bcd3550ef133660b6846108b2333e355862c87eb00e41a7841501421bb43f8877d07e9323603482af01cd1c6e1e484648d8b194c325869d0d891c4634f806f0882158a366c8170d691b16159936487eb017434f83f48c1f1a7c2b143f5877a36141d24353855a4d320b6c16d06a6358c1fa8d2319d6002a1fac35307ea090c6a343f580de0ac438d831a86a705b403786c507ea0d4c07980eb01ee183c15d8cdd00150d4e1a9816d0d8a0fd466482a9012a49cc0de808900ba1a7c34e80c90dea1be440087f10dd21e4c3be8c8d001634f46ad87111abe1b343074c8d82da49cc04481bd06a61b141fa8cc90552017406486f90fe21df437a88010f2601bc1578cd88d9b09e422b8d4919150fd63628ccf07ea03d407580f70c1e0ac464643f582da1b146678cc9012a1a7c34e80e5081e0d541a3829f24e606f4044805d01921be43f8877d07ea0ac467686cd0b5e33ba1fac16d199201746ad8d1907ea3562667c6c500de333c07980f501d603dc3078c8d19bb2d1494f8cf8999f0d4c0b68cc905521b1493981bd0112017406486f50df220043f8879319ba333c6764cefa632345a667c77d00de1c4411d8cce99db34741218d4099bb05b49398089037a0d4c66482a900ba032437c87f10efa1bd440087930d8a01bc66ccb45199e01bc3888d5b06360cac6a74b45812a1a7c34e8b44999f01bc18f8d5e8477115c11d4b4588ae044437fc6ff081d1c4602e83bd012a1a7c34e854f074a11941a3841108190d4e03783531aae33fc69643538e220d4c15b82ad26e634621a9c71102da3324362806f06a62d1417d82a505560c6c689832b1a2d2d1634f869d012a09cc019840d0822103c22b81ff04de09d493981bd0112017435580c90dea20043748c8b168a4d3431947119a5a1c4469682b11981323664892871a890d4e04a806f0d3a03a407a80eb01ee0d4c139802501ce115c6a2934d1939322e01c80a2968b323411f8c8a8d8b14343628d5d05760ac45a24c27866e35425a2cd1f0486350a0b6c16d184e2d1265ec44300ba0d3c65e4cc380ba32f61de83a6968b05b45a2471b8656354a388c06f063d05b60b6871101ca035c286871b0d3e1a7465e840b084611c458f8cc31ad20f3c6ba4cc387860edc6b646cd80ba11443668cc2992303d40758c90998701743be83a7076e346c1218d3e998334a41218d10997b0acc6a1824f1af508ee34f869d047532663558634990f49c491b423b812a103c013869f0d3a025411d840a8e371c6c5a28c27857e358a5a2c06f063e358a38dc17102e6022402e816d08c61c4414f82b3057e0ae43078d2d26d634f4075803904f24b4c04f471182da116c037869f0d3a1b1404a840b081e11cc37fc02701cd1b16286806f063e35720b6c0890d5a1a7c34e86ff012a117c205840f08220d5421f80970d8a0a7c15f860f02da356a362c69d0dfe025434f845f08161ab42078355087e009c362470b84ee329a37fc50d00de4bfc6ae46c580de1aac07386b3820618d211dc47301cd08be049869d057209cc019869f08be103a0b6c0f7077a4a8a037cd2702da03d407580f700de335c6438ce3250e18a467e41759a8218a46b8406f80de05d4117406f845e071c0e281c302da03dc075806f1aae08ec3598d2d0caa192c26b869f0d3a358c65f8d671abe325425e92870d8a309a359c22f038e07140b680f701d6183e6b18d5f192a143435943539a6e323c69a850d250e34ca11dc22f038a05b407b80f51abe18a469e422f82da03d40798cef045e343c678422f86a605b20eacd571a5505be37f80c882db05b40b78175838a356a0b7c16f03a605b46ad416f82de08bc69381d51a1e05b46a7416f82da073c6ad416d9a4e01bc6ab92ad036601743858cd902da339c66a8cdd055203220b6c70b00de355c34f869d02ea05b40b78b450c1e074c6968d6704761b162f08d5c8c1f1a7c0ba816d0d3a05bc5a28d0b0e16349c329864b03aa1e3430585bb168505be0ba816d1a1606cc02e816f0c1e074c3628c99197d183e0ba8d0b19b21c2c693806f1aae4ab40d9805d03aa1e3430780c905521c4408c8cb88c1f05bc0ba8cc082df05d46858cd90e1605bc6a681d30e2232f20bacd0b0e1601bc6ab869f0c961a7432a81d7038a071c6728d2d1ace08ec65f84d7097a35742f0850d184d05b60b68d0b19b21c2c693806f1aae4ab40d9805d02ea1c6c0648ced0d3e192c34e865509ae0754307878c8e37342c1178d2700de355c95681b30dee200c38d81790232333c65f417582da342c66c870b1a4e01bc6ab92ad036601740ba8cc301921c44676c1d3198f34b41548d668e2301bc6ab8d270366038c06a805d0d3e1a740ea878d055233b465c8d37097a14346828d330e22103c3ef834706aa1dfc1d283b71a5d330e0d9869f0df21fc43878cc10a96074c3628c931b0a3412660c6f510021c9c685822f1a4e06cc0ea8d0f19e233040ab8d3b03bd33066858cd900de038c07080db01aa1a7c34e8cc70a1a330c2078cf506aa) (ReplayFast.packedGroup 6 0x1bc0d980e3258e1b1464b82fb1aba34646648d5b261a0d3c2d7807b197e04640ea85e11a5a344499f8d070086005436388030dee1dec06492bf01da33920eac64b1a32038c3628cc91ab616bc32985c50d5a1a740ea8b570a1a05c46b18a2d05fb071c0d5407b9a32038c3628cc91ab616bc32586530b8a1ab434f81350386324c679850d03aa17846968d1106a6064c0d68a1880df002c639806f01261a74156807b04e505ce088816d88b2039a03dc109004a007403c406f8ca6192c34e807b00de33ec6ae8d191a5a33242f085c51ab607542d7817316ad01be66d806f1a9d01ee696807b19f6192c00586530d3a17146398d5d1a32356c6648065021216bc2f082fd03a901ee66d807b0c961a7c32a86c500de135c6ae8d191ab6358c65f84bd0a1a2b9c116861d184901ee696816d19f601ec32586530b8a183c08480670d3a357468c8d5b199223242d785e105fb2d5c0b88a2d259e01e203dc07b0c1e019c387407b9aba192c0b68653255a34b4307840f0b8a4b1c22c844101a60bf434e8d191ab61834664834f0b5e03242f086f903aa2d5c3f881710efa28b41d383af00f5103e6ae8d630a1a07542f08cc882db1b140b680670016103c63287070291103e230816d021a1bd420781f1066e354a37ac10d184e07c2207d2ad081e200c3dd86f48e1f47fc96792608e0f006c93046f58a1a110403385570962053a207c50d088218a403387890c1e357c6ad834f07e210542078c948c1f002c639416d8d8a18a417e816d0c1b357c07d8cf281070144041440f809a4bd217ecd2d054e34620b6d2ad02d905d62868d5282db110496380c90dea20043c986291abe356c6b283bb08d501c609787df0e0d01be23086c4801701c4005806f19fd002e005809500de1a7c34e8175031a00c420780e505f9002e038806f19fe002c3aa816d00e20bf415b82bf0c1a1e3466085e10486347a17ec06f063e01c20bac16d0016335c1218cd082db348c038c00b00de017434f869d02da336c40e80910d9206340ba802f0062044c3078d5d081e10346ad80e50882117c22b845d082201c41398cc71ac6022c0df82fd0191183e0058cdb0d3e0244037818d004600bc3aa935f1a32355c69685e1238233221fac44b1ab50bf602e86f50df220043f887930e1e0bf466283f51afd18366a18d290bc2352a0bac06f01e603d495c8c9082db002c3aa806f00ba1a7c34e816d19b620746648091031a4c140188cab02a605d404582a90bc235742078d5b0882115c22e860d1abe358c1de81bf196105d603882ad1a5905b6005806f0d5a1a7c15986290c1a336c6af8091253606340118175001620746558153260a0174220845f08c235746b18d5b069e05b20bac17501cd1836005806f01e603ac07b8cf9193a332c67143f5897a34346564175820604340d8416d877a12f403b83a502d74a9436f4071801601bc34f869d19b634b404892bb0319002e037816d001603a407a80f700e205ac6488d45011e217415f845b19b905ae038800b01e633c2038c00b01ea34f40b6800b02ea05ac66480f700de0fd41578d5f168a35742f0869f0d3a01c44c043f5a6be34620eacd1919921a7c329864b0d3a17146ad85af189105d600580f51a7a002c0758d1082d705ac314800b01ea34f20b5c00b01ee357a005c16b02ea0fd4306800b03a9183630783f58c1a05d60ba816b02da35141fa871110bb35040058d131a961a7c329864b0d3a16bc2e28c49168608fc42e82570bc209746a18a9b250e0a6242ecd29056e340a388c3f50c1f01bc97f43f582d634f20eac24319dd05d62318c9902d701bc16088cb02d6183c0ea817524e61c446b941d58c1e1104157845103aa2d143148c9683ab1a7c2b18d7e82d7232c157806f02d60754685929f19ea353a0eac8cb055e01bc18f8d5b11960abc037831f02d6232c1578d5702da0224037805d03aa18a46af41d5998e032437b88030f1234b46af8cc9168a359c6ae416b91960abc034816d011201bc34f8d5103aa342c94f810d1a9e039c047809510f6356c64a8d5d02d60fd20eacd3503aa232c03782af063635440b6869f0d3a355464382cf119e097442e4d519aa2232c03782af063d359e1a78cf683ab232c68781d49aab1a7c59f4d519aa2118c6674d5188c2353c69acd351ab5353e0de8d629a6b232c6ab816d0112017469a80c91a9b1a7c34e8b3f187e097c6964d35877a47d2307c441088a183c69a4d2b8bc234aa6a4c6612399348e0378cbc99e301bc158831b06564a7c6784d1b8d3e1a7461f860b1879232e03788cb197b0ac418f48cb82da01bc65e8d5f0222346c22088ca9a3732f46af811102da01bc68d8d6308b2232a68dccbd1abe04440b6806f037a346c465c6291ab623266648d190d3e194c325869d0b5e171446488cb18922d0c07382ad1a5a0b2c12e8a9a9a3732f46af8d190112017422b845b1aba356c17d8cc9069e16bc06486f90fe21df41d383c31ac932f668d87111a32346c037869f0ac605b4044846108ba356c6648d5d0b5e0d3c65e8d231a8f1dec69fc8030f1134ee04982ad01cd102e04a840a9a37346c6ad4d35888e35ca697c2d101cd349e08681ea9a4733dc1f88d2d082a0d4c64a4d1b8112017422283bd1a361b1417d8d63037a4d1a68ec44508d5346e1de8445011201746b18d19037a)))) (q (q (ReplayFast.packedGroup 6 0xf548704cc1808607dc65fc09f2642099265bc13109b6050a658c1c525f20c52656c10f03d532ae354876d0649328e1ac83570cbd32760de87869917322c8574c97857e0c72645d27f0191320635e869a98bb043c23b48cb837a49d240ac0892545204607692d48e3703dc38d480f888e11aa406c54b1a6120260468cf6900f113495f4803822e4d0a400c08726751fe60db88ca8fe306dc68247e5888a330a3f1c08719151f8600591f28fbf0f4c90f407780ba01da2cbc6630b2d1666331859882ef02240bb40a3810e028a053c087014d0996045826482f302240bc417b811205ea1d4c06307510e9e03183a6813f021c04f43f3811a0fca1d2c06307490eb603183ac8757018c1d5414580be05120a1c05f0285050602f814087e302341f840a1810e0282052c0870149126e332849a893f199424f449d8cca127224cc66509310fde04683f68d0f1984343468b8cc21a2a24bc665092d166e331859a8b27198c2c945958cc616523dcc7f90f711f4e3fc87d28f571fe43d5474f8ff21d3a38ac7f90e291f1e3fc87c68f832024403474590121d12365c7f10d951ec63f887b08e0b1fc4382478790023172361c8010d851dbe40087868edb1dbc3b6475f8ede1d7a39bc76f0e6d1c5e3b787168f4b1f043d247258f821c923eec7e50fb91f563f287d48f231f943c847c98fca1f2236ac8150da91f6640a87d88f9f20543e747618ec21f8a3cdc7610f351dde3b087768f7f1efc3f0472d8fbe1cb2363c8030d8d1dce40187728d532044354480b901e1aa2403c8070d51201640286a88fdf203435447ed90161aa2324c7ef0c911f9e3f686488dab1f9c32440158daa0052367c6cf00291b2e36580148d8f1b1c00a46c38d860052119c069046531fe0e292fc8db319ec36c4c7d8a8a492263dc0932461101e04a8406817f023c05f40bb811e02ea204c0950811103604a840c8bef1a742fb423780d208da11ac069046908e6034823884e7024c139426b812609aa136c09304d909be049826e98f3024c8ec4271812609c2293c69f0a4d17ee34e85fa8a531a7c294452b8d3e14aa292c69f0a4905260338148829f019c0a7408180ca020205cc08f017102de04780b6817b023c05e414d80ce05320a5c067029517e634e85f88beb1a742fa407d80ca01f20c3c091030d06160488184831702440c5452d8d3e14b20bac3ed02e931de33d925098eb013c8fb41f380a207ca637c069236d31b60058c7e98d7002c63e4c69801631ea633c00b18f131960058c7698c7002c63a4c61801631ba62fc00b18d92d5e0058c6a968b002c63448cf8016319a3f4c00b18c51e3e0058c608f1b002c62f47418016319239dc00b19011bde15f92d081931fa485f91171fea43fc03082a3011207e43c79037036a03e43c68eed04f2064c132873b0e82200c3df86f70de2032404f8037007201145ab8e408f1b445c5a2878c8f1f43fc0fc8ff50112445c1518f5b0f1e3bb407782790082065c991478f8f1e019c4674c9582c60782649cdb1032e3662648c58100691d1e3f28746990f0cec3584c73849e4382638c06703860522624c2452215309e27b867d0d252336466819303223a1a612c27904ee3b0a5a2c04d00ce4bd23f4c7e9217e445c7fa90ff1f7601841518089037607e45a2903701f20d4c77682790326099439d874110061efc37b86f10192027c01b804516af458c8f69179088a45b25a2c23d145b0bec84148cf809a4982466cebb032e3cda371c6e30fe21cac0f047e9a17e1e3e88b878d8486390238fc5630aca12242954719a64e1c7a18cd111048638ca0bac06f062e1fa40ba806f0f1e1e3418c8d1a82eb1c643aa806f056205d238cc06f1a1e1c643c7c06f05620c7c07186c48e3334ac3c64175863e074c687817487eb1d843c7418d88e210da03cc8010e3101be037809100161a7c03c81c1031a008c00d926118e501e6037800b18e61be403286ad00f24bd406783f4919704540a8814091930fbc5ee487b80620e7a3bec00b18e11be604886ad0d3e328a1fac1b125350d4602f8061196d01be66d806f06a20fd469e800b18e6041c6ab8d2d1aba01a435682fb00f2341c14b804d259e014413b8cab192a1be46ac43f580160fd463946f9887a065c20b899c87eb01a41fa801d046518360e180e687eb043495a435180de355c956860d1aba4b9469e8cf301f206d40058c731aae0d4434e82bd07ea356c031834f01921be43f8877d1932116c31185a71aca0e9c1da92631ab11e260fe82208c1b01bc6ab80690016194c325869d055e18346398d5d1a5a33242f087891ab616ec6b282350b5200740fe91ed1a0e16846ac858f18ad1e26667860d8f1201bc157869d0c52118431185a71aba0fd46af860d1ab63594031834f07761de41d3485d82124a0a3c4c06f1aae4ab4034800b0d3e1a746a78c731aba34b46798d6302121134286885d1992331c2f088cd1ab6359c3c488030dee03240769283192921766b1844d001631cc0848d5700d218a46af860d1ab63534031834f01921bdc401878907e2104c6ac805100f11c3e04991da80df01bc3878d18903b0ae4311471180ca013c03e470f9a7a09146b24707820e07c237dc1c303e11bd637d80c8881f01348fe4353809a019497a42fb809e47f2037c06f19b50756027922680f70134913406f8112) (q (ReplayFast.packedGroup 6 0x32472086e300f635de77680ed206d35be79b80ed1d0d1b8e3718e4105f6420c120917c8e7f0cdc0f643338dc60ccc39f82472215339619b86fa8e7f03241998e190dc61cfc120910a997f1b041a0473f83aa41a2199c6e301921cfc6b78d77054e07e4199824722ae32fc067832b266932fe19582b105aa09d47808cbf031e33940c9904c99cb0cac6724d7d888e1e1a6bdc067039e039a199c1030562002c11f8d7b06660cac83d92d9052a014c8f180ba9af7091c98f908a9aef091c8024d7580720f2420c80771ae74ce40504d7187a601dc373879b08d535be39f8d678dc6091c8be4d4d83a2052263fc19303c128b692083228e7f1b8c0648a2d0e7e37640848c7f1ac63e1a63fc109056231fc08482b1054e07e404580611ace0b5413a826525ae4d2c6b78d4d200535be22a8447200e18a48004c7f836e3f841988ff318fe47f46ac80af05a9359e1958ff28e7f1cfc067810905620c6c1958e328e7f1cfc6aacd0f1c651cfe6aa873f1ac74c1c6afc01b23f51cfe6af81f9054e34d439f8d631982359a6b6c01923f535a62ba859e9acf075483d4d63832640aa39fc09705620cac16a88cd04ea099439f93590e5a1bc40f08ce29abf025c6acc33105620bec69e4d5580f6343c7744d35836a06ec7c74a2d945a3fd2689cfe100f63aac68981991e45344e66081d51fc928b637180c91a2628b469a8e41054e33040ea90829a6b025c4664a2d9a6a28b47204d5385660b52516c2a7198228b269ac1971eb5344e7208d351dd9330e6618e408c1b019c3064cc3881e3bb2371c0c91fd6425c6a08e0b1a263b4485f8d531a8a405466182a921c606d407580390dc63562661c0c91fd635047058d131da242fc6a29015036a354c07580391aaa044486d8cc31abb1b8c03b4d5581923fac6a08e0b1a263b4485f8d5301d6351480a8d5d056200e46aa8d5d036a354c15880eb007201740448d5921c60b5413a809f0dd21e1c22990d29abb0cac8574d5b8662333a6acc0770c5243841ea90da9aab1b84375935d013d354e0c78193202a04346a14d5185524b2a6a7c2d51a3f039423b4d139a82382c68f80c9020642fc1588d4f20be4b640298d129a9f09348704d4d83a60c526a5c5430d61351685780c9066e42fc15881c50629350e1988ce49a83032469a90af021242fc19582b105aa3504107829a9a83075482f4d3d85360b5269ac07b019134c632d82e69a5b18ac3584d2b8562074c0b94d13852a4c7c05d833323c534460e98c489a1b13cc24087529a0f0d241d243198c32039a064c0c90632444237bc1cf00ce1bda682c1e101421bac394431981920c6487c4cdd99460e72663c5370d51312615f9206902b15d42fd454d8e0a1bb218cc0c91fe620540fc82a30a9a09e4132935901de022c03080c9063206d40c98d130dfa32fc0228e33228a498c8a98445229115360648cdd1dd103260648d0d1892427c879927f0a9a341a2b3c07902f1153676f909f054e3fc4810819301da3304839804f011201847a880410a9a057c8fd807f2252042c1ef9127223a448c20c84451021153684f82a7036a045c839804f01120184663929d00f21e1c0bc854d02863ea40e7926d23f5153628384410962153489581d30acd330613e8cc099eb33d40974cb794361c1495b8cb700ed32fe01c80eb197d312668680c9102a341462482a31fde3aac0fc8f2301f206640208d109893090c6244d2982ba3d3268dc117025d312668d8c489a4710640504d1b9a36348c6948041048a3de2691c1f9036a022407c82a300c2344c6cc8d231d32073c983814f1d0e006c089815f1dfa131c77f8ef708a24b2c365834924fa3bd2694c2451e01348e15181f91a2605447434d1b83f206d407c82a3048a3c0413c819304ca1cfc39681e09a33150c2544d1381f2064c688c279197d341640a82a31a1a03246828fef1d563f8413c80ef1a22090c6ec4d1185f631fc7f2818f1981341640a8319203a341417d823d20d120567f58815212d34361a98cdd213e341e6838e249a170b8c32f46cf828648643674d07848e44b266ec35319ba425c682c2431c31340e06880cf063533fe024812e99f74bbc4024cf980660e6a66eccdd06a6090c1228e6499ef48441104cf5a53a1c0266ec8151fd5335e24a813099274a3c0f04c7382864d6c0bc4c2588823dcc22384491eee3dec0e98c72863320540fc82a101920c646128ebb04f203bc13293590de2338a612c245048608f40fc82a1184a3ba47ac827901de065c0208cbe984b0a84612826526b21bc464980ef1e01324e64991fd05f631fc01b8cf51d85309613c8c2505f6366218cc24319ba335c207831899eb063c04f4cc999920522679c10103e133c602791fa99df0d241d34ce39d7623346718f36992736646498ce31b6133960e281e899c7010404f4cdd86a637a266dc4710c69335e1968101199f07140f84ccba4261662664c11f05cd322e1c292330b3d31ce15f80e6902b322c80a881518e6382a663c701025d001e04f800704c9205607c82a106a63b4413c81931982417c0278cc700fe47ec067810b21b63d1c1d7815102be3e7c86e814f07be131c86690df21a6106440a4cc786a6331a0efc1b50dde1cb40ef83210629331e07c8ed104f2064c7a381170082027c3768705025d192636d8648998b041421880ba9987) (ReplayFast.packedGroup 6 0x23c0488cfb0a8206a4196917921fd47d63f687f71cc543fe04a8093118e43fc4725179812a0064049802b22f147ce1f7850ea3b30254048853d23b147b633c87eaa3b711ec26f8498a1ff09741f790fea3b3120c2954cfb811e02440d74cd3812602441828cd319f547363ee875a9fb31fbc3e485929e37023c04980911d423f640cc8f1aa383086c14d51b785e2454c343517b90261ada891c30b224545e640a85fb044245b632d82e8a257023c0488f1da2563c728aac66f22a944ae8958f31032e3ad28b1c7570e993c7678e8fdaa2ab0bc491f91538db61ffa8a4c09501224516244852aa26f19f434b512d805203540a44e999d321fb27accf59092d3c7678e81991d4944ae0c881931d013af60cb8ebca2530abc88b512780aa02ea891c60104ba201497782fea23b082c106865ea22f07f411a43f788960d3c1d68d4707ed4446086833705a9442e227834f0b5e0eb2879c08d089a1e1a871c24f216d438608182910175437e0e58184a1bb19c435b50db821a434e0e280e6a19b043484fc1c701cd425e156828f211707fc1355083a3aa1a1a456c06709a9226e2b68598911f226c447836b1159226e1b683671135330620a84131d05190666083a485eb4c44288401587ea0052176c2ed0c820bd283dc039082a0282839c50d07e11bbe93d86ef014141a665d846699af012466b505f81260adc0734703879a12543818076a097045408c8e748e071c0c09850418246497266cc05f19b1408602b8034a03b114c2d483a6a02b072408e814aa00f040c05d5005a37e472435c50038a8e02d40d85001a38e1ad2587c9c706222c3a7f9c56b0b291f3e3e787c29fe305747224fef8d7e1ac27f5c6bd0d293f9624485269fc30b3c1a24fbb8c961ac27d7c4a71f5319642cf4fa78906129a1d0c30906050e5e1cb801f07413e7e35e86b09f1f041405d4f8780aa10ac7bdc35507313dde349864d0b413d6e32d85a29eb31e944054f518b3e19343494f4d8a7a120c2544d598bfa35627a3c79f0f8a164c32184969e6f120c2564f2384360ba2781c21b0b413c061c48eff890212aa77ec6590b42167c02b835707313bee24084a89def152c2934ef58aea17d2774c53f0802149276fc5770b3d3b0e1c4859e9d7715e401a4e998f421262731c669247d38ce15b831a9c4b1b043584e19871e12b2705c5790aee00d26f4c4830a4934be1658d2e9a8b14c46a24dd9a63a0c926e4c52f0d61361616786349aef13e49284d6f83fe09b26acc08d011635626adc7f7247d35662b685e89aab0b641834d4588fa144a6a1c2b719693506047810101cd34d629f852a9a53015405c4d13821e07ba672c6eb0ef505b60e3810f02d9051602f84bd100e486c0a24ccf8af617d2661c03f076e0e9c660c16b00ed309678185af1ded233602680b890bb156424485248de3072408e81848dc7048c0c2440f839205221b2c22105be0b9a199c0f1008a106405140c9830a06240928524800f1bac96b800680f70324199807b06ca38642078d292039103e87c83651c323d340a98fa7021a33921b2c365203a04247a691fb02a2006c7d3930721fd0d96084840f1ab243fa03dc33301921bc4074807b01e60d948158d0f206d0d966678d431a2507760e186e280f71bc40648cc300f637647f0806501da2174755407b99861bc46a08333019201ec15381f900c230940ee836507c233021b2c0e900fa01346c241dda4c6075403280e9011621744668d6f035247ec0408d77022e00dc158832b05aa09d4314847104ca17e42d2873d145227f44f086cb06ca07748204cc399861bc40748d350191350e0e186e3226d34d66ad91369987032419b86f101d21bec03d86f101d20ccc06483371a6a330c0f881c51c8234f61f080809a6b37242078d591f75330e6618d351ab2398c0aa8db09a6b3d6c0aa917a9987025c2078d431a8901ee37880c91986075c07d8e2500f63982661c6f1019234d437880c9198638cc1a98d54998703a419b8cc301c2071472081d5081e34f2661c337266a330a6aad15301e23ba26a2cdb1081e3a1a69acde900f63892661cd4501e2330a378cd350de20ccc6aa80c89acf074c2b24c918b0632426b1c5070ab935566b18d0f1aa9358e7ac815d205535567ad815d206d34d606486f1066634d468981c3250a44dc69ac10d199f0cdc6678337021a07c40e18f5b02a63eea689cfaf02a63d6239fc0e103e11bc6064873f0de23092671c5450d6130966aa8e408de3350415380c90de230946894cc19eb240ac0af9154984b019442e88cd035218a42fc8a228de303241998d41054e344c0ea82a703f201843788353119a3302378c1d502120194045885d23f6233400c80371ace0ac41958d6305aa34d413a826525ae4d649a586f1184a338c04f81511d311cfe6a080c9021a1cfc6ad8e409a870554731473f83aa0a9c39f818f021a103c6ac8d668e7f1cfc6a14cc19dd2330483d4d43821a350c89b4d679dda33048414d459cc204342078d5922f135061998d411c16351480a815d1e8d1b8e19881f086670ccc37180c91ace03cc94f8d0f2055360e65183989acf359c371433d867a1ac26c0c1a71a591b8e19980c90dc636046878d831b09389671280ed01f63bea712cebb01e2412a6c2cee901da40aa6c1c0e91ab536061a98d549aff0ce435846e38666))) (q (ReplayFast.packedGroup 6 0x3340f8887708c601940ac8def209e0fa48214cc38692330a8d9c23d047e389a821c831261e4c348d94877a086413c43b8f0f81be036c03385651e1e158a987c8311176138c44c530d80ce120426951b3916213a444c504f81be036c33e8564a08721dc8279043208e457603490e7048e46c246cc06900ce23647d1504f80d2019c8278fa310ee31dc8acc86d045a236a414d30d1051413e82184b710ee411c03490d7048e4692823c06700ca39ac6e784b71cb9410e033887709aa22ea7e5c0df01b6019c2b285630cfa3c3e24484d29c73037c06d80cd00ce38e47e5815b02c63ed47878f8c9f9738e406f80db019a019c8ae8fb302ae40bc787c1f10d7e44dc2b24e3981be036c06680651e1e07c435f91370aca38e2787cf0f00ce0194447ce3702b2370243bc83110ee223c7e54fc9913e3f246d4806700ca405e0a88dc09f93019c44f8f0f80ca378244fc89f02ae0574787489f9e5e054c7c64893a3c6213a447c0df01b6158c34f856509ea13148ac8feb0d2246cc91e8069004e005c1cc93271f92413c8239043202e4c3c2d68893113e4bc44474fc980ce055c7e48898a64f01947348e591ca20ed444c51b38d3e037c066923d08ed456606f80db0aca131406681f120ab0bdc7f54fb182a63ec27e5c0db019a4154876883110ee3f2a82ad05500ca31b443b80df019a456423b91a78d7a352a82ac87709fa19f47f588771062469c7e5d1b31f96055c82a4fcb80ce3f4c7e583c3113146ce03380651b9e46cc6f751a781b603348764877906213dc43b82f7234d46ce0a88db6a34f036c06f856501ba0c748d380651c8d469e80c8067234e23661238fd290ef20c406d80df09ee159480c932310ee08b4436487781b6037c2b2806710ee236446151a781b603340ab82f703e2415280cc0db019a01a403380651c223e8c0ab90b5203243b617b81f0a1d7469c87590d70b5243b28d3d1b3234a16ac8d351b38b5a16bc8d953238cf63faa990d24726330c8c988c76d103d38ae11e8e2aa61f410c1e7904e9f933f241e18fcea61b08b441d53058d6215142a38398a1ab01a41e1824721a94bfe6ee82451bbd4036123824f201941560348065203237bc1239054a5fb0a3c16a52f98a821ac297acf551b4e091c7a052f3848608fc83752f180d24ba62b985c0a5cb47ec971c01d19054b86372877f077a0e940048076a5bf15040d852b986920ecc1d2527d809a4ae2811c05124f9406e811824320354b5607180d303e14b4e06980d10c454b3e21592c786aa101a28fc51f24b94b0e92d8c8282f714340bd46fd80be06fc37e52bf86ba197a95dc53f07f22172639c1bb023206440a88c72a57303fc03e474384ca1d0c3b0861490a7214c30a52b59bb21a2a959c7a10ecd17b622f85ed06ba10223dbc7dd0f6d4ab6033814b0052039a951c7f50f8a164a3a9c4f90ea54a6e1b592938ada164a947c1c520bd1e461898790a50f100421e52858ae6167a7bdc5a10b3e015c7bd47918c0e108604e87ef0f221082941c2e105d149fe05a8298a4ef0dec1c6803490f7006c43d52758c0a0c3c10882c50519476e02a80bea2f3381485590f9876e42b27f6c60b0b653b9e84990af0bc242e276ac22d216d3a8e83682809d3719ec43842818502220274bc79d0f5212fa669c5390256476a431c5a10cb60b92140c28110c623b245fc2110b35218e42086bf10c61a5433e88be91cb025404885410a51231e4638e9b08263a5a463c415082e3f0a431c4b11082036406b80d510c6157c18f88c72279236609d8fb4918f153c46348ab8056320a431c4b10d7e2104431869490e31afc34a486381b2035404a80910c9e1594296483583d60d02140c8711082218c41a88ab23b2212c4638661011e024c048853502e20b641858fed1d460a04354875f060122ce06b80d5063d22ae8bc8e251082218c41a852f05b219bc1858661012a024c42588b3115614fc463847d02e2334c47288150bf623642b4860523b9334e16c830b0c02334a455c841109622ac04e88b3012a023c016801901263b5412e88e5102a23641cf836d1dcd20d647888b310e20b643378661012a024c41a84eb19f614bc2a385411156231c23e927511ca09741f790f8a4eb025404988150bf623642b4836d0fcf1f9c939c7a5092d49c62a3843aa4c3182435b52318c2e18ba90fc7c123831fd43454841908241b443150ff8d521d7c9804867812a024c30185ff10ca20544335095811e024c8e0506d811e024c758c2cf05312106420888091e3023c0488545035d214e3df86fc90830bdc47690ff243e23c483680950126205406a80cb03d63ac4420885305b214bc33091229adb032c6b6506d91e243fc84a827500560064110906d0422213406a80cb03d63ac2836c09320d9425613a802b0032088406b8c8301aa0c7c049906704824252478c2f711da00ac13a8095011e0064049825d24620cac47288150bf2088430b92610b9e175447852619de209f48435231a43e1abc87f80d701aa48c478d4d5b9ab61fb276ec27d04ee3b72918c0d5019607aa90fd1791c49481e06c80d5012a02448a485650a5147de760827920e1334e12e8cd29e5715b42ca4f1b863e0d0a758c0931e363ac40c981971e553ac678d808f012639f40c88eb0a2f3035c06a8095063e01ba87fd0ff1156151c67d50ff84ea) (q (ReplayFast.packedGroup 6 0x151c29f842f030e3aa4411884503be0f3c1b18dfb0dda43b477c4dfb8076019c02d8fcd1bcf4adc08a87f9044e1b2a0efc0dd01b63bcc7fd90ed03be45826ebc0df019a0ebc23b84331b5b01946328d2d048e090c8924d9781be03341d7847719fe1f8c0348d971d9e10c486583cf21b1365e06f80cd08ee10440ae80f30076341267fc06500ce371c3f18e311b5a3e146f381b7022a05440a192b70e561c341d78cff1cb203ec0f0818f01f601940338dc7036e04540a88143256e1cac06d802303c206140c88dd699ff01946f380df019a11dc67f8dfb008201246cb84311c9937ee20886eb00ca019c6e3811500d2382402d90ed1b2e10c472684271bf6395c70b834b231937ee0668017016e01a40328e0922160a446fd823d1c4543b60cc90eca217033400b8293016d33fe208928b0dd601940338dc71bce054408a818f2216365c2188cff1c99463604581f90d8d442e02090ed81da02827c2cfdf00ca0cb471f4f7d86763f7a7bcc041032e04c2682c1991a09153602080ed0a9936be2cf8659095936b603287e31c6212c403280671b8e0ebc06d80cd261e396c2818da121da379a6d0c15110611f8e03287e31b4236bc0328dad00ca0ed46dc4f6f8a0a140c7b5c543090212b27b1c0651ec53da645b8e55076239a27b1ce2f1c613d560348f4f8cfe1702789c06700ca37141d88dca916f0eec99b47e18a96037c06d806700ca009c01186550c961a7c3f48ced24be135c25e87e1116d36c66e283b51ba136866d883cf1b423dc26e7d1e50a8e12b26dbc283014536ce8c483d5231936c63f18f631b430f0c1db8f690fc70ebc06f80cd1e261f8c6d083bd078611dc7be4da180ca0ebc06f80cd1b9e11dc6d947e380ca3c4c6db80670fc612f46cf83c31e2d1f8e7b58db71e2636841e18da10822114403480671efa3d2c78b8423086206fc7bc8e8f069e1f8c8858f850c52090c7aa47e381d602340348f4b01ba016c012877b259234fc37592cb07e61f8c15385db04ea09b47a74da180ca1e3c208845101b601a4033805b004636cc6cf8da5085e108c2188db1069e36e42d688070ef634fc1f885070a1a36840c3914d03613dae7898065077a0eec6dc4f1380ca3c4c7b78f6aa6ab019c32c864d09ad05060ab80f302813c4e1d780df019a11dc21780671e2601946d78c65229a3cd40ab8830a69f1a44282534d8cba194426b4141823205029a3c3bf0796393294bc0df01ba009c676929700dd4d0e1d7930ea347468c8c583d72319468e1e691a2a6830edc1e183c1232d4cfe1e083bd078646ba99dc6dd1911469672f83b31ca91c2e3858c5e82eb05d46334d9b9cc2105c6cd5001a05a0ef48144e2f9c760ed471745b1877a0f0c1e085b1234a236a2d8c06921d2126c47485b10b5e1a1480087f2a673394c1da8e6ca3470f3c8d15147a28e0f4c1ea91a2a28f46741eb919e9edf36bc1ea8f709b6f36dc7b780df01b63dc424d88e90b9a174c46d88d521ae15926dbc0650f1e0ebc06f80cd00d236dc1de83b707863df47b48f4b1f0611dc2088423085e3de48a388db0b5e170c7c24141832605026dbc49b00ca36dc0329339077e36e299cc0651b6a4ce499d46d58d0a1b543f9533b9b9e36ca006c77f25924864965800d02854ce61d780df019a11dc20880650a0a140c2a19137090212b42118db100ca01a46d28daf1b72451c2d688ef11e94cde1da8e50a65315b42fe8594a64f15cc2d048ef8b9a174c477530d8cb219342694e2b9c56384a408c089102146ae2b58592a34b0ebc06f80cd076e0f048cb91af236211dc2088423228e46aa8aec47703e210bc712514d9c4a3f7a8a3c34f0896037c06d85a70aca158c25885071c720eb22e1c6250d6116fe2e1864d0b7d450e2a18efa9fbf036c75cc0cd03e11ba637483cf076e453a374d1430786451a0a0c0870072028437686e9256e1e1c11581408a9b06642a64ea99d523f7c0cb8eb89d5306640c88ea8a26f12042a18e18a1af19fc97850558cd21ad2827c4010be9410e25885649f2714842b14e97816a10fa71ccd4707e1374e2a284ac9b1b0d3c1f84d8b8a7a1ac243bc8291b46361c0c98da0905320a46c681971ba520a60cc81911b151536050854d0261126e71c882910ee20c424d84f71132036c06681f12086406482381511b9d37be0328e31077638ea6e7c0651b720eec6d7449ba09e373c6f780db1c72033441881f11052136443b846300ca21b47c9889902ba13e41f288b106c222ec33c847b1d2e126a7c9c0df01b6019c2b28f929b9f413c033806501b6037c2b28dcea09f20c4436813b117537be06d887701be15946f7504780ce01946e883bb1b8d410e03383d5077a3f340ab9048a03301946f883bb1bcd397603a85d10746397a71cc2f71cba1afc34a867b209e20ec8a680691c7242d245fc605117d3f2603380651f913f2e09c81370da1397635f82f70d2a19ec827914d2032236c71cc5ad22bd37be0328def234a0f5472e4def877a0eec73748d98cfa4152414cfcb11b220a48ae48d9905201947e58e6a905711ec24b482980d220ac35f82f70d2e44dc71c8fcb0cf620bc414904711b212dc86b482b9bde21dc1e9846300ca410c986815b07d220aa986c0db019a07c40338fcb1f25410e0b188309bdf21dc231806700ca37bc6e383b907d222626f7c83101b6) (ReplayFast.packedGroup 6 0x3ec407480d826a2032404c44f1011201e031880690070574401480180722002689c207046d209e22188268fc707343f14ce7808243b2670c5471d2d337e3608fe099ab070c0a5489b8bfa226a64bc1d3192d103e08e840e99a3071c689422f811202346708cdf011633546ab8cd1045e339c329864b1cad3af634f818b00621a740c480e319d6072c037451f839a147a433c60710cd31e615a8c789d5b102c204848306aa12b272bc5af0b8a2372717c1fd1905385e33986b49bf713cc2534deb8b9608443028ff29bcb0abc11c4133892a04ca6eec1fd046d372e2ba85a087530d241d44dc5820a02f26d8c46103a6158a587cb0f06120c344ec4da18a6236826d6c36d1135368629c853713e931ce48188ff09ce24322d8c5b11d7a3f8a624c9670a6a240a47ac3bd1b2d23be47792228fbf23bc73487df1cd923be99f91468a3f049428f48cd80ca03fc62448c387c249f245ac0ff1199213e0ff8220908f120c293419d8a6a067241dc65f194620de2bf8034905f1b0431948278696104c1f84821824a148c92e404b80960f1c2c783728fc711747c947e1823a4c1a115c58107fe17d2112c055016d077e26f84e5182d037e301859280e719ac2b592a30d0d009e26e88ba8047180c8eb401780ce077c0118017004e0f041e18fd0804f019c0328dcd076608ac6e2401780ce019401187e903be0ebc00b80271b7636b44104027875e0f0c03380650fd208946d68f94802f019c01181df0fc6075c00b83b7077a0f0c0138073104e037c7e7806700ca1fa403486b10c4a3a747d28fd50b7e06642d7884e81bf019c06f842f1f8901ce1d783b70786019c11280731f8908961e183bd01bf019c7e74027875e0f0c1de806701be033423b8fce802f075c01181df0fc60ebc06f80cd00ce019401380170fc236240cc882f08ee08941cc8847094a06c2417c7e30046019c03287e11b1206640eb8847104f151c0d847e180ca008c03381df0fc220868238dca8fc3019403383af00e636c2112c0671e260edc1de8fc28047077c01183b7077a0f0c3f091930046002c1d78dad0fc6008c0a9882103be0f0c1db87e1044a04541d780df019a01a4417847709623dac282849b208a43440df845101e6090c66c9121055618a48cc405b8a8612b2011c7e303be016c3f0802302a2209a416c1a10171209e45a83af00ca3da42318dad1bf60ed46f240238fc208940ef87e3075e20bc0118505093620b42a593548047036c06680650046005c24084ad0a8a150c29e81eb104e061c05c8828905b019427a8f55105a20ec2cf883706d6172472a482f905e140a460c1430e1a4a2c09948938a6211f424b47e198e60ebc112805b03be1f8c06f80cd00d201946d0883102a622d46fd88930fc223044618ddd1bd616b447a88ef071e11da461c4a5229923060a980690b7e23040328f7d0c4a37aa460c153075e224c25288b50d61224e45a8027002e0e741cc934f112615cc9788f550d1e140245ac065252e233a449c06900ca37ec44985ad1c1a36b46ee4893916a04ac44947e18d1e0ebc27a849b0fc212f446188c10bae37ee0328e691b5a37c2461c0df019a01a4032838f25e211dc4618e690b5a3832417c82f093537be19586349bcf11e426b4da19b421f8a6e0c6b5239248fa639c7e31b4231ca682c0411a0931ce0ef83bd075e089402d901901b603340138017252e07ac7be8c730732324e25286b098e74a5c8f146d78dae1a2a3fcc6170b7d1d261db91928dd3143463945b183320644756422583be1ba42d882248dd3152c25e88ad117508ae9a183af01be036c0338027002e135437483991e9a158a112c7e304560892374c06709aa450c2a5849b1162139c474422b82aa20c2112c83100ca077c99c80650fc605446f68c6b00b60ebc06d80cd004e005c0f581f106764c1202dc7e300b63f24032877d03be0ebc03382251b820edc1de8fad04563ec2112c7e300b6054c7b1806500b61f8c0a983af0efa3f2411582251c6908ae06f80db019a4572112c05b0fc6054c6f7405b80ca016c1128def1c6908960ef8065044a016c717422580ca016c0348e050efa08942178d2d1c76091470f4225875e037c066847680e7037c066937080b701cc0ef83c3077a456c37483af03be0f0c06f80cd00b6455c211847680b7077c1e187e300d242dc1219115047e41f40338fb7022a00ec032877d075e016c046844b069e0894386913f0e9240c43fc81b71bce08ac965474981be03341988477192634b2112c0671f6e01a485b80dd019a016c363918d044e089487d8749051e06dc16a9031066244fa417c4bd105d375e0df8cff897a050a0efccff03be01a48568247229d36ce21185611e9a0e620efc3af19fe077c0328c651b5a36cc1968fde9b6745d41ea916e9b5b037c06d80cd03d611dc2a3914c9b2f36cc1e483cf233d324e06d80cd0a8e07ba0efccff03be01a480982472091208e12190d886c7124c09841df83be33fc1ea83630fc60574079803b104604540db8c929047019c7e641df83be33fc86a919e86c7077c3f180db0046063c0c88363030a3ff21b1c7e3031e33fc1ea882306c5211629f843a9047008c06d818486c706447ff41df83be06dc67f806700d23e741238fcc83bf33fc3f1815d01e600ec1d780df01b6033401184770822365c6eb8dad0a86))))) (q (q (q (ReplayFast.packedGroup 6 0x4e5a806c6692019507e187941ea8d313cc77d53978baa4e5aa33c31d057e0aec2df53258e8a1d928ead32508c93cae2ea8f2a9b5b198c6d64a8b8c0a17f45454f2b8d0a4754795546589d613744b954638f8a4c4c795546185f20b9aa2fc36d06d62e92a2ed1f711351bfe04a86fea8b719f427b9250a8b3151c7cf469989ee1a62a2bc3610b3151562b685e4a8a7484c9495451820e06c2a27c22d0b65513622f92bf19d51ede3db85e2a8971c543b3544989ea31da6d6cdad0fd94dbe651839a94f329e49b754478422295aa22c63503aa0f92939c36d24e543460b490d0a8870af496154418a964ceaa16d42d176e137c4ab543f81a615928e5d1cb247d50f60718476a8770b148da543988c2157aa1bc12102993e8e1168fa2a86b1174205543388ae102aa18d28b0ef550be3d98510a85b136c2748972a857087c17454298d2a1a6c33e84fca84f5034a12c055035d508e1b08892a84349dc2cf541f858a4c82a0ec1fd0b81506e3e086cca833117420454178c124d0aa0ac5732685504e15e8c82a82307fc9f4540f8d861dc41b95409a72650229cdc36727352f665ec86070bfe2a2a5eccbd90c0229c2a06c1ab035e040405d540b803a00cc1cc540997a614cc60354078a964e72a01d4030bfe50163008a76a8072fc43038aa2a7fb173c9fe53fba7f6262aa00c4e727ff13ac4ab53fd8bb22eca571c66f0cd62b8a9fdc4e917854fe62988c40a7ef0b1419153f58a622e1a9f9c45907f210da9f8c45d0ac9434629890d0a7df4fcc9f893eea7e72ffc60b84e1175d4fc626e84e7176d49964ac895d0b9e49929f7cbc309b630c26adc6611ab5129e28184a69b5f15146d753eda7da13942768bb6a7db255c2708972a7d7034c2af52e188164b8426b4cf3835633cc0d753e9855a09b29f3c131251a07829f2c38f27c70d5420453e181aa158a557caaf0bfe180453f4aaf955e181c5fe53df8c9e12843495319a6321ada70bc54f1c2d4f7698c92868a2705a428953db994a0f929ecc35d0b3d4f5e1aa840ca7ab052426b53d38c1218ba514ca290c0a26aa9e8c6bd0c3e16fc157c2af0c5d4f3e620853317e54f362a78c30a797310429a8a24a793150c0588391087d4f1e2a78c2aa78b0d8425653c3a3aa1a128fac66123e94f0633f865ea77f17f430089a6a72317f49c852538e4a494a9deca250a762fca9ddc45f0c6149369268324a7732fb429d8a1ea76f14f424193b580ae12b29d9c2c523d14ec630087c0a75f301c29a8a04a75b18241608632a52f4a5c26650838bfa420c94953ab8c0a1f02939d27325253bce1b58ef324e749cc3e553a988f630a29d0c5392741495e2a39256a74f12f466c47818f7e1e029d2c531187d4e8e301836d0f4d4e862988a148f8f1f1c3b3539f80ae0e729cec60b0ce21ad29cdc47d0f4d4e661b68f46a72f08448eb539588e233829c9c5310a6e2f8a9c8c60114b54cfe9a2933ea71f117c3164f1382123c4a9c6c631271716fc2bf8232a71314dc3f7538785aa18c2985c56b0cd64c2a75dc5a50b420e4c75d5345a68a18d29abd3570c694e1633e92509eb31d9c38a81668f4f19947ac47178f4e1c5c0b353838ba63bca9c0c4710c594d663359358a6db4db4204537f80a602fa9bec2c10c614afe1ad92bea6f71af43165379a64e4dde2df893f0c614dd61079326a6e713746154a798bfa29e29b6c0e501a64db29b8c11105a936b63e38daca6df4dbc302860314f94dbe554860717ed29e630085ff14f14db616a935ca6d74dac502853b17a54dae29b853913ed4da602980b897b7282c29d8bda96cf2d9c29d89d8a6cf0b0414b5365803e02e29b1c5ff0bfa2fb29b0c5ff0bfa2fe28e0c10501713cf67a391c09e4f3c9c79e81931d214d7e0b48fe4a6bb115c22f8632a6b7115c20453598b8e1a1a9a7c60300e54d0e33f85baa6830f8c02883e8a67f117c3115339a426165299bc1db13094c3e2a7850ea60b19cc2a792dca5cb150c1c884ac9147005c4514889802e2222970c0e302914a8e017803104e60394675515d81c2038c8ae529b83960c6a94bc6590b754a1e33a86b6a4770d7467552238cfe13326a2c75d1a8947de3d287caa3470d741aa859ea31b08340ff85a0a2bb09cc0198cea9fc73f8c40c515789ce2f028a6c6590c9a13328a3c385250944860e4811d030d442e3fa8686a1f715cc86d50ed847a16ca86dc67b0b754356246865e91df141426647df91de1f7a868c47d1a8a48ec24b50cb8a9e30b2823d1fb07c9406e2fe8b90a03304ac344501388da117c417500d8dba48fa2f5c5710c1617aa802c057087d3ffe1c3843e9ffb37648df4ffb88e20e141f24fe38fee32227f0c1c101cd3f3e167882e9f931f043fa8c889f8b15b433491d69f874aa414e4fb78fea1a127d8c2b90c613eb615c862e9f27081415a82729f0b07040f74f7d8c162d2a7bcd32b0d6d1e4629d87909ed719d48024133809204ca039c5c700e534160768d049ed303dc9704f63820e02027aad00d20353b7676e91f69dab173c76a4c9581e632520a2c1bf028936b62fe8dac91eb118c47a48cd811e23320cec30d0339077608681dc9b6f045c7bc4043808636da789c2af25c922de1e188b69df34d048d1417b837a05ea779c5fd25353b3e29f92869a4703c46914e978562436a72bc1c70ac935d60788d74901f) (ReplayFast.packedGroup 6 0x3104303939a911318246a4485b90b62224889c30f27ed2c1e35c9247160d3c3e71b9113048642ca76fc12f25161e525b1c0cf27d5142e3ab87310a160c02477d3f10a5505f676f80cd11de05f426c93ef0b4a12242a080cd011e167c326930d099a3c3c0e891e7030233ca0bed4b111de3b7c9e780cd0b4a15040478097041e014c10b8b6323ce53746078181092205f40d580ab03e12d8e5b1888896130afc31148ef9dbe4f3c06694b129be53942a380ab0b3e194c32d923b0d6218ac2368b0909b24fbca6388ee96130c5c32d865924fa023c584888923ce05f42b188ef09f6460c88c824f1c8905f60be938703552c2632d8659041e49f4047809716c6479ca26811d02fa158c47784fb16115136a26812696c7216c00b82c516c5513637d81aaa70f070c093523b8c9a194c21b923b289a03949c354e7903e1db49fb54e5a9be014ca5893cf019a4a147c780bb020653869698630a9bf03342d248ef8c9a196447754d783a2049aa63d30d03a2158a90fc661243d52c60668d68a94315d477a85fb03fe537a76fc0cd1dbd51fe1849300a8d70c2c98052f38aee00cc1ff92f2a7cb141426a5001a00237829e7c0cd2763086c2d253a9876a396a607c5410922060460791cba83214aa607c541293e149c204818124292e3ea3f93a9181d2e160bf852685eb4d7420540dd8c6a535c31740cd81ba4c9c02a808f28d609d406694e105ea005c44c42f5811e015417a94e296134604a5794b11eb90bd67c380cd28d609d466280dd00aa00c41bf835726f2449c30e80cf020618d435782f50aca527c92e940c85eb19fca4640cda8d609d466280dd0ae64c9c02a808f09b214142a2838f0702128489380cd019e034c08186310c6a182430b86ab27ca50340b493b1006a53740c0865f0cce19fc8e593cf16122e1417a8b8e9613528418586b7298e205c12e8757161153861c79127019a085ca5c54d9a9ba0b9aa35d46b29a6331493e94e0a8d703742b98055011e1364282838f07021284a698cc5224e033408186310c6a182435594dd0cbe199c8e58aa4a76300bc100925d28d65364a76515784364c9a06ed4e704ea023c02a915702060b5405d80dd29c92d8e5b18e6317852d8ea7b87f50ffe1d143b6828d0c020c8c5b15157a9ce09d4662916d0b3a085ca748f8729de2054282820f24fa025c31886090fbe53cc5e194f70cd21adc330881710321d143fb8c8927fa455ca7893b0a9ef0c2c1878b0aa9d3331402a808f0a8a0e3c1c09127281a03340698103006a18c40c092d3080e53a2584d301161153d601d8076a9e7533c5e154f18d460a341628b5ea9df09c4979d4df1de9387e70f8df725e6416aa76c483293d0486090865ea9cf015493e94d3198a539c08180bb071e1414a704e3187760f5471854eb8986131490854e7a9a6331402a808f0c6218d435794e706aa10ac22f91270bda4b3c06685a123ce0604a0654e98aea17ec8c694dea9cf534c662863100aa023c42d916d042e1674a6f92d3017653961bf94e3a9ba5182a70c7df14cd537e2fd861b04d545b68b685a0a9bb0b7c1708034a9b70e04a624cc580aa3312a60c489293d245648a93fa9c3f530470f54d98aba120ca6654d788b611daa6ac45908ed534e10d94b6a147446c7248243218d38a671490a3049e3842714c245048e38a2a68c2bd04694ffe9ff8baea99f19a48e554cd8aba1504295817f0aca118422c86309b8319a46e054cb8c7e125a17ec2fd19e54fee9fd8c16a9930c2499054c79ef25282a62d28305d20b7c01a54c3892e224c23d8c20a983092411e8e04a97f0c247fe54bd9c76445412190b6a97705f40d454b98a8a46f425449458a962512a5bc2f905d549c605a92709ef30c247bc8302a96b2e5c5bb84e716bd2c1e3388b06a96352c47de54b397fe153c60354b182a63912a57c97b0a9e25ca70fd09925e6387aa56c1a70d6152ae2a0817f0a555286a508b46a9531d3c40c54858cd25212a53c9472132091c70f54a58a8e10f2a51d25d0351528617a8b3ca93f1504292549d83e206a2781c5751e05526e2e788daa93323a44368ed511b5525ea2c8f9f0a82101aa4ac2d9245708b49155305823e134a82ac22d18a53f8e299930496bb12442934947848a093c70249459fc6415226dc94516ba13a426d8946928b2dcc5ad84e312892ed65da84dd176a13ac4a34b5d9286137c5ae4c03873e0f9a4bccc0309ba13ac4bc4bb596e613944a24915922a139c2758912922b298c276891492df455c5da84ed12dd524e18792dc95032a0426e84eb122d2a0654084e51229300e60184e512dd52461b59452a91f471c9434a8d8cfe16f248fca8d152a137c48f548d89a63534266548b87d24d048fd485b802e216a2f4c25707da17a22f1c56d0bc5522622f86fea46b153c91a4b7d88fa11ec5be523588fe48d2a2ed45d112550bea178804a90f0be417254858ce619d4577548385ee0d02a40d3110d6d0bd6339854f08fe0bd435a4ba386da0dac5d1547f88fa11fc602547d930a139461553b3861e4ecaa1acadf0a622bc2970d43525c151ee2998bf0a8f319fc32f88378afa20da0c6c383031951de2728968a8eb19bc9cb547386fa12b2a38c4811df612b4279946f80ae0e6ca36c03304411eb6339813b248e1eb425f546b8cfe20ea795c5fd04223caa9cbc56d0bfa)) (q (ReplayFast.packedGroup 6 0x95c0b4830287270e4c5b8c23b1a4603340d781b103823ae46918cfb16e22cbc11d8b9c96e312b432c8b70973b0e54a714b71965e12b42d1848723cd2cbe1c0848509592c1e59f85331651228e3038601165d204e30b85f68ab3181c3008b7087271564451823b1a46033476e8393250a4c9c10f82171b6a204c583843b24c62a942828c6b0d6218942df926b2202315412e8b4e96f719fc86a4813843e15cc4518aaf10b648a477e8f7b073200b455290f50d3e527c2a5850510260b8c41dc3172275204e41d8317172e199c6b0949287273b742ac88a31a4603341c98813087a10fc22b929890270e4c76e85591146348c11d80cd0b3e169477e85770af2087c83590f5250214ac048803487273b742ac88a30476348c0668813072645b410b8dc1160f419c2209298902708ec2ac8edd154a228c557885b21e23bf487a949f0a96204c18794e7160d204e5cf8b7b173a2c5c9ce86650616204a87ad119172d43c6914809506aa479c9694edd8ab2228c2ba90f11dba167a878c5750c2e17dc770cc790b7d3b762ba8d231dba4bcc7708815231a53ba770c3930d3a15d4066809529ba14142d091e7035e1f8c092811d099e1a0432f4edd9dba0e641aa94a11b953b7610f8dca90b7305c29b8bf28ab30334691939b1dc245b410f82170476398c3ff876d10b6419c2ac8dc1887611cc0d781b1038207c22accefd019a348c9cd8ee122da087c10b823b1cc61ffc3b6885b20ce33ec0d781b103821564914928525aa07c462e94e08ab3070492e8edd0a9653346e085590c1231743185067a0ce3b1494c50679ef615dc8354edda4ba479c247949e85073b748788ed70506419a835c40d08124a0490a4c63812a318a770c575273616842cf94a11ef6108c3188edb8c12533a762c46d277509de13b90f51dc209f483a42779d8a09dc1418eda9d8b3b1413c906aa7e3095c1d053eb88b215929cdcd230476033470c939aa79f032c06b82d4a7374c6c0d852d38b42169432d942b07314a6694c837f8aee0dfc2cf5299812a33ac94091e71d754a060c081ae96bb06045ae51d3855a09ba220c0e50881465615682b30bed447e84b85f6a19f0ab4135505198ba18d2691cd230a8e1abc82880dd021e18d2828cd230476043470c81f09e2b014403f4d239a46151c2a285410d5e033478a92852452037406794a29e2b1abc2a38d231f0e41442a385451e29414669185470d5e4c9c6e58f869f23033ca1e4f8781ba3dfe969862e9eeb443c772828320f13db69fe84e71e93173c5df4f0585c2528a691c23b1c3215042a285471a9e348c35780cd035249749149285194e18b270cc0e12531353e78a8dca9a4704446a74ca7a5a6354a220c0d305a908ee36080cd08821514358823b059e1acc955821d00fe183a11dc6c10a8a1ac434f869d0caa06c40f381e501021e3411d8c6118be01bc70c82f498bf4a04653827918bd08ee34f869d0d820b3494f806f291208ec31646ff808a348a220c6c1019a45b422086b104361a740d881e50a0a1bfc17d8c6b18c21e3448a827918be36d60ff82708dff1a7c325869d0caa31d416982cd253e01bc63586ff27de117426644418a8e11040f38db50d820b3c06e4db58882079c2a38db50d8203726dac4410a0a45b42a3852f066e0cc489d891527f650047828b30888345b410d85470a5e45b436080cd08824fec48a940116623c141a181a903960c7c06880e5057e36d2782c30b0cc2083c1608f1512de2f6412e91d2888345b436080cd043e01fc2208341068a0b3465a81a88883150410f85470d5a0b8c0d48505081e20bc4c586c10cd2398c3f991c708820cac0e586b7063e182406880e51b6b11dc31944418d820d0c16982cd127e3c5422086091b8236d4311928524520e64651925d0cfe072441794ae9b6b038c230925d023a20bc26a94ae888318b423b94d501c611048c1925d023a48a44178db5295e37047828e6b232a414487391a10b5603b46614f158aea3deca504def839649726dacefd08ee535407184d724ba1934914859e98c70d5401a4939963e139c598482f9b9a3ce46da81571e291e3e1168c128e1704540a146b3859e0a72066c0cd0d821c2c2a286b10caa195c256942b05d20e3c10d80bb1f1e1aca385c0cd0d8249f4385805304361e3c0f381a70a0a02ec3588c6b23ca1a7432586570d3e4fbc17384d3065a0cdc638806f00624d74675478f842e086c02986c1105e1ac434e88cf04e2317c2828c6b27f624544b7825d0d821ac46f7878f18c6057c24a8938905f1b042a380bb01a2033c0818f1a8e17033438581a7264e0334190927d0a82151c174865d0ca2196c16f82e11a26168c2828f87105e09d4167948d27de15740a68f7f1eea3db42258f489eff4e6ca578dcd9bda37340ae8f909bdb05440a98dec9ea7433c7298243223d3d267a48f391ea63dd47bf8061054606e407c808d05914e6e8978e6b0486439a417ccc529de449c2fd810325a620ba948c6c1059e0a5c1a18b45856e09ca385c6c124fa1ac4329877d168a168c7c3806f06560cb463081ab1f0e01bc34e9291247648a405a82710e154e1e2f082649bdf3e1c36086b104361df40378cc51bdd48ee019802f0d3e497494880e306b733b4037417d86b6101a066c0cd02fa151425684af0902140a88ccaa5061e50245f98bc3182e) (q (ReplayFast.packedGroup 6 0x17402f80631b8d53ee24193549b171a7c6c553e7822a06dc9f35091809a42427c7c0531f1d4f0e1ad835500dd4e0e9c184e7278553e616c82fea3e711fc8f948138af6204a6fdc4811bf553de30b8cce9d3f024c15c92f0986f06640c88e9e983f44d42d690a8932730dc4c984df183d44561fe835ea0df12dc3f84fdd857209ca79cd24f23753ca6794907d222a08f485b4f299e52092c12090989e5341bc122905a8f57150c257464786d2037a260c74f0f560bc432384c09d6f199429c87c09d4f3a9c0cb81911d6d3a9e75381991fb93c867908e849e333c6473d4f259d163c940c98f389e433cd40c98f209e333c640c98f28915722ac0734fb384863b4a01ec03d00ed223e447816302ae3ecaa79c02d073553c601c809ea9db04640a141738aea46540b954e9a23a09aaa73c45d0a424b1aa72c1cb0191538e22e92c686b30d641cd54df807201da9f1c45727c5536e0c28dbf8036536a6d3c1cd03092b6e0e8814e913322646df8da692cb25945f0813b15b5536e018839aa9b31064673804b299b1ddc37954c79e8a3cfc1208f609a7b042c69e46fb820e1beaa5ac1d123dd52c607d81e0a94b26ec1168a20a93f081415a8c82a93b38bc02780d123f5526e33d867d047203840a7549999e6524e0e181aaa913053c0a680cf003601f2a33c3b908c951361aa94188f031e0430a540780be0184179535d8b8e16d29aac4011a694b5e15e8238a4cf073c0a7525b8886119a34cc67d0d3148f62be85c0a4271964293852b06ba5062907c69f0a823e7a38bc717093d456622e8406a2170c4419250d7923613ac542491f9502247a3ddc55702f24abc3dd50678af616f27efd35d0c3217d240dc7d510353e8620285249f3b12342694f89861a1f02786c661061a14ec7e44f0b859e3a7636083429d2711c4697927f19c202d41c3829d03fe00d26c4c69f247932ce90784cc8ebb015c63145118eba14425fec4dd2926398a1facc5b0c062ff2131c1c10122043c65940a5869e112c031808d037605bc9a583f525ae1bac1f8826302e2029264ad25b046d23a601d8117032203cc0bc906700ed236e0df84b50e15235622892b89177024c15a80e684df112c1a783a4841b09bc135820d0be922c60dc8c948e0700ec38148ad866a1ac2453c349076612541b8489982ba055c786486d9d3a36241238e92908f15d42fb48318a7a211a24dc5f10811036e90980de80cf42b425e90b4804f054c0a88df0802f009c47480171132516c45d80db00ce0194436849b1fbe20c409d88a722b2519c7e082471b85229e034806700ca36f47c4815d1e15126e436802711d2005c44c945b11761af424d806900ce20c409d88ad0db235dc8ac88a709663e72456c02711d2005c44c945b117621b4418813b0d7a22c426f9267114f009c474806900ce19ec8ac8f990d1e3e8242fc2d905dd009e01388db0cd6526c88587c5004e236c45388d51bd622b442f48e18d820b3c31748ad804e236c2b5949b0cd61a1c3fd87d50d0601a48ac949905f216cc36082cf27a5229e86b80272936236c33586870fe6471c3fd87350f3e005c44c806900ce01947fd88a711c2167c2d083610712083c4588537288222b48ac8fa4915b009ca4d88ad1062136424f815322b2094a470c57526aa501c47050d7804e22eca4d883100d2019c436915902763e92013c065002e522444c85d5289a235445890d70ae6167c7fd802711760d844538e630a6e524e3fa879f1055522603488890b7d515623183e4a89b175446a943d87124a129fed11d04e53da62228f688fe305443f852818a824a029f8c0b52949178e2fe85e2a75f17f4a2a418d8a8606329d0d3a1275d4eee35e8cdaa52717f494948cd83a62332021c0ef00852d762a08b5c9f4f14f47d34fcb80be3f2a65bc155196d050602f814091970224465400d80be00323f8c1b70e1519061e4803f00ed00160ab8f69077a48643f88013000a19029d5c66327554ea613c8ee4a73b198c3e0539b82d206aa9abc5330fd94bce17082e6a5e3043c96852d3841e166a6eccdd90d0d1c8e29a847d02561264391819ca5330acc8665215a6ae18b236ec6dd0d15468604780950879463604880950a55448e77c8e53275239b288cd1b123420f0c7355101889a14346c650f58122023c06580d5293943c630e9342a1ab193c3288126a12303fc05d506b8aee0e042cf485d8a8221726dfc15d02a236fa833d2af0dc135862a08d6090bb527c295885d039a039a5b8cbaf0a6e2e9211dc45708ed0336066823b04362dc280bc39529b53e4e241848724b93bf6206806e842b15e410a85a09dbb3e4c2de8eb98c2e187c139473f81a21cfa6e0c1c124b936a69e68c409ac3452460780349a4707140d44b71853616848c6857516e133ee7c8856298734244736823f21d12dc614d829d059609ca4b7d12318710e4e10f94d88477348c1c984d904764a14993805712de085c2548cfb0c9e4bc48de496f84760e4c9f7867f264e085c2b993430b82187c641423b96e20e4c9fd83931a4608ec06694b51eda32243fa87ff0eae1db44b78c890ffe1db43fa87570aea24e49978d4903ae18240d685f702d24fc24b7c96f03ae4cbc49c496f835a05a448a940112de2cc412e83a098bf186c8ca8632973f0974143489f913e378480b8da88f1b318462f878c973b) (ReplayFast.packedGroup 6 0x181ca89488da6422b22016c6bd0c5a0d8426c80990c2e18242a5802d0aba13d444286b507ee2eba442c6710cea2b2a1fbc8170f3e224c5dd402d8d3a3e7c01686bd002e1a74252853f09fa0e5c33e85752a1e1a5204cc6bd0c6a22e4459888d0132074c47983c30776390a04cc6bd0c5a185c44688f307760f0c31a88df117200b430c9345002e176c42280e7110a040c70685ad1ada12c433e86950132158c02b85071b960fdc1cb84011cc135b635e862d0c321592479c0170d7a18b431a888d11be22e401688f3077a392468882d31a0523ce00b86bd0c5a18d444688df117200b473488f31a2245fa479c6bd0c6a18b430b888d11be456c34780170c324d1445c802d019e040c42282390132439402b823f211922e644688b9116e23948c983b71cd123961de83b11ca9237e3ef810900fa014446f83bf076a0eec8c848df91be464c1d991ae91bf0ec41dc9196911b223400b86bd0c5a18649a2863511721f7c72f8d970c2e237c8a78845005a039c0818e5f0d1e08e486c809900ae08fc844484589ea159204cc69d013215d4a878ca881330e5c1ce8355108a158a016c019005a54cc04c839c91bf22340e9917491731af444b8634911b1af431a8897111922ce0848082912f0424040488d8d7a18b431a869d0fbe225c72c83c71c9a22347cf48ab9ef60e5a446c4a5110e22346d88e3e912f1af431686350d3a365c1ea86b1094a225c6d8916e912f221c446c53f072e372c84b8814910f10a428a94e2910b44a46e58235003a00cc1ce48838a7214ec5eb487989024f0243ac66123d1212e23d84dd09311ede23e812b0931035e06b87b7011e02440d440d790961edc75180d690a3025404780930122027476c8ea107de05c444245b18b623c92421c543071e46823dbc0d501963a8c0f8450f87de17fc3db850e904b091c1278f408da30bdc74d40d781ae035418d912a84c3194432d85ba81b3054c7ab40218786365a003c007004223b204cc0d901aa476427a855e80433a8c06b80d5063a093c01080d901960254015809104c2152c0bd86d1104a470c43a852b0d7a15042b281ef184e02642eb912b1085209643c888d2992220a368c17b01ae035418e80d90196025404885a70da214ac35785410aca07bc613912b10a11b460bd80d901aa12242b24261849e091c01080d501b2032c06b88ab1d460254015809104c2239429686590cba470c7e5862311be172c36890a70b524272368c0d5019607bc06b831d05aa3c8c04c42619d46008406a80d90196035c455824704c2024418e8fe9225a3a8c06b80d5063a091c01080d9019622ac04a90bf1f3642f428684bd0786225ca2d88b884c3035c06a831d2189097e123824f049a4162052c25d110d02160cb8eae800f02140529095000d029606b80cb1d460b5204dcea91e41021645980072a6602540478085012602446b688f3104a23dc89688871c7e375470a8d931c8238846e1825f04ba0984077844b069e06ec08c80a50dea1b441f7927b013605e2479c0072a66036406b88750c461af4317487581ae15cc33d85c11c5e4c9a428c8510ba2210a426c08f01260a0a04cc08f012206a4895884c800f35b4003407b9c0e09046fc4007813221d49f085ad000e01ec47980d701aa0c7c725407b812a024c2fc400790f219d406b802b046a018c06c80d5012a023c04280930122182431185db00f6112c18f8ea3111a220c94383092902364c6ea8e15103e064c0da80ed054e1db49a593f7000d4f8606b802b046a035418f8e069f97025404985fa9c97035c06c80930bb6188c7e58e150bc2392a7e5c0951c81026645980989c730d3c22583b5082e38e41d3409990ea23b48968098900f4b241d3417b81b24f820a2c6290b7d02662d38095011e021404980911b2639046ea8e15028a370c04c8e46828b0254720808f1b260364016835b01aa032c00c80910e3e158c2b286af0a7e47646138477073e390c45b8415112102660dd8119069e112c25e850d028a201c1fb877b0efe4abc69f921902f605e41f8814304be098404c809b1f9521d643a88ed0cf63fac42080d701aa0c5471f487591be172c06b802b046a38241168874aa831224296553f8ca20b92a2bc4790c86515c6e9553d8bfe14ec3e0553b939614e45984d358062123c69a8da70a4954e62e99382aa6f2cfc29a89caaa6b14ec4e5547ba8f630faa99c093012a2052a98ca230a6a30faa40d481265d4a4e1b69292994b0a44652552f83aa0d12a96c54b1dd1480e29092028faf1b6c3eb552ba54a1ebaa94c781075505ae0b5826eaa4f4a943b85525886234a2a91c56b1fb15486086829c8c8303dc32054538bfa514aa8fc66f1bb154762738c10aa3713ac4c355198e962012a8bc4750c694bc630f92f0aa2b187c31748a78092229aa89c675061a45eaa88c57b0bed513e33b944eaa1f167c2d082e300ae085c32f8ca3092200d2a86d2d71bca18ba9b3c30923760c8c12b9366aa170c248f4550987da333a982d3052919541e1089328973f0c2c5cf4cf9803a33e2a82c30f0645540e0198c82aa030b7c17254ff820e07aa94cc461253153f62418ee8a14b19bc2e7906522a6322279ec3670a6e180c2e98f3ca0ef118422e8ccea0cb08b442f4e2b8a8e15045f14dc79b8e38ac7004dc79b8e090c11f90769b8f419412490a480bf)))) (q (q (ReplayFast.packedGroup 6 0x3c9479c8e7d1cfd3ce679c8d87049e3a3a79ccf2501a2357a792c1b3063e3a02790c1b3048a091c73f8e4b1b0d3c2667584090a7e149a783c44710d93b8e0dc93489d933a1476485a91d1d3b267428349088a0ebc1d38eafa5921e5c4074ea1812a06cc22e94551c9639f61588e809cab118c743895324b537de15992d09bab03cc0b1807699ff0aa49c3400d801a0e923bcc10b01010ea60d9829f054a392c73f420781ee03ec75041b39d0a06cc72a42058762341a0d9c1b3097a39f20d9c2071d12375473b80fb088a081473d80610366033c0028d871d02072c73a808907521de496592c907560ebc04047798752081c7448dd51cee111407d82051cf60a8c73f8cff075e1de267fc2071d12375473b844501f6001444b8d86875308146fb8e7a840f3abc6c38e611cee3b2474583a90e26081c7398e8502b233fc7404ec99e0e39fc7578d8707c2225a1d4c7831d923a3c7578d87040a39ec1d783e107ba3a2c7428e830b5a0ea425984b71dc63a32783ce8f040a091473d4ec99d5e3b246c34ee383a239ca764c0cf01013abe7478205048e39ea754c3091e7139f673e8e8c9d4339dc7308d8699ff06cc0e781cb03a639cc8258cff1d1939f60e98e809cab39cc103c1cf1d0108160708207190500961028e7d005600941548e911caa344474684bd1d0939561508e551cfd3a6e22e8e8c9cf324fc73c4e6788860d2c1f94e619b1e39847404d8f9cf63a3c6d28d8f1cfd398615d92e323f904860a5811f024139560888e891caa3a140868e770212361c0888e8901d2034c0678005097a12c42b28e8c9cab11147424e53912e39fa725c0650212039a720c45b0ac9385665190209c1b07440a54e0387623a0c02883af00fd37de2d68e8e840f07f410382e89beb39e41258e7e9be7006c90e4dd5838a3a026e3c0fd08d51d0e15487429b4b09147474d9d88464f8a6cbce8f1b2709141258e7b1cf236469358e808ef31de41d54d8f8482075473c4d71815206c26b6cd6d1ca60ef48c84d6d87620edc7334d2ba7f633ee9ff940109da25a24b0c91d0c0e258266cc48109ad33462758c10992f533c4864b85a05e37840ad8f8c96e315ac9ae4b5982b605840b18f08961710a46bf4acba1ae2a92500c541170927a66608f6692a7254c7b984171d11254e20c84131d0d23ce01982090b420e7a46fc3492039228622283b908d5227602b839e910b104c92d486d81ee35c2261c1c30382049a1afc67b0c2e419a11fccd9001a083600983a482f7050483e90b7047e38ea0a0c141048e09046fb4141a0b6093470240999bca527c409405f80be02646c882451b1d0266123824f1d91017e7718fb31b3900dea5394bc805b1a7435e854b000e0264358802d0d261a5444e84fd0962130c263820d19a20d7c02f862f110a05040bd94eb1a7a20441718c970cbe20942ba85ef0532088401b88b3114221b40cc89a491432094450886d0332507c4ee486d90da3a9408a81510fe2064467a48b3839a145c0c448a19256226409582c5136120467aa92ff1be1108630387c082f7001c35e802d00be18bc44286931a7a097a0a0c1050866535202fc20d0d3a001c44e8cd10d7a00b434980990d6213f42638459002e18a4088889729aa1044219842f0a7e10940bd856329ee17e469580e10366073411c909700be2284210405f80be415c7ea91a91e0e43bc8d68e712016112c0a0444f86220c244e5405fa10e017c45090c7055608fc7328df11b3a376c72a844f008a2042450c24d0482381a210d05d048e37e2106c6bd000e1a74016869301321ac427e84210c5e238408882cd29aa109410685f888431a7435e86b108b2186c31484210ab614fc28acc5d1e3510868f88db106850d7e003845901321af434e86b1113a334421085630a92074c2178d6912d22ddc6088baf140a175c0ed903c80b3196c17182df05c20d7c02c803488431af4003869d005a1a4c04c84fd09861a5422c86b1113a2c3c231853f0a2a11dc0688111020a108432f85fb05c60a74a7444218c5e14bc2ba85ef053230445d78a0517a62a14331860706d2108244ec459241e516467d488d8ac6481c07348858c36185c11c4825a5ea20946dc82431e95209641282451b49097e6e3888d04be22146e3888d04be37d244ac895140213a44f4489589c6137c4f34891892a0ecc4a9484582c220a204cc0070d7a026422c869309ea21142ae8f91039a53ea446cdc7049609341208e02910b09146f946cda32a1ad630d862e805b19f43278459241a15947c881cd26a9001e35e80070d2600b404ccd8b241900b635e80070d360bdc35e869d0d62001c34986670c9a026431686090c6a152c906920f0a7e14542fd90971b9600b41fbcb5f06220c244e1402d8d9a2dc401640078d7a001c2ae8d8b09f900b65d28bbd0c064e72003c02d1ad2136404c86bd0c5a185c304854b09ea001c1fb86bd0c5a185c304869d175e255c5df8bbb0ce211f429886b5102e1e7c24c812b28b227b21fbcbaf07ee517c5de43f787ee221435a400789ea00b46b484d901321af431686170c12152c341922d16e2223400388a1112a2274448867106da180c35a8f47102d223604c84f5005a48b42ad86bd0c6a18b430c82c10a96005c69792370c12483c459888d11730c3c188899a91672dc45ad8a5516b22aec58589d50cca) (q (ReplayFast.packedGroup 6 0xdbc729939286df19345fe83610b3d04fe33f8b39094e199c16c813f0e9a205c17786b704460aae30485be827f19fc253813918562ffc3ab9465299e18248ab8a91061653e412b825d108e30ba09cc66702721fd42ea8686827b0bc425a92468273129c0c786610cfe199c3ab879f0fd63a1c25f82d90272137423d8e551cc6455480694cf0e621fcc09f813d0a9e15b42b7874b05de0aac24c86a710962ff41b7812f0e021ce403c826502f20c1a24cd4f92602099438c81788273129c25f867f0fd63a1c3ab86510c962a4424c867f1522129c16c818f28ca25cc8aa900d299e04e409b84550c121eec980830911c22dfa24cc2d90f3e14c423e946512e6398c449849922aa1ffc1b681510eda2f7499782e723c6400c19d8b7e897f19fc25387eb1d0e1e7c7458b391cfe292c23d8541240e19fca328e630fe61ea425380170cce193c594893b016a37d409d8b4d097e54e42a59281163e149450083f907fa3a4a745c67f167219fca328e63094e3a2c2a78b3e9d1711ec3f987a90cce12fc744c13b12753a1e5ff8e83966225a472ac2d9027613948aa47eb8eae129c33f87eb1caa2f4c7308df5182a2cc4740c25d05b20c2c17f4e6197fe301ca3b86671cc61fcc3d4923512d139563f58757094e193c72a84dd1cc24eac2978e8116523a149c94e819caa1fac73093ab0a5e13743ab84a70cce19343278e831bea3a04742d46b02d23bdc8064e838a622cfca7c825704ba533c9d286090bed398626e8e63094e0c2c7308b290cce2cfc6fa8e819e562d32730c7f30f52199c91a893a9cab1fac253867f17ba39541858b389cab1d5c33f93ab0a6230846fa8c2f16720974a7c4e4b8c124df419147eb8baa181433f87eb17fe14dc1b694651e8d1fae64487f30c0a1e7c25386671cfe25a410891d70c8a1d2c33387ea894f19fc5748e5519121fd43e2879f1c962be42538a3b0c0a39f456f8e611cff13747014e7d8ca2193c6e98e7b85d20d849694e6195aa392c57c8e55094e32243f991c70fea19fc57486511cf637d47304e7b95e239e62a792549cc328ec302946315f9129e7258af91caa32243fa87b50f3e19fc5748667094e2b7c26e8e0315aa398457e938321062b241b093949cc32b7c6fa8e6128462bc2730c67f15d22b7c23d8df51cc24fc2253c64f094e0d846e944a78c9e129c7258af91caa32243fa87570f8a199c8418afd1ba6192c671838315aa037c32286c11582204c12b91b91569129e7258af91caa32243fa87570cfe2ba433d86670c96193c67186c11582129c1b0908315fa204c12b8ab507424cec0b4854b0a9e20c457844a78a8a129a725c67b1c96033273bc25d2219392e72a8c890fea1e7c33f8ae90c9a193c8a38ad51c962b7c1c48dd29cab19ec3268e550baa2be476180cc9ceb151425483db1ba5395633f8ae90c9a2b7c26e8e630fea1e7c7258ad51caa39ce2ea8af89cc32bc4a1a83ed261d395633d8e53a28e0332725c47b09ba14dc24b836106da167c57c4df58cfe193c9aa8ee902fe37d2701c47b06da14dc24b4df5a0ee15926e3c30f275536969318d9783aa18d26c9c01b2819364620085fa9b0f08641744d7d944a14e460b4d23a7f2305a660c105016d323615f90d2990b040c02980bb25b2151c712931e8ef303e43bc48078d5e06c22dcc1cb1a4516de07d8d7c875307f470a420788b2395a0d9cf6f29a900966cb8e7f004a3a3a090c2ad25f90196a4f893f053500960128d87048e093473c8e7a804b081c2d3802500ca330473f4065804a0ea474880d700ca06cc0908e8908b63c940734121804a081c2d38e8507523a4474780d700ca06cc22283bb1b4a0af4073845f1c063a1c3cb834f100d009610383a91d22323473d85b90b6e3a3c0848e7f02163a2474283bb088a169c0d98c85004a39cc6e3879725920eac2588120804b323473d8e8f021239fc0858e891d0a0eec22280e9040e169c0318e611cee019473e81b71b8e1e5c3c992c9074e33bc1d5800f069e3a0c74087871d0e01440128c62991b3a3c06980d101ae3c82103ce8f01ae323473d820701a2034c79042079d0a3a3c6468e7b0b5a0ea474880d700ca06cc6d282071cfd330674283a91d223a3c06b80650366081e6fb8e4b1d123a1c103844507760d3c1d392c90f2e11946608d8f80a247ea646c3a925ae3a421d4ce8f075216a474243a99b1e0ea47478de51bba37d21d4c6090b7e364430483a90b7d1de615292ca87533a3c1d48e890ef2042c06b81b31bea11bc646477987521de474443a99d1e364c73f889707523a2c7428e8f1b2639fc1dd82071cc239dc1ef8e8319de3b249648e8d0f2e3a8472a43a99ca623747428e8f0776081c229806301ae398445087970f364b241d383ab069e12c42598e871d1a39d422e83a902dd394e7428e8f1b2639fc08483bb040e114c30480d7036616fc6468e531e823a0c1ef8e8b11421e5c96483a707560d3c2598e9b1d0d3d0674286090b7e394c74780d70366364c73f8109191a0eec1038e611cee33bc76492c91d1a1e5c22e8e549ca73a3c6c98e529c97117c1598e4a9ceb39dc0d981b9036a3a347a08e7499df11141d88cee9c0711147018dc69ee70f6c23b4f67878640727aac1b921e537de0888df69b4b369473d4f4b88ba480a7a0c45d0a42157a79cc5f11fb93c9615f8e809cfb) (ReplayFast.packedGroup 6 0x50be302860314fd191e302860314ed17262e4856b0c8d434e8698324a85b095c1814a2d945a52528b1d30122c65252a11c18b2242049426b54218cc6514aa00c1cd03114ffe561860315794ff630b9380a4a727b429a8bba833b494c0ce53fb803253ca9fcc66b0b9e1a1a9f9c45f080d4f8e0ed8324a7c336ac0ad8f109b3f05646cf53c1864a4e7698e8c88843b08742cf539984ce17e2667c257102518863108cce843b382c10e85a4a72b0854a1053938a7205c423e85118a224c029c3c127106d3cee79d80271f291616371858503094e0e5bb853913b94df62758bd287cf47ec1f3535d930a17f44c45349982217f460a5193a326398a80dd01b17294d160ed89caa65f17cc32f531f972a288c0ed8988a61f31bc11a82bd108d447632886570cba4ff276ec65b0ca2195c32e911d1db94bfe091818a98ff06d463f51ad8c0646b28cbc10f232d1ede29887b690bb19c442e48e9836a23a2458c03f116139060e98e40914303ec45050f585ee43d2472c3bb11c934d61fe8d34973f18045cf51f38a6647ca5b8c66b16e14bf60e381f0981f00bc60750e38486438a6c6c44b1b19399e2098e66a5ef1b046c54205888a0812730c67f1cc1492e149924aa5eb070c97652e38a8651ca3c6d2ab0f1933f60478cfca5a703aca6f523d859e0a5a46dc67f247923560aa88da917712cc46a406980d222ea780c4f31e0137a629e8de8a4f3072493c52d1820a54923f3c6650fcd32de08a8cb6a4e717f49394dad8c0636b2607c01b181d48d633992349bdb05546f6430186120c02962c53f27e54ad635e9380a5631b049a25297820234a2416c10110591fae29087ea98ff03b463f518b837653b2642c2951909462613c94f09ca301541aa842b073535be0e5905e9adb0ae42f88d6e91bf0ed446f455588de18749bc43d387a635b41e083b9076639421e9c55507a60f341e28e5887a746241e98e4c8aab15548c542bb857608e2946c67d09ea1a4a93dc7530c9e35da930c74f05dd496e2178d7ea4831b04901c2d32a2d47f60958716a3f307fc7ee46f58cf643ec9749327057a38ba038c0710de947c61c584aa8f8f37ac3e39330a3db0b648f64e998cca3a628e8c53502e250ba8dcc67f252d46be0ed932ea35b14dc9cc4df58cca37d28d0c67f090213327e4c6611f9146762b5944ea32f116c6465193a63a4cba86cc38f25093cf62e8822d21b1139e2738f3c8aab15548ce51918d3e120c9db8cf68adf1b042b74007800e48527f6c5fd0c0a297242ec5711fd91b760dc86dc8807217420180e7225b156c500428d8626027429d91d105192ec63318665176144ae2bd857f04e544a62ba80cd221b0e142cf50f3a85a2ebc4b484e317fd43be04592f685e708b409d82f2a1cb14bc7cf50d7a01e3e640ab8e04a1a7490417750bf85b21cc2853c4891dd1427e3e9944ea11b11142335089808a0dc4a6680a0a10715a431e92610bed41f66c8865926a941de91b8e9ca0e7131c80a50678a6e4b72831d063036141963608e8a800b111400250638a8236c282cc6270d61415e0af94b0a097057c66b48e982ba23a2822c5fd2921408635f9482a0170e142d24fe99fd2266418489969fd30c3c18589c09fab0c4c1888a589f670c4c1868a529f53394420a8e4e9f1b03448fc4ceb805e00cca058ebb07391ec621f853f19d610e2062c4ef0f5e1ec4952872b074a031c06281e09eb7114425983a51e8f54ac2774f4188ae101a458c3cd11624ac46ea4f2b82be52c49468cd68e07045c3814f25889a41ca790c053035d1f5e83287d7289d17962f291cd05fd3bde705859e9d7f3afc20b90449d93405c7ad82e89a17342c34a4ea18922123c8f34e9ba9ba0d6c32f4e938c0e180c54c46ef808a03b40c986ef02f13a46017801b04413a3e027807e9d1b0c346ad435d86ba10326ffd063048e37fa745c69d0d6136163608d848633186c18c40df86da037a744c6af087d3a1e0ed83250eda14ec3544e8583b64ad2741c63f0a723a62730c57d0b75396e1888309139137d629c8df493d714e44f54df582563a62447c1df111e13ac5ff4b85aa36304a4b9c09508ba427a447c1df18611ff60e094fe8bbf177c4c547eb839a4b122efd46512d115be167833e8aab35b41e48e5a897f3bd41ac85f4875301a41d444a7911e2e1224cc2e11e450dbe1c187aa860f0e247d484aa827f182442341398272129c33f813f16720b642a286670c9e12a426c8e63299e1fcc304874b03f71ff42df413f827e193c33d8139094e24ec2728667238a1fd46e981fb16921fcc3d49235167e0c1c5a68df51652180c3e285d51cf90c1e09f8667027219ec1b081fb1692175484141fb8712033209fc139094e19fc3278e55027e07ea098c705026107ee2a294af201a1364254413f827204fc0fd900c827f04e409f81fb89b23d3209fc1390a9620c40b4864f0a8a155425382d90cc2199c2d38e6322aa533c3fa84bb0eae1cc4742830703f6177c3a14139894e04fc74184a7027e137473187f3238e491c2a5836f0a82193c2938169027e137473187f30e96129c09c8499299e182425f85bf04463a2417644bf89ba533c3048e630fea1d5c23d86610cce0b6472a8731060e095c2ef8847131112665a48e5513090dbe09f81390cfe0dbc6088c3b26e6153c806436f8cfe129c730813f0cf6))) (q (ReplayFast.packedGroup 6 0x2c8424f8b1a8f6f0c4c9d5449f8a721b0449a812b0f6e127c58e836d1b122c624f3ce630fea27bc4e194cf0c1223844f387571462266c98094f904ba4eac0b4825713e227ac83e95688b17150c74544d188fa162a1fbc13707ee2d7c5de89ed09a2076c4ab545782e22eea5dbc54b24a913462ea93c0826f04dc268945709b22b2458f85451df62edaa2bc6c10a8a3a2c5648b1f177a0b6473187f30e9619a41778223299e18243fa87c50cc22f042b6860b217e2efc2fe9457041e10dc17444d19a5604dc5648b1f05b2455409a8f6b0a9614145de84d10a8213549cd44d18a0a533c16c9155026a3dac2a58e630fea1b04ac18e8b0cde19845e0856d0c1642fc5df847902721342ac1d39b0d3e38925dbc9571caa2eda465c5471d150c0618593aa826f2b2409b8b1f16be232c180539b9776153c5db48cb89b2151477d8d4686030b642a291bf23261fd40eb875727360c0209bcac9163e560c5af8baf031e34ac16c866f237e3dac8c7919322aa232c3fa84550372054472a81370eae1a243dd8300ab070c245af48cb85b246fc7b5918f232645543fa87ff08aa1d5c3b694f906024cb415088caab0302d42a381acaaff1a7c8f1557da38e4bbc923854b2afa4c0292cd24d24b2152cabec1691061232e07c88caa1ff05c429a90feaaf7527c2df54f1a9e202d46cd4c7393ce13ac6394bad963613ac49a45138a8e144a4f5c9eb175a279a546c6750f824b743a688170a960bbc17886b7044604d43048a8c975b14e429a8bac9fb3198c7ec557981a211daabbc0571d0d55d6162828c978b173c5e253af8c1209749d747d98f861f649d755739d0e12a2ab8c9ed0a762e92ab7c4ad2a4a121c2428219042600d2ab6cdbf1c2955ae0e1814e9b3715147a684a9090e3ea26ccc50d043936566ca8d9b082610646cc4fa99f5206baa78c5451e9a12a42578487090a0e6ca7880551f5153c6a12839aa9bb073c26b54c5881e52622e2c6590b8952c632e94608f9b040c05e4737842237ac16287cd0e6e53c23e3c1db0f8d005e00b94b09d57005c7555491802e52429c3c017270d085600b8214a72b005c9ca4403802e100a8cbc017232d35be00b8d6e9d43005c7504ef7802e3bda4b9c01712e533ae00b8cea906f005c41b5479802e51e2764c0171d913a6e00b8e9aa0ef005c83b4319802e0c62680c0171a01385600b8e148ebb005c3ae4df7802e37da646c0171919382e00b8e0a911b005c4464059802e01620b9c01702e54bc600b92f09d3f005c74f4263802e098a94cc0172531358600b8d6098c7005c6314393802e0e4aa5cc01729714a3e00b94dca02f005c80b5277802e531275dc0171d7548de00b9276a413005c9474d3b802e34ea866c0172199417e00b905e9d2f005c74b4d2f802e34ba6a0c0171a8105b600b816c9a23005c68851e7802e48da8e1c017241146f600b91e681cf005c0734035802e00d2743c0172379295600b91c286530c440ed832893ab0c4474348b9917227541898a54aad314e429b89e4aacf14e44f6556583b632aaab1c0c90a513ede8d68fb68a2702d49f881af07da144aab0c6050bfa29b24f5c53113d5162e85f858b1125557e05a829aa5531acc95482988f730b6433787b8aabb0c2c666543b8b9e50ea7d0c01729223e8401a51f78cbe324600b8c9081bf037c8fb8e02aab7095c09f4fa99b8206c26cacfa91b2955661a48370aaaf086c43155558d8218d29abc60326ad5496a9282e8aaa70ba432e8dd2aaa30ba432e84a8aa9f32f41a05393861a4e4aaa6c4f919030bdc640554b8b9646aaaa4c4df10553cde29e8f36aa8f11141d255458a0e101aaa1c50702f1549632e84acaa3702ec0d455179b7605546d144b5896a3efaa89c0b50539543e060807681b7180c2b580daa9ff06e40f054fba39e374a8cfd04f0cb23ba2734c2491c1d2f3625a8fbc97930c2c18689ac91cb239462c85d7179923962e885cb17911d264728e690e92467aa21c65b0ca2195c32e85c12886098288ec05706c928c6185830d133523d62fa85fb057253a215bc2b72239239647a88e51cbd26be5188313135d3ebe1c484f90d261abc7d754f3845a174470954f18b9646d2a76c545095d53ae3268ec2a9bf461c8be85e1220553362bc8236a993429451d542fa85e049a2bcc57903fa1682826ca151fc3153c5074eab81223f8211fc419008a0ec41a48cef2a4e0dca006c23f001e003228ec087011a3aaa0bec51d08ba05f275fcebf209930763318665183952f634185dea96346f4256488f861233322efc88f0bbd12d6a5884bd096a45c2a58d173096e4602a53c47f16e95246248848f00694e1e32c9386a9070c446555481809e032c8fd4449889211aaa3bc273053151ce1d1809aa8cb07e415382648b07160c13485f681b303647164ccd8cc2333224dc45f09354a862488126951b48145464c9d811232727aac44301f63d54950519983961b8a5ebcba717ae0dac5fa518fa37e47249435107a332441c2f0918e97b72f6c29c853713fd518e1898a46997f073c0e18cbf1c31515696c82eaa89f513c0d45453835206c42a08deea89f4b7c93c4d47a7da2f0a10ecd8d1a8e09ba10ac21d042a49daa17c51f116612a27dcc4b3096a3ee22dec1cd08ba497c0188cec886f194432d85bc844b10ec112843697f350bc5fc86071555) (q (ReplayFast.packedGroup 6 0x1364330880505b255f496d8a8d20994efe14691f1145250143378d5b120e13ac5024a29a77e28a2a02d35f061617544d351f18baa26f2146d40505190aae2ea8a9e851b523c1468137283a306c53c8e730cde1b0433087c11ab6205c26c8e4d1d220b8c7a682ab06864884638840b00de13647a6866101ae062c8f888792b12560c27290ff12750aae93582ab0d6d523e14686c108f30cfc23c8344851b04dca0e8c1b1ce60a347264bf79672139449d428d8582083c53c8661100a1fbc3a3828d268255f487f8a96851b19841468287165209742ea8bf6a83b3964a02c313061a4d062ea8a4c9cb31b0409b934114f211c466d938105a6182472c94cea6f30b7c17453419ce619bc7268e911ab613649b9867f2297523432c90d9a83a29527a4c4d926e619fc98685c09cb31364a454e4da8860ba271ac5d5156d306e360847119b64e046a5854307060634169861d19da10fc00f80b6978f175456b4a8b95162a1c3008c1a95a32f1c568853b136d2f1e29c853713692ea633f92e8965f0dbc4f3c9e71821296e2ea8a5a955b175451e439fa682510c1f18ca3073d0fae6e283ea94db17545704a698baa2c0a09bc5d9026e3d22532c53b1441298e30385ff15592986330923f280a1fd23c8d5b9052d04de34185d90f22455c09b49b382020a6245cc545165e5544254848723791e462ec8a630d061984aef80cd264e43641078a61042e1e4445c95dd13661a0c06686612ae24de44028609291d26ce5198abb136655d4563479194c6577c942839501ae4c9c10b8e8720d64a3c2ec90d914c2083c1b08683019a15cc3c895710cde29a46ad8a3114c929a626c8d470cfe56323c8c683019a19843c84a6194d229842ff8a6c94d318043038ba88f232b3451989b3158e18041468791058256da45bd56114d218045e34105820a0a62010c021116e39341e38e589c6338c471a83c3229555e608293688f1b1e341a14ad38a7614d456953798b7e4de4abc8c82abbb039430e8c830b7d565e52d8b9b04ba2c529fbca170a6627e267dca5b17363a0458a4bb98a6a2f925adc2f9072529965218a310626270a531d5df22ae33ecaef868314c63fa49f74a63abbe33ec5328683019a19a491f87ff0eda2ee42ec8b5b27ee298a532ccfb2bbe1a0c7f493ef2bbe33ec34180cd14ca2ee62ec88b894cb577c67d8fe90cd24a141b08683019a48fc2ec87f5097657743cf882b14ca18045dc4fe9a64e085c94280d70ae619fca219597062e4f0c32f848d1c2933ee67d95df264e1b0410b95151fd1578629c89baaa2b24fca8a8c82abbf1a0c2ec8136abbb12ec6ad55db8d0604daaddc59d2b7557665428531152d575e02981b094bb0b1443a45598ab229dc2ff8a5cabab22cc09347b1a21a0e142bb87b0aba72fbc29b8c12aba314d429d8be6a80b1f04a9e9404ab9f3d04a5055cd93ca2e4a8c0d4af23013ec613682ad1f61572e7ea94d0ab93035cae3d2371ded571630c92c6ab87173c5a555c1ab7e14dc2e78beea9a3500c8fa42af846a534415755bf8b9e304a762c82f0b62241a0bac6ab02ea18d23d8c4390f62110476255bd816e4b64a7049e59442076c4c3499b9336181c4f249fb9352181c4fd55bb8942197aadcd369053156de2319554a7a71b0419593d3299d56d67478f150b4956ce2d888fea67f4cfc31655b199be56be06b88e11b0a465c2b752c5a58a1592600c47308da039a58dc42f0d6125de58d8c2a87d7476c84883ea89bb137460084e512d9137627584dd12ed56b629b89fa9953158c65484590c5934be06b8d2f0c6956ae2e78b98ab5300cc00f8220ab4f14ec5ea559f8baa567aad2d3c71875568e29b8c10ab43173c5fa559f8b9e312aacec1e50a8205fc0d5512d891244b2acdc5cf1709566625483db09592f162ea85d91789536e79b94db1061565e30e85baab2b1b0406b91e72a2a039aac9d1e7068550fe067943eab23185c316558f8a7a1572ac6c65f0d5a12a2ac5cedb0c594e1e2a18383270d56262ea8c2aab0f198435b8817103e1f043b68323203556162ea8a1eab07175461d538787ca0d4c21f51f18cb247c49c355698cb239d2ab3c46f08ea039aa2bd32d1721308e2ea8c2281670e1c0598438a6e74dcc2ea8c10a6e717549b9487b803621ec1f34fe99db616fa7eacfd51fd14f9e26c8edaa7cb0c3c525535f8baa27329acc5d5169149b62988b3e9d6f1abc3174c738c3a16fa5d6c1d301cd2e86303828c96430b149964b1d88f637d258dc4e509ba25aa4f8c5390a62285a4f5c54528d1279e29c8a1e8f730c4475b448b891651e23aac0af073516260a893e6893f04dc5e14479838a49b40f543f7a6be4c0209bc3f7159211e409b8b1f177a4bdc5dd830d0d8219840b890ff0c0617f45d287551a9504de09b89ec88f32b241fb86c1026e11e46398bad177a12ec5d782d90cde198424f8bbb0b121d343fa881705de4d6435b822305562efa2c4cf891b12180c5d2449f861a198423e817121fe4c043ac87f70f7216246444479959219bc1fb81371cc61fd43f987570e96279c24f82d91ed60c34a67915505de4c04a7c8169177a27ac23c84bbaace2eba23cc1f9026a11542a5866f0cc23a3418086030bfa1d0c2b590bf08f212ec293853f27ca2e824f5ce630fea1d5c18694572601127e09b83f71592279c73187f50f3e) (ReplayFast.packedGroup 6 0x2fb22acd5a7140d0c1e4418a08831b188c58480e1176905d60ba813d026e063426c83072b3d08c62ea95aa831b05d409e8669026e0aac76183890cb206342ac84ad0a5e3f54118418d855604dc0ba8ec30ca604f433486c1031a389429782310b9e1ec63d889a9061a293a3d8c3130616273a0c6c471267e06322acc4710f6108c68fa85cf046109ee54f8601189905d609e959b02ea3f5409e813704f627ec3d8936b027a47d42ac89e10b9e298c56c47b18f62156c80549fb82ea04dc238936b2b9509ee0ba8fd50cd227ec536827a93f705d47ea813708e24dac53c91f48ab7014cade44cf99a226120bac175027a566a0bac6c102ea562a118c9fb14c629845fd4175826e11bc11882ab027a1b04a868b0702ea38942a4924126d6035c9e98bb514d20d846ce83db099e56fc5fe85cf1859133e244855b0a5a1bc42674bb58d8207acac94a6981ae16942cf821f05c615dc705935b14d105d632985a10b3e0dec6d28174960f218c10f821725e657220bac6530d3e31ac2cf840d07b605d2155c13d2b3d08c6360813708e2562a09ec137027a08c42a2868301ae0aac26c836f160e12a443d94b0960f53b48938d9a95031a0c17c4a5d86162c4a4ccc0d705f21496a7d83e785ce0f8e1c58379251d0aae33483e3026e08c4a1e8a790a4a0aac6ad83e7160d0aae155830b26b1149606b8f4d1e6e0f6c76d838b06f24ddc93b43e79ce619bc91f87f50eae1fccabe94f928f6097415543e3827a08c409b84710706495c9e49046846308c49938137250a0dec09e914707ce035ca048c0f237908c611884d907ce14bc09e93730cfe510c1f194090d3e1224269865f0afa15fc6078d6105d231c4aeb43e3827a04dc118937309b20f9c297868308e20fa41f18a5d0a4a0c5c30e93c320b22b2c1a982f91332443a52ec67f01ae1b048f2887b2446134c0e891c294532b5429b8ade8df344b42448b5d27a908c61188e630fea1ffc3ab876d0df2444c15546f9a80a0aac5608e81172914969c69342846304f409b868301ae21ec37c8a2909fe08c4237948a846304f437c83e71452035c43d94092b3a14bc8f380e70aca187c31885bf0462510c52a852526b60ba400f878894530f9ca04869f0cd204f433f84892886197c2be8a29247e4d6c3f994c1238e2eda37cc0d7027a21ec36083e70a5e04dc341938119b64794919861d23ce07947128a5d09fe31ac8fd86f92599297632585c114b608cc687803306b5296e65f834103a6135a362c65d26090f9e1f386c51836500c52d8fe9176a2a041878a5c94b7296c3f74c1b87ce1b1409b868301ae306c942932706f62d6a60dca791ce619bc91f8d5b0fea306c3ab85d519f515560e981cf09a90f9e362813d026e035c43d83e70aaa4a14993959506f6449c0f288f3a97646f21f3c13d0d8a04dc06b887b07ce23cc514ce4d1db64dda1f3c4d926e60f9c33f8e91229523ce1558a291cb223cc337923f0fea1e7c362830b16522ce45988e7f169128a609e813708de035c43d867f151a28a45cfc6c12b2a4f4c556c1e5068528a6314938b0b7523ce556830b1c6921ee06880cf01a6079c18f907687cf19fc43d948d0cb229542e0801d11e60f9a13dcd5b145209ea362c6c5026e451c5cf8a5b983650141858a5a98370c3c1849340973f04dc8a387ef055618043028c4c8d8b04f409b84710d824ac49c08cdb0c3a478c5cf8d0f06b600cc64186c4973f195c17281d50ef92e6e4dd853b15a92d9e5b385390a6e275a597d5e115bd04f609e852f026e2cbca1e8c2308e20e0c9ed843e965f04f409b8b2f228e4daa597c13d0d062cbc2ea8b9a965f04f45cf813708e22cbc26c8a6d8d4e4e0c4f08a6c965f04dc2ea8b2e94db57845364b9f826e04f45cf943d1836308e2ea93b8973f04f4581cb0326d52e6e5c692250a76281a5c6c5390a6e27e2581c6c11b124e82546d44305cd04f65468fd5027a2a347f48137228e50f4a688a81176a500c52e4a8d827a04dca1e914701ae4c9c942838d06f6155420492412b2a085c360951517524a3cae4868323f629a427f85df0a9231ac7124a699d42060ca6b852c947f4a3c1734a2993c20a348fa49e1a37e1ffc3b68e4b231d266654693a921ed0a361468a3d0bfa28fa146c6010c0a2c0a09ec28d0d060be409e47efa91e47d496d860909b24dcc2a591b884f73fb49c88b9a827b04f4514828d04f647c433786611faa4d7c18b87c1221e0b643a6824505dd09ee146813d14520b047ea935f23a60c5c43a90f713c209744cc413d84f61fbc1468fd5151a0c5c09b941d21ee29a409e8a7908e20dbc9f38630827b0b6433486610f82201496d91f521fe1d3440b957d0a96136409e91a118451fbe14683171faa0b0433487ef0c12561a3f7c28d23a643dc5348fd51c321104160827b026e45049df87ef14f211c42a18383087e4b6467e843705c91fbe33088050fde21d487f957d0e8e565ca238a57173e2e329dfc661268250148f486050bba2d4a534ca691c6909ee9df828d1faa2a3413d548f8cc219a48bd4a8d9b6a3b74172427b862e5074739910f21ee0b64546827b05552a3633486611ab613645469372a83b4d04a0282c5221d29a6534825d155950162ea8b14a77f0a3470c82e705be0b841198149086e3d2476d428d851a501414691f114524efc9af866f1ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297418493e4a02f30442988c3aa0132cc47db8b28a00f17fc5224fed8a6e29da5bec53113b5277e5be89de9fd30dfc8de8cfc94bb297452c4a5594aa0b9a7ebc483239620c27a4ca0f0a6a30822d1c21b0712168a78cc60317e13bde75d8e6093f700cc018857713f53b762b988789db71414a464ebba9f623c41c083929d73020493e945090bb08b442e4e8587024a3a741c68305f2218a73fc3111d0939ce6708c6324e13986175911d29f5396634182f900ca0c5c89f4e4b8422291271ac6510d8936b630085ff1469162607d85889ac3053c80a949297f73f440a7948903863e04736815d20a512660a79015019e070ca8d4215a12a126410a4a51914629422d1d28317f6168c32d8d869a6b287c99b8b9094ab197452a4bc58612458a472cbc511c9112607e8448932703ac8c4402b8056264a611c0fb18450016079800499fb0dfc75d4bb7976e36ba292c8f10a4922e647888b899f7072c0c44ceb8a8a554265bc53f1a69315e08792fc981f00c4607451d8112147260ec66118391f5e24292e28cf319dc3eb40598cba016231bc6371d05130633c84c08f7706f43dd4c37807632da201c4890805264e00e8cea8e07058438145b7837216da287c5330a1d137626e899298471114a334c1b99da525a601c53724e52ff629b8dac97f7425477b4173aa6605ca1c9c39305d517a6aaf85e927e12f1e98f85fd143e4cdc80d49c7938e0c34a3149c7938e0c2c4cf4bb9a5e60532499c93306260c2c4e849ab861a2652499ca51061a26aa47ec8fd06220c2447d48fd91fa0c3449949dd93ba0c345894bb791e2405a5dacbb5161a0c344eb4bb586220c244e24b9fa2ea39241db916a971b361c9b74b738cfe1204279948c96b723c4583d55307c60ba256cc1531fa12a0634f9149091251e2536c20f278a166a4dbc9b70a7214c44dc49b795ba14d44db4a69a74a305252ad2e5251d27868048f8120a6200c73649dfa94e2dca4d3ca230a762fc249ec0651f91236e032921e91070beca97451386c2144a41dc83b139a0c4c526483b86160c344d3466d8cda27341888b14906f2474185893c8cdb0c2418689de8c7f15f41bb848f222916ee5d49413282913362a59222886f0a548034125824a46f40198a548753053c93381c306810e7e23f854f23a10c1e27991a085574fdc29d8bb884c30c1c44195ac831b2b5c29d89bc82730c3487f41378cda19bc5754065826e1a0c06b813d027201942a285252ade0e2c1bc9277042652e41ed8d8505f1019609e806515b204dc09e806508ea11bc0c6806514da04f20bac4f31dfd019609e806502ea187c6c28b070426320c130831705560754716824721510aae09e80651b0a2a02130c13d00ca3614583821302ea187c641868305f20c5c8878245215105d66c286830da618c4165826126ee521a032c139027a04dc06b80650a8a55a4ab78e7507160de432786550cba121c93b83a90b81019609e813708ea11c40ba82cb0c521b4c1308d87017201942df42618cba1944961843682eb11d42388791293e3b746c380b9053a084c75c85be827304e409b82ab027a11c4670838706ee361434180d7099904e609e8139073e36145348231139e0c2413095c12b3605d21cfc139027a04dc237839f11c2207491e821b2b3d0e7e09c95c1027a29a4acd8231139e0c240ba82618baa56842ff85cf18ad04e609e81370d0604e4237861d1b0a4ddc1309486827304f48ab81391b0a2c1c10c82130d06035c1cf82331076236c266c2f9147d0e7e09e8139026e455c31a86310d560e7a09cc13d22ae0aac09b80d708ea04e416788e12b62565430f81e513c23c2c37b8f49173d04e609e82ab026e11d4583821922ae035c26680e70c3e18fc09c84d90b764dca09cc47501ae039c30f8a81147e398409c45bb9cc2300a09cc0d70aca2d6c5ae8837027216ea5add00d0baa5692266c13d22ae2c1c109831716b6038464184d926e63d2433f81d114aa13325adc13d0426038464182190d06035c5408a3f2276236c27f4b078d06510ca434ae38eae1db49b3463fa93a16fa155c13d026e0aac23a82d10c6218fc056829d23f20a6231fc137055611d409e82d101a6033c69786ab01a218c43118d8514d20e7e76d84d926e619fc1cf42ab827a04dc31f82ab08de2b666c28a6d94d2567a155c137027a18fc2378d8514d203946398c830afe43c41554a698d06534a531d363189920ee34182f926e613fc41d47ef9fba0a62155d373027a04dc15582c1299e18242df8631293e1fba4f0d49f1906084c14b42abab0a0aac186831128091fbe14b829908e24da2155d3730cd248fc3ff876d05560c8c80d87ee8c7f04f4341863f22ae555c0c682f88c7f18fcacf418d81ae0634470463f827a04dc341944328c2510c16788e11b0a187c2388d8701724aa2042cf19186e02147eb4559971a1562155c323270505d66ad863f0cde19ac5718bc727462c0209ec13702ea0aac09e88f39d860e2432c8dd2827b0aac0ba813d026e1a0c06b89e1141250ac8b682172b92566c018839305f2490405d8edb0d82035c504942b22da085cae48031072618b4317846f059a444447991e694c324ac2758ade949f432c61e4a098cb60b7c17089fba46e167a4f0c2ab02ea04dc34180d70a8e402c88686530aee38945ad49cf8baa173c5a849a9ab46) (ReplayFast.packedGroup 6 0x12160a286c1090a140c17b84a31d7650a2251c4a3028a121428188fb05ee0b9c32b8f9e934315140d588f10d82352c1be8a55200648ec110914e890b320424248fb8a8a151c1cb448589461b040a288fb019a268467584850951268636093ef18d61ac247dc4a3028a15142a380cd072d0d163608eb7068a465c19f44a38946051428182f729f613f2251c14519020334a7693ef237105160a289a105ee128c28191488947268417b85030d82051425186e38952195435844a393422ee40a28f4d05c62aac17b86ad0a5e150c2518c39042e086c2ce865f192e1f7c3408a4311f6386c3714c978d5a051455584a313422ee417182f71e9a150c61c859d0cbe086c521852f1f22053c656882f0d0223ee5218f530aba52bc88c88fa9873290c6df946f029a23846c2860908b64b447c88c5d030e20bc2d88c9692b732844ad4bb9828a268442082f71d920ba452185030d82510ca8688e51871009e0138dd09557268455582f7028a140c25586590b3e43645dc4aab93420bdc52189a105ee140c4d0814505ee3e9c891855d0a064e6c555908f049a39aa7a9c6172af6204a242c655090a3c6e02b8d4b073539de9eb806f255649bc9b44e6986263f2270dc55d273639ac1278247225e08cc87349a1a29626826fed1891a8f02541aa8a3e90c7218c70249a185d605143608d310a06290c6358d4b2b62268402b946f07020a0451f49a1828a34c428189a09a630adc4384bfba4423172521ca431a8d2ee664088e51f4e2aac52191229557351c9cd855d2361290e9f6915a9343473c255443d8a8610f24acc9590b5616b48a84959a15a16a485c4145828a09de360808101a2033c16981071e3505160a286c11d1609dc4ae8dcb0a024fbc4ac8eb70c2e4b5c481495984ee0bac4ae93ef0a0205146e586c106562564ac888e5230525669f78501155509de0a286c11d1609dc4ac82f7066e14049f78eb70c6a186462e842f1ad246e24acc2770d82268431a8959067d268613b95af028a1b047459097285226842808bfa84ef05143608e8b0d3a290c13b83451d6e0d0c31a850127de0b8c30b926b0d022ee46b4890391ca39b448190e89773015c6c14a43828a1b0474582cf059a290c17b850117722fee31487df093e35a46a7842929412ee631693ef0a02422c4238aab9556127a521c6c1028a2ee452186090c2e18a4a14850127de129c3ef92649487051484b89a19a6217da431d0ad077a42c2371cf531cd90ae615c826a84ef0bdc35f8344828b0514431927d0d664de48a5808105ee0ba406782d3020e14049f786e304e216c413b88f9135a26544d08997027a19bc342915323d9218e0a293791486328412f814514860cdc4318bfa9943441c6414a438d8205149bc895b12ba4fbc280929104e23284521849e97f705144ae8bfa994305148b64c5ba0a639b40ab8fd097f74fbc280849f0fbe2aae6358d2d2352448a521cc390bae04f45aa8c5b1556264412e80751c35257617b953f10e1256e1198ca10685130e26191b31bfa090c83a44c3a14239a483044bb946629bc53590a514850516747814509760cdcaaa84bb05c621040a284fd19024fbc63586c112b6257410f859f195a19642618e0a92bb051427e8c8127de1b0463591b912b71ac4656842f1f2125660e28cac897712ec0a284fd19024fbc3608635066244ea25dc14509fa32049f78cad038a44ea15bc65105cd051636082b705ee14049f781450686499c417895912b61f7c25d88fa92b71b040a28343056e0bdc28093ef24ce20bc4ac8c6b1c4a14049f7852f1d6e23ec15f831f1f2210bc89149598d820d0c6358d85042608643588b45053210cc8e0490b968a0c7c14c84331f21051615b82f727de14040a28057043e46e20a2c145059e0adc17b93ef0a02242c417813517f604f43ef8bc29217051416782b705ee14049f78c6b0d821ac429787df11f5051615b893f05ee14049f78c6b05c634b40a2890a926b04f44f9490d92b2257449a90a51245242e29782cf0a024fbc635890b22462f0c47d813d17f604d4417490b8d02360a47dc95d027a256c47f891312ba0c4c86542b78d822ee466f889f068a0d0417392d9056e466432888710a024fbc2d8890d121623ec47c813d1ced46e6891849e9b0710bc6c1423b884a08ea8d4c42f072d09f682d8ecb04fa424a8d2c42526b546861168ba69ea73d4c7c0519ba8da0e7221fc43f0815442649f926b067d3d4e0a98bfa9207090c89849018b623d4c47f890306ce2402883c0d101c207aa70ece1d220e0edc884518f851e50423a4c03b007200920f1c0f303c500860108748a313015c1754e1d9cca38742f08e70a2c73be48d250d98cb2193c86c5109a352466c2f091089c7730cc2a78c469c6338c471d4a5586fa29528adc98b09c630c28a7c84124ed452e74782eaa2933a3c78a914185d219742554e3b9c76456c1de914ea08b0394975501b8cc641125bac5330a762852503ca070a7614cc4d14a07933a14d453a49d7a0362da429a89d6939b2cac29d89cc93b3276429a8b7493e327c46048535140d44b62418fd706aa14aa88ec5350a6627da4d8cabd0a7626c288ac9bb0a6a2bc2888cc150a6e2fc2268c79f09a1144e2898892a1ef49f47024b7d8a722df2878c6e305cd17766a485dd29f1432e300921ea03714ec29989da94bb)) (q (ReplayFast.packedGroup 6 0xcdc0b680cc866f009417380250672194432e8e9106820cdc0a240d981b23eaa1acd45f175d0d0605f80251cc10ce601282ea866f21c476d432f8d5a1a7c34e806f278610fa169cbc91f66274a166ca2b188e2d5409c8b04836741ac8de40bf817e00940a2816d8cfa21c205fc0bf05a61b04012816d01c620d40b680e3197a02fa0b6c0bf059e0a040b68025028a06cc16782cd05a6039c65f86c10682141486684d48367051416782cd05020b4c07385050aa905b605f86c1004a05b407192212a9d05b605f8025028a120416982cf05020b3436080e705ce194465f8a5b219a135a05fc6c1004a11e204dc1b5036e1d0436487e8804b026c05f802505ee05140b685050caa374c1be92e50ca6192c42082f7019a2684196833700de404c74d416da48a34ac635409b817e051434f86550d3a192c04d806f208a49bc23b832b193104f62a38e24820b3e0456c8e6c817f009405f82f7019902fe01280bf11f6389205fc025108a0bdc0a285050902374a012c0bf0656183c012409ba5c200c42064025817e0cdc17b8145004a026c92d8b0b020a48bc6958d7f0a0a10d48b6821b0fbe425c1eb881502d9041601280bf06720bdc41480bf004a026c92d8d85013600940a2887700ae450c8cd409b804a02fc19c884105ee051404d8fe906fe352c6c48d690b4a167c246850525b219349868cb3087252d48a6409b908a009405f833905ee20a202ccf230436196c2d04025804a016405f82f71afe1294282405980b24ec405f832b00b235a40d9821727d2051442082e3043e1e3449f8339066e0bdc3e68d690d62167c32c864d0aee382c1ac840f020a0084316890d0bda026c09e8f1d13e5026e197809b12a6057475f41058f9a18a48d28105027a2f0c28a8902820b0f4ca6f810487a7145470e8a2286b3575426b41b38b4a016601280bf06720164649839680b3016401082f7093d026e7098d950135016605f82cf05ee009405f811100b206cc49f92d9066e05142588e911a5a18a42828f91047616fc79b814911ca061c21986e9093e14544834059817e0b3c05f811110823714696823b00b20ba2012c0bf004a0d646bf87df017e4b641958337028a0f4c1ebc40f116613521e9cf1d13d90d668b683d2804b0d641e980bf108205149688d2d22da0b8c10f82170f1a00920b6c9e10b6224d2012c0bf028a45b410d8629127e14bc088832b066e0bdca6a84d5081e05b4486848513da009425d416d82da145c1eb83c122e9145e2d88075120d0d661ac814507a6169410d80bf25b20ce419b82f70a2e1ac21e9c0bf10ee0f4c167946e87a70bdc1e9835990ee02fc08881451dfe4b6419b82f726d634aca6a8359059e1354207848490ef051471a82e887a70f4c24f484585ee0d6424f45179dfe34ac2a4852f07a61214207851709a912162d889c3133627cc51891f4867727e44fe899d13fe51d44da432f958e2c645d590a5174d05b643b8e45120e13b451240bf890a02fc39d816d065a183a0b6cc610d560d0c935824516ad02fe05f884105ee0514197833b226e321c88385052aaa3004217816d038648142cf433b865e0cec19680bf090a0bdc31a8e251a96441c21785051a5638bc24f9183108a0f3c8b348459c4e0914707432f865e3a72374cf3b02ba055c78b44338dd239ba197c32f017e0bdc21988299a961412374cdb90dd237c2219c485065e02fc1718841028a10cc24686350c5e11cc23682bf0dee4c0c073443385ee02fc0a291431a560cbc31a8e251b1210cc983818b1d890d668918ef9268e458a082cbcb159a2f3c8528b22813746845634025908a026c04280251e4e16bc04e8ba6817f02fc9108c5d2aa902fe08288ff05ee02fc2828d2b18d612141718841028a0d6410f82170f1b15cc245435985ee02fc2828d2b18d6041424286c106b20d0c1098d8511c21ac430f890a86b34dfc74883971a561414360834324d64c1c41790df120102fe4148485028a0b8c1ac821b043e02fc3c68edd020a23fa481c5d1145d1e36355878c86b304141ac88ff8d823e1a1acc1450902041424282e3108219fc1ac88ff1b7e51bc67c8057094a38545408e7691ff051424084ad0d5e0d0c93780dc8a2b026c43b83b71d4e009428a81931e3d0d66255958d00ae0d62082c82905ee04146958505090a23fc10f821b1ad202fc91489031d3a4c1c86f882f2b65240e9148d2b0a0a1f7c3608f910686052486f8ec491ff3d4c6ee890289172dec2458034820b0414414c33b24424142082c145090a0b8c43c810520d621048de8d690d3a12042ba865f0436087c05f8ddd13d229547a68efb0d5e0d0c555840f104a017c40888290332057447f4829905227b2555ccfb21a927a6082848520d635a434e814509020b8c2ba865f043627a42648f4d2b9e1f7a4f4c14513d229562528e2493d33d343ef84d51f2247ba460c1151181254e4a989e91ec9145679983b71e690416242814505c61a7442085150c9a29545c6956f0d5e3adc06e86350bde041252ac64d1d2251c48c886af1d6e037431a845b019e05242b18cd88a2b1b043668fdf01ba18d4067851492b7422c2fd46e99bb639943748dd090f31a742bd8878895300c41ce44858d820ba416f895b04bd0516242814500fe020493e801b03ce042440394530685128e47d839727f633e467595770951) (q (ReplayFast.packedGroup 6 0x4cec2a58c890fe60c5c7ea82f920f2084450388310de23eac19d957d1362243c4ca93c102b239fa19dca450a76265a0c6c2ab139a1564abe818c84630cec3348e591faa19841188fc9100a471c35b8609132227fa19dce59067617542aa433b9faa191c64487ff0eda39641798439044f32243f9874b0fea1d5c6a4933b08aa19a42ed90a505b253e41778257044e204c26e874284633f54330833b1f921aa440285d90baa173c3b691c72bb649542a583070462444c553433b9cb23f54323833b0aab173c4cd8aa709bb181c5fa433b8cd239643308c8926761fd43f987ff0eda0bcc19d8439a7fe444c51e433ba38e1d5c16c957d29f21f3412b90830a150bce595860714990bc64d590a50f610b3652888a3200d01ce03982f3059a0ba41698c1d17f22f6c40587a50676196c16b82d3183a2fe45ed880b0f4a1aa43af86db290a260c49894f922f60bc448682570c1225942ef8e030bee155219dc9d3166e2cf46698940859b0bcc0398bf905a60b343318c4e859b4ef44028b4f059a55f457f42f39d920ba457b831705f2282421c407385d22c14a5b8aa900e60bcc334878d0d8218e419d891f272e25e219dc33b26d6356a19dc5d5138e3edc19d42f394f21b0431c407385ae0bcc3c6807304c22b4498590a50422294a039c66909ba271c03989aa89bb356c66685c709b91e3641d855912ee47d2179c6690f1a177c32382f29097429451a42f395f2258491f87f30e961a8c425812b05e52aa672682e9160a52dc012865d07c62aa25aacccd1ab61754a3e4aa98cd254942558f370a5e13645aa91f510761ec4985821115512d5632395a520192c161748e8315ef28240124a2b9bfe09341208e1093ff566c8fa40738f6201cc98590a506da392a4c1c971180a47b457246398af6204c3668b54873f54d459442cd96f60b345158a1d142627fc3318fe2859b52141668663100a1d2c31c8aef073e2bda31cc2d921fe260c17842cd859a2c146238e3b0c7205c42884c398d3a47da619c247214130a61748b8d23212fae2a282e9171a2f86748887197ba3ea4029887095472a8c2fe8a9e97bf1abc9094b1d963a2a92143c30f050e4c9488947d98fb24ca200ac34f002a36325eecf2128192f562a081811b252e9e05d9127174d2f2e553830b16a110de0298436979337ac5654bc397562be25dccc131f6e2fba5dbc66f20112eae56f8fb715a92e9e0299552973f49e40134b8d976e3aec45c8daf05c656ea1fad36107e927e64fc8ccc96fb13ac49d49af8cde0b648db49ab935e0c2c4d54b43845a2d0a5bdcb7b143a14cc4ff4b7b8a7614d45f5433b86760c4c1868a4496f33c3c17184c296ab09ac8459378952b0844219493195de26fc6698930942308dc6ee950092132a5448340db86da036a179ca2714220bcc4844a9589ca283a549d5671f9d29ce54a809d17c1212e91f87f50f3e212c5aa8a9314e617548d64b558c0a181c5ef4b23842e571a58ec91b09ca2a4258cc11108ed2c5e0b88bc4961714fc7124ad9a3ce3ada555cd6900c9262661784e513112aa65258e8d13492a1e60b836d17e51be633f86f893e73ea44f9942695034a0c5b9497592122634a398974930730a409d898294e3060c95048f58cca2de244cc66319950f9e279848107ce12aa1c9c8991e5a377c0a98f8a86af15d4a99839305ca0d541ab865111e9296e18c85f6947f28fc7e5463d8c7a10ca52ac56b0b65294e4cb8539148d267e4cf85390a6a2a0a51fc659231928c6a3f896f237527e6335866f15f527ce02a88708e3306d408c81790e3251924cfc99f0a62268a4f4c537166127860ed89a48dab1984275847d0da927663b693e29387180c35449a1a7fe53e458a86031619266e30b89918af64d0a3ddc1190f7525be12b816920f912362468a248f9b3a4c5f244bb89761f3452f495b8cc6548a3e6c4bb0f99254e18487c10d521d943af9366926f152c304919e926b14dc9d1490d96aa264458291ed186521e626f831116391b1633f84f30d8a21e2485cf611f82054481e46e99d5a37a2013c6e9004e36e2422c3d7029a20ba41ac845106914069cd8500920324045cf49038306049a480c9011c7a0f0c8b04901879e0ed471f48ff8306149a280cf5f20763fdc4018e4687ff23fc28083fe91ff458471e83c122cd23be1ca8e848a030f341d98e3e8873140421c46218af618844ad48b3938a076c49b4877aafa2c321ebc31707ad21c64388fa8876f37841db902690e302ec067925c908b0c2c1878b16906b294c1848a5e905316ac2d490bc88f31a7c97c443f88f210fc8b083c722dd11e68ba847922fd20562f882708fd319d435b926110311f3618889ac8f1b1e34301860514e11e36543860717a91d065be89d88b6317ec15c85f48adf181460840a5814a21a22aacb3d12de2a5228bc6630cca25aa28ac5270a5a46949c78f0889770c4c18789e2891b076c5cb44858b1e34d223cc3b122d510fe1dd83b522c910e69f7913a876f0edc81444338cc64ce21ffce45076e45c21ebc55d23010f4e32d8341251d0dfe62485390a6224121bec6510cba074ca6e434187fe17ea19ccb5306162aa219bc8ef0a4d09de2728bdc828b195c05fce8f05d1009613b80251a1202fc01281450d821ac41678cdf0ade069c14c81e5251105b61758219147d051605f8025028a) (ReplayFast.packedGroup 6 0x1fec3ea873500e6008c09b8d492676115410788a913ee2b545f78b6b236a08b4309951f24560b1c5b882ed03b2076c08d93a6826f04dc03984cd026e089c0118ad517de429459441378baa008c09b8073041e161c53c8195031a107a0cac073041e3f144d341379ea6008c3238073041e4c2c5f740238baa008c09b81950d0612760f682f911fa0c5c4ee8309268a40920cac073041e180c20f8b75173632243f9957d2a6904de011860300e6083c9b581368047065424e8022899b0b3c1098d8511c255e43f74023859e01cc1098603041e19a498580230ada31446c288e12af2187ca3b449d844e180c039820f261628847868b4a844f185c4704195832a01cc301820f0cd2008c2b689a712663f220cad0650a5e01cc10786031f924c2c7a987b0831b01cc1078669032a475c189856d14f904de20f86690d0e1fd43e2859b06da2c3a039c2f1031a2fb40c682f1093a4ee40398227026e2d5224ec2df05e206343364073844e127403982df062e0bc40c6813715f213342d5947d247d16ae35287ff0eda228a266c6870fea1ffc5718b48844f0b7c72c849d044e0634178807327721332039c2df0d060c5c178818d00e621949e7884c899b0b7c178818d0cda21d4160829d0b8e0a5a113c2f1031a127435282df099a212c18b82270d8a228c3b191c70ece1d3c3fb87650eae19a441f8e630d6e13647a68f53139e4c0442f81710b56310a362c5d90b9e27bc3628a2690971a0c4338072899b1a9424e82df10960c5c11388a30ece1d8c3fb91c71cc619a4266959b0d6e1964a0b48a386460b0414e824b049e22d46fc44cd8ece1d8c3fb91c71cc6495426c84cd2b35089e178818d0d4a2d241138af890970634178884a90ef207c943483f831a0bc457c449d85be0bc40c68b9086af0db424e41958cd227f49cb899c831b063422782df13ba06362ea88a310ee0634459866f0d0e1fd43ff87570eda0b7c41f8325032a0d5a459c9b519121ffc4ec8924831b21dc45185d519123f243ff876d15aa0c942ea8c890ffe1db43fa875705e206349b388b290ef228c2ea82df157a322445f87f316ce21dc4eb48bf85be228c55e85d51cb20bc46448fc90fea1d5c58689a11a92429412b86092a222dba451c8bf0a76228c2ea8b9b0cde1a1c3fa87ff0eae1db441fd113107e4d9c4e5483f8d0620fc03948a38baa0b7c451866f117e14ec5b389d70d0e1fccabe89c0917f180c2ea8fc89147180c2ea82df13623f22449c9bb061a2ad2425cbed0c0e2a7a3ddc36917651e362e5919c8e8714f489646ef8a7a3f5a31ec69f16150d062c083408c7353ac7d74585a3f6013c98b45599d7a16120cec30d033914a607d8ee289d714a47d042f3836a1bba16fc2df0baa0bcc16786c1111218ba16fc2f305e20b7c01284eb16b6133c2ac806489d713ac17945c7a93e22d412f42df85e22fb401282df16b60bcc178923d04ae32245a485c71e1a287a2e3c7f50eae1a9457c94f916910b7e17984eb05e60bc4267855905d21acc360865705be52b494845598d821acc34e94ad05d64f4c78544eb8d6622d491e949f059e097a20fc63d19990cee29b836d29963eda179c33b05e63d4c03242f3804a18e4140833b05e6171c2758bd319121fd43e285c7117e1814334939704221d142ac86a72222107c667828a8ab332243fa85c70cd24e5c1808f53166913ae64487f50f8a22fc3ab836d0ab2063c2758743145214c44af8b291a923dac72a946b135e11543dd474399121fd41808b2889d713ac4af45c7950a1a0c56586691f6e29da179c74305e226a42e38ad705e63f241858b2a8b8f0bc430385c71f911d0e1788a9e85e71a9453c822705e518e61408b070ab10cee19d8683004a0a04583807286770cec032869d0d821ac429782f10baa173c5538bf51832263430384eb179647d219dcc890fea1f1417886830676133c5e48b84867732243fa833b0c721f143a18a891666574c18047439bd628dc8528a468c7332243fa91ad0f8a18e4ae98a7b06022cb231ccdeb1096291219dc2f1135219a419d89f9179617142e3c30b1691171651e90a514990cee64487f30e960bc41798bc3292a312a06ec10b01b90636352833b031914a604880950a51156634180728aab181c7e445098aea17ecae2884689bb151400d8fa888732cfc4498b3087ef116c40e43bd82120a721c6c17106050dee89a9139077a38b21abcad516d651fc59442f18d060ba4130909514120094a6942618b4a08c41308025071a0dec93b42618d06521c72c82f90cae0d5a118d53305023962039c073160a08c42ea85cf00ca266c6254231846219a40128c890fe61d2c0c6826113560fdc1788d4905b219fc99d89af05de18242a581350446171426b43f799121fd43e283f7138e10e452291ad09d6244221cc313117e0db44e243f799121fd43e2802515021ec46f58a4a84c3063464487f50eae19a419d8ccd073e2e6c3348ccd0a5e32243fa87570f8a4c04a7c90a5267605a428482570a963f946d08a07272e22fc1b08dfb04c2204c606433b94f2180c3028a45146a53e48528257102629ea0c6cc890fe619a441d818d199a29e41798227147a181c56b4231846214bc19d85d90baa576ca348558867708c42978fd519121fd43f987ff26761d5c3b6854b031a0cec5688b672226281c1fb8a528677)))) (q (q (ReplayFast.packedGroup 6 0x478c3468cdc90cf06c443381ae914b1514ab74895848a389a43fc35301023ae417480cf020e150478244a9803612a230cd2bf080d16c651591848a5b43147238247230912be25584af0c9e1abc349443d86a60ef404040c9804a0be421e8f150d7a0324907945900b23e7c2ae854509fa502c91490f30d263ddc0a6875d0c9a14b43668ef50c3216c441794af223210ba2d8cc5d247218d2296c54524521af444a8cc51f22528c0d9d2d518b9032601282f9087a06cc34780c909f901ee03a807b004d032602c86bd004a12944778381072a0e3c25095bb0cbe372c705889526da3e440a793eb0192049a0d9c02505f21af421e86931eee193410b821b1f3e06cc366852d1a9e10a42d8452d84360e3c7a6908b0a1110be4898923283e250a0d9cf9f0d7a3ddc10d86930ca2193c01288951b3a10bc0d992290a923e440c293eb0a5906ce0d98f4d114910f621e8daf09fa21fa21ed3b1004a0be443f86911ad2169410f82e31f3e167c32c85771c16225466091a509fa10f479b88a59f22053c0c481269147034468f4895a6f6329c31a488d862e240243fc02505f21af47a843ff862e0ffa26dc82f09b62d6444a81db2a2d0e4e1c98027104a2044127824502a236f243ec9ed03b62d7a383c6af100e06bc0e0870690ef42b422890b48ab3120c2ac40a5814a23da153c2c5174107e60fc82a721dd21d64d9879090cf070498d4865816e006c0298cfc902b1b042388385288a402a2f7c70f0bde2054a77483f86c222623d3c3190c59190e3d386431fb115662ac883e90a74afc206484d8a8a50946e940db8cc614dc06d4391a9720e4425746c58d8a3622425cfed15091eee2c38bd706da1eea41fc53d066d1fbe5ba87ee866f120c19b47efa23a2f8a3f0d3f516ed1edea9395588f6309a424446e38126023c14c45c78cae478a2cdc3191525161607080e30c4515a629b8b7689d73d4c47244d18baa04dc341831705f244fa1c6c2f902d90e0e2a380b120090cee2a380b11ffd0c067b787aa826f17543608023026e136418085450dc50c0609b84d90d060cec16f820f0bbe0e3453086030cde4c2c8eb8301170a15a41678213043241b471a848b26121cea19dc6c1004a06546a441378d82009401181370a4a15145ad8e8b041e19a434287f50f8a4ca419d8f19041e0b8c2a288f10b3629b473e83610caa120cab78bea86771b041c18dce826f1b0401184eb05be083c19d8e8b0a823d4c33486850fea1f142c281370c062f4c33185c709a22eda2e3cbe7214a2c9a2c2cff317710cee01184eb05be083c33486850fea1f143cf932906763052275c5471c4a3a8c43d85850e750cee19d8bf0891315045ae84ea860313642c3868305be3a442ef8acb170a322433f87f5291a1224a048301044916be1c194ec889f1b04919438da6fa257a112cb7d166106363f081aa826f19a45d5411b8c0a2a52011c5d5031a396401181370b4e15ec4098257031a046c22789dc823732243ff876d0fe6471c3fa87570cd2063472c85db02361adc1129247064646ec19281b908aa03e415286150ec221fc43e816e844b32243fa875715e226ec1c68ab48237063472c8ac102362c4a09bc1370cd21a1c3f9874b089e063441f8ac0826f19a434387ff0eda1fcc8e3818d1cb2176c18b82250d6e182409b85af248e0c8c19290c708aa0a9407c81b900c2082446e88528b5f19a434387f3238e1adc57d8387862e0822112c18d044a2e4c3f9874b0fdd08960c68ac0841345d42d790c6826f08dc63782090bed008e0c68e59004614fc51f87b108e248b41c381370046063472c853f08020894067818d1cb2008c200853f0b8d1ec60c68e5900461004a7b87b11b121b1433486870fe6471c0c68e59004619b43db483f97261fbe0c6949516251ede2c395db15d22bec0c68317074645d23d8c7b1031a396401186690d0e1fcc8e3866c8f63063472c8023080253dc51d86690d0e1fd43e28deb15f51d8e518904f0ebe182443b4137826e4cec32c952c8d8b100429f920709124aec8a28ee9039a1b1421d80ad111a0c649cc46c58c4a4e64600466da50e24dc92345c7a882558a0c6c5d5031a008c01285b388e236120c6c18d19121fd43ab80230cc6161c31e85b30cda171c7c487b7154519b664487f52a6e1edc52545b3804618f40c68c890fea1d5c33485b30b8e0c044d245c7aa62133474091148b6727449cb8996832b18249c041379b2204dc1349490831b0094011819519121fec3ea86c108e24ff40c68fcf0c1216cc18688930f1a2d2a2d9c669144215aca5285b2831b0654011869d0d82352c01293fd1912171c189866d031a2a12336cc89004618f40ca86c1004a4ff42e383130c270c3452445c78fea1f144d28deb144116ae20084831a1a0e0c6f49355039a4b12266ca970a6a26920cac69d19121fd40118e25004a14bc23893ab032a107e4448fce832b008c31e869d1c4a150c5428a97031b19a44d29019123504de8278ee90c12251208dcc890fea1d5c6a494f90c12095c2fb40238baa04dc72c8073041e008c3348c890fea1fcc3ab91c70236475c322908304ae2ed417f839f083d046e64487ff0eda1fd43ab8587004604dc72c8d490c124cec22a85db0d4a046c2d3951104ae26849e08323037203e415286150ec222a4452816e82371a9464487f30e96) (q (ReplayFast.packedGroup 6 0x15d404a83dd08ea559c52d82b5085d0a8e6b488870d3a170c151442fa1460cce199824f048e426a199ce21048a381a151c0e11b9615d42fb821b2115001e35e800682b3018c046844b2595012e151804b05f2075c74e81d505d20ccc0ac8e3502990cce0ea82e9021247ec0288f132886531c0a8842f066641fc12090ba86670a8c02582f91e26075469e82e9288604248fd80510b4a531c0a8842f09b20b5c1a983332102090485e442f86a6075c7e090c71de2513c0cc94a486670d2419985ad20ba3b34a6c90c0866705440eb8333026e163c76084510332513c51743339602455462c42a386a63b9407682a31a7a408c89c913308323d5c67386f30f36080c89a404b885e012c151d13b02be3d5a025c42f087e042c89c8353054604247ba8ee520f2408c899833308321bb43ba913f226a0d24025443f885e0d4c77282a320f247ec02891331eae057c89d8d3d227244fc89a834929b10a8e217835303aa013ca4e8e8f23f60ebc0858699287e44e48878ee5215244f404382a2885f10bc21f8485204631da242d28518ee0d4c02791fb0216034c19780cf293a19ec34885c10cb234bc67b42a380c20a8c294443f9c9a10be21f842f0942075c174890b08a2344c1208484894310fc69e86911b2d121e747887e890b3d140a88f9a887f10fc1a981d7289e056221fc1d7204210fa228cf3f02a23e5a21fc1d707ae1a4469e9023085e242cae6843f0b9634d4a2285a4887f56d469a85cb0bae27945b0442f829a13dc040807f019e006c0a443d798ee0564217840f06a63c7451083d70b9634d435e92510c9a3ddc6d2859e885f0ffc7f88f5c87ff057c0b18daa82b30ffc0a881591eb90ffe788815f1f790f5e8c1815f1ec10e0e80f824520210ab67a981b283e315147a6924329da121c4f941b3826e3962090c1ff024206cc2388383109e44342ba8fb0836707c4427805303fe09ac1eb80d101c21b040d9415b82b2056c6f841f183e2048404981ff1b6a35a491b94a117aa15820f8c1ff212e17bc31841b383e2201a090cdb5036604842a380cd109e3a4492580571d9e3ea20d9c1ff03663ec4845861b055a18c20d9c3d70d5e0484066884f2bae1b040d943d783fe09ac84b86b51b6904861ff83d7004a1af40ff812104d636d430d863287ff0f5c35e81ff04d636d4072869d23c611da1ebc0d121150e463329066866f0b3c14c923d1f9e17e4213957885c315d488642bd8cca4e22143c31700dd036618b80d8841b110c209871a84070ec48464161a53a4a9425e8451041a375a0a6c14d029e006c06791fa824b20bc5ac81251bda057c6dd412596b2367c6d1407b9f7212d2015c2670535008601282f9004219ec0158653062e01bc86d85c108be0af4a818cec8057009417c80210cf601ec87a8161171a15cc01582e3066e170432f86af24d204946794161804a0be403d8021050e393487a867b02c2015c1c882210f12080c2e041619ba612bc32c8691066d02fe05f90872236092472440bf817e3884126907080f7009417c802100f61a4417083370ae615f41438f1b05c20a1c79b80251d1e22340128e8f02c10cde33d90d91a150b867268020850f13f403d402b8cf61694974802b19060af487d40c9858a0a1a05fc24b049e37e203dc02505f231dc010c0250042195c05f83170c1d008606b802505f21af403d8ce309fa00847478ddd004a0c5c8798e452186091c8c1407b80420b8c064802505f201ec34782e100ae328c66e91a707350b86747802509fa3cdc446816183da0b849cd83170aba255c2078fbf1ebe054481d407b80420b8c747802505f2032403d8337234e3d346df8cf9029a062c70a82e103da48343ef831725a215640b094af12ea175c8c24337a73e0e5c2548cb7029a07b487984db07ad01ee0108e8f004a01ec7a684ab090e062c1ff82e1862e140203dc0211d1e009487983ff03da0c5c81c8e451eba05744ab4021804a0be435e842f19c60b84012802101023c5406880cf02160c5421f4021885e0b8401282f90192121434780210d1a12942508c95234e36fc7c8814d030a0c5c19b855d0b620c5c0f6807a8d1b009444682e08043009417c8485085e0b8435e8c930041121601281ed085e0be435e80c922823d34242868d0ab336fc4224485885e45042ac8f4d004a0be435e80c9090a1a369ef8d18890b36fc67c8485029a08dc18b81610b6352bc2d845598fbe0b820b0c31702c112165b194d4885f009417c84fd09450b8601282f90d7a10bc358848505d20c5c689843d05c215042ae939b0b610b86170814d004a07b427e84db12ad121601282f90d7a1ac42a284851e2a129418b87c6890b009417c86bd0d6215140648317090910be064802505f21af43468f15085e516447d82e91d160e5ca138d1304be386422085650dd24102217c68d01921564254814d09fa009418b8f1503da43cc26d91711f7a255425e842e8ab3009406483170d1a3c5417c86bd27be1f1c3478c9504be386422085650b624e6ca6d94fd0ab105869f0816102aa370a3e3cf4d004a0ba497f850183da157428044859e6e07b42ae939b22d240ec8c2848521091a3634680c90f8e554c27e47c794ce00945af8bbd13da2efc3e389568d1b009417c84a38d7a0ba4328869287230b8c02b821307221a4434791e32ad90e4647d84a30722) (ReplayFast.packedGroup 6 0x424c2f880ad081200cc79c40ad820642641509093054a42e407f80ad1ada387a001c05d0f2e1e4c50d85b7000601da30dc5d508da42c4074846a8bdf0f4485b45d5875e11b48588863215a0ec478a90aa8ba73f9c8398f988b87140484c45b1878242b22bec7e31fcd15e670290ad07870f0c85b45698a4249e2280d0e31c0911ce2638f9888db042c702811121c642621fed00f1c0a0e360ae8f4284c315e4a09406980d209842398e5907fa15f43f0838d172d01a628080690ad2097423682c51d5115a613084731cb20ff42be8a69071a3152280c57d08e6098472c83fd0c360e345a7447387fa11b4239850108da098403486a70fc2186c80b8675058a1566754955b2631140628084d11a461a74872450188da0ff4239c47308021a9c2e18609233e17e42a58257248e4caca7c447388da0ff413080691626444c988866c88db11b457d857d07fa50d434f852f1f3e394c57f84d115f111b6034943508da1a7c29782c51f3e2bfc9fc931d2a0911b61308ac087fb0ff442d82610ad201a416282750afa1a9c1918e590ece1fdc64493f90baa574c4d48501264d0ff62ac940884c3098434f852f1c490e3634f945884c301a413a852f071a0ff4691813704c2405a1fec2f71fde195c172438d871a405c360857d2812322c012438d8a5e0e3469186bf05ee3fbc441877c871b01a42978669272e41945344069871a01a431e806908da01641fe8d23026e405a236c0690d8216c21fec3fd00d21afc2d843fd871a01a42be852f1fde02d41fe806f059e4eec809823319d90ff616792aa871b01a4425852f28121a7c7cf885b026e0b544d4406980d2502428385690bde216c346838d0afa063c3538e591452176c33786870fea1fcc3ab874b0c6626bc8dd947f10be1c64a8f40698bde1a342e984d10afa02d429786a71a462e5c4768aff0d3e2d3c16c86b125020c5c31f8219042600d4739949107fa18ac238846d08e652ac93f806900fa10ba31fd55f2a26095c160924f05fd10ee64493c10fea1ffc0eb87570eda560421d83228ba715f402c838d0d4e2e446278b49099e32249e087f503ae1b5c3ab958108770b040b4942d24fd0e3621d8059189e10ec42d80591a46035c2e585d718a6127c31f838c887715f429780650d1e1f842b48059016a10045c8843b0ba611c424f468f8d1e016426890168d1f1a3c2ea805913511a3e032805909a22be43368b49102e1d5c518468d8bde2a94aec884b14962964346854b1476396477486590ec51a362f78aa50cd257644258a4b14b21ae440b8757147628c472c45698ad22daa319c9e91651189e14e8297015e1ec22f7c6bd0bde16c230dd26d166117be2be852f1f3e1a7ca0486571b0e0c5c307848723f60b449dd45b18afa5764abf884a8afb16c44f380230afa35f22e1c6750d4e1adc40b875729f225bc98045b196062cbc9b593a1270615f46be8e590aea1d8ca9d457da742156634f90e4802b018c04680148137026c4674519a2ba497a284d1290a1235a228ac6af015254846b84215842a0092280c121102501ee03d8bcc89fb14848ac44db88b22eb2262c6590cb6049a25ac3af1f9a55aca4490491ee2057472f44af81163542254cd11011e418a252d07703ce039a250c1210b411216360862e865f01946a44233803e0cbc3be801f065e00cc1198b57090a343c3074485890a007c197824518c108ce3558233267a320a242c01f065e1cea241c025062d0cbe93e807d01a6042c937832e88eb009472c445183a6417a206c02105cd0e6633a82ef2952491a16ac21b05e1060e33d81738d7a008434a4123812a048c8d18173081a101c6b48dcb01ca034c071845f0a121e9c318828f0d820b520b9c12302e618c42f685a10b3e015c8d1845f0812185c31a86bd012a060c1cc848310623a6c8de8681099643521ccc1832346048c0b986310bda117c2048617012a16842cf8057073218d435e86af1d423a6c50491bd0a4e1a0426592a08307048c0b98631234618d435e85ed0fc6555404a845116ba060c17c90f088a346f42d042a38e9201da0b9d1a322da425c34f81730a36416442384090d621b0410d844082e70a8c2d081730547468c32c857528322f7c28a4173812a468c091869f0b3e015c0b986271b16117c20490590a3256447bd82a323ce46f45048e9b08a20bdc17344518d02051c48142a3843605cc31391a308be362c7bd869f20b214642cf8057012a38641518e9b1412435421fc2e705f2516c0a742a3812a46f20b9d1a30b3e425c09180950c5a05cc42386af0d820394069845d0e86149c7bd8491272a0b520b9c4090aea447a091c09508ae0a8c2ba8dcb1ad24b1c1aa805702463a8474d4123824611d415185751ad2372c22b92c702e6193c21f83dd085e18a488f443f927e07f4987875d2462204c35788ff00d1048e1518dcb114638bc1518d6908ae1a742ba8dcb258e22ac24181731062048c3fc84770222042c21f86811e9a1a3c01b4247848e114472f82451c1111461278822848f44947118247213910fe151869d0aea35a46e58457258e22ac24181731062048c33e84770222042c01b82b5804a0be2091c65f2422048c3ae42a3a6b636749ec41739ad2372c02b8457012a0d542ba82a327d605f40b984c51d3505ce22b8d69258e15d40b98f4d115505ce15181731ad2))) (q (ReplayFast.packedGroup 6 0x42bc04a845723ce0d12058d0b301623b2c20b8bd126fa14345f990b5241a1a5a083c00f201e42cc0aa8f9923fe02c420781ae81630434858800f201e345c08381a1034e3d0c0ee84110162109c21890af21560d2c0f58e0524fa482c1d790b306de42b40aa844b114e3e643b89499254a3fbc0ef83a483d70434858800f201e041c7a181a71a2e054c7cc819325e90776007900f1e86077470281531f32043485892f503d60cc485441eb806e0776007900f020e06847a181a7021a42c493e909107c242cc0aa8f992b625262083c00f201e00140f583531c0a003c80781c3020e3e62086c00f201e3d0c0868e0502a63e6485481dd006d087668b8193915a42a2086c353043a3e6408690b302aa3d0a086c21d1f3204340c990aa843b0874007900f03ba42a210ec005021a42ac6c78e05043a0f5485b421d800a04348558d8f1c3e04348558057043a351c857421d843a063c7658005021a42ac6c78e0500721054221820a843b003c807800503d60714854420b81e2082a086c005021a0ebc1e480811c090436086800f201e05f694f90a8821b170c765810d0032006c027905b216e163c794817d2159066e0c781970ffa3f9a0bec419008a003c8078349047e0dcc4ac877125324a9485a8205097a12c40a8ccd51f31003e0078f9902a23d0a086c00523f502b620c9088801f42dc007838d1c0a02b40868d3d216102b605690b2821b4054258902320e642b485590b5076a3abc102400f871a38140028f4302be003c85940e9800a003e6af902321563f9c7a1819126a2003c1d783e1216221dc07d819b01570d4c765400f810200160748ecb01fe38140819099000a42d4055900f08da42c42ea810d2126003c1498e1e821b0174045846a801f003c068817c81d33d0c23690b1000a42d4055900f088e175407480410332066c855810d04174754050410d821a11b485880d30822105496390ae82fb082c135410d8a0e043423690b1000a42d4223800f019e06e40be8f99043a155c3de92b70fe23d0a10ec00500cd066e20c91d50dfd05f608f8148800b50fc23690b109620014855817d0336381432086df03cf4a9410290ac82fb05f40cdd0ad000a42ac07f8ecb08da42c420c84b1040a1dec37582f282fb003c0be811f1a9905f600290ab08da42c485680d3019e034486b8d411d9610640cd40058962003c23690b1215205f485984c7215a3e640c990231c0a00147b4900f2432462c7f3919903ce32c20c9d023020e38120bec4d9001e194432e84d3001e194432e811f2919041e0a98f428203408c85940ad82be3d0a021c6f11f31001600290ac801f11b4858800f088a42b2007c00f1d96010c85980ad1c0a0404807816308da42c443680ad1c0a00ec7a1400f8196034c00780d1020e403c8669099015a140208cc443215d041e0568e050072010c859800f0baa11b48588dd502c61b8437286eb0e5a31fc7f381072156087420884150835041e0568e05008642cc01c85d51baa1b84375846d2162106410e40ada15a03fc7658107201e010c859800f08da42c406580ad215601441fe8411082a42bc1aa817d289a538c27e85071fce064c0da843502f2044c08c8c391f32132c70644358e421e6c45043fd88da42c4083900f01fe3b2c02190b318461e54375821c85e703fc7658107201e08766738f42815b041c80780ff1d9611b4858841918461e5c3ba88a71e85010e00790ad00863b2c05683fd215611b40848631215236c423690b10832175428382f31fce1484857821d096250fa179c46d21621064083900f05e6045c7a143fda04602b20cdc0d308da42c407482030f2e4b2472b84b1040902b606580d3001e03448568043015a403c86685c2815b3b2c702846d216211142ea80e903ae02b41fe872b0f2e066c855846518fe104420a841d9fce106ea7390ae8337111420c8466808711b4858800f215a03fc7028101201e00140698d672151001625884c7000a3e62007d0b5215a003c7658043021b403c055c10d2132041c2804043810e018c23690b10baa14a4055846d2162111c2ea819b1c0a042484c82a12126186c3cb8795259234fc3758043215e0d3c20a826f1e4a0fc425e827f9fce141c93c8f98808711b4858827f0086416c0ff8f3884ff104420c849b06aa42aa0cdc1b90156182423690b1088e175407480d31a2a00e405686ed0f2e1ef42328411082a106c20e8419215e42ac1aa92c70936141c84985570ce645ec13f819b013d02ae85c80ab21320424702810d201e175423690b1101e02b43cb42498a0e4b1a056c5d514360e3496940ab810e018c23690b1088e175407480cf054a11243c98787193a06fc7f38f99023a0522007d0ad00c642d42ea846d2162040c0809099201e003c857808d015642e41528528815742bc1a78101201e040c84c80ff1c0a018c23690b1216a111c2ea80e90c12092485580ad082202ac21a84650f2a34fc854910129ca3f9a124c03f041a104c3cb87951eaa251c12487751a7e0a841b987d91ccd02b6857808d0202403c081909900c611b485885d5015a424c235c2a10a5102b608180ff1c3e0a4c09091da801f11b485884470baa03a42358101201e03fc702806308da42c422385d501d21e5c3c992c9015a16dc0018c9d001e435c7f383a509624052056c1032132034c15282a12172) (q (ReplayFast.packedGroup 6 0x22d4702813101ea03cc84c900f067a3e12062c1dd0a4605b47658193216a109c85980c51402070445a92d1201e381445890aa818b077428d8f4d1a2e00140b68ecb084e42cc7a18d01018a4b449b490ab00e612547cf8a0a818b07740b68ecb032642d42138457216602541f681a116ba403c0628409041638140798130841701348488035057e160a062cf43001e0d1c1aa90ab215a12541d984b3018907760b68ecb032642d4213845721663d0c00792cf080e42ac8568347092a07720c9c4270a42073427e803124b905b60b6900f032642d42be816d201e064c85a8f43033202b48598117036a0f2c0e881a30e0a412c20d90ab0e521584957954283471cac158416da16602547a1800f0346381407590ad07824b4c0b68fe7032e1c0c12c80ad07fa42aa0b6c3ed034605b410590b484f3063c0c441a3a16642b413c90ab083a42c41dc81a284f342b485982b906c63e641d9827886c742cc7a1800f000a070c03e801b00a2052c8558eff11210ae685690b31e86003c1d781a3083a42ac85b849504f23e6415c90b511761dec9458db7081e3f9a15ccc5723fe4804a76897100ca04dc6b4896a84f342b47a184950082003c25b82792572031c4604279892a3d1a0d1d0ad1e86003c85880ad01e2063c0cb8fe723fe3e6410581a32169082e290845d242d068e222816126a5064e1f6816d1e8642cc00780ed0372066405681e1083a1cac85592c902d505b670280eb026342cc8578f431c0a00ec00781311e0e42c2098d0b31e86381401d800f000a115c0988477075e01dc36f92a5253a23547cc816d1b3a42b485b84b30346073c854416da16642ac0b5c8bb215904c67a1803b001e001468b8411084e10942118ecb21560f34159818f0332065c8078fe703263e12083c16b00ed004e0568331015a3d0c020800f05664b4c40084110dbe1b84952928b020e004c68d8fe68027426406b8f43001e04c431490b902da42b47b3834700260d8c44e416da172211c6ce90af215a0d3c7b34131a13209d402b8f43001e213c8c781ff0b3a04bc7a18113022a318c7cc85f5039237da083c27500ae3d0c020800f04f2424c42781ff0b3a04bc15c82710226318c2fa40ada16203c47a18041001e041c859816d21560f1424a86ff015a1bb4009813082db041c7a18041216242b422290b3001e00144368d8f1c09041e85690b11e8601042228107215610641d8820a820f041c00283df0105041e858800f1c0a218c96986e70f3642b40788d1c82030014215809506aa05b4893403989620254007800502020ebc1ef83db215a381485890b725a6111436f92a50756256422f8039020e403a080c1012162115c224c42303963174807410182020c547024101820200e4224900e80733d0c0cc80388893040404a80050892117c0834449a17242a40078f43008203c403b86e70f364a7c2249098862b0014041410188c642b41dc810110c509667a18197022e1b7c37080790dd60c540bc41779e863f9c0cb8e050076017408b8089001e42ac6ba90b1215a45e41a4880125a642dc36f86e1254a01e436186eb1ece07d418a90b902f205dc2f686290c4a141c12c82f50d9a09ac84943159e86065c00281bd216a42a422e92091d2e0c52235cf43001e3e640db846b08223412235cf9908d61c142218f43022a066400792632156335c85983e100cf0014033446b88863d0c00286ed19ce104420b90ab07ba019ea6a806688873d0c08a81990082003c67a87f08397115c00281cb088638120e5c46b215a11b436f92a5000a126c85590b711be42e415f81cb1a01126e22b80051ee511b60798f43007642b400783c300ed11ae7a1800f1fce045c0c881b508d6381401d80f308da1cac3948a1b255e01dc0bc83fd22f111b62358e0501e63d0c7f381b50322003c0f0446b88ae0014221c3e108ed106e7a18191022e003c859841b19ae381420e90aa886b339c76542b1800a340421a9099056242a221ac1b5001e03e40f042bf857e42a220ec35500a20f746d9441b9e8606d482b90b101e61c0c8558561215a141c1e088e8879706d47a181171f320f2c70280f3186e1c0c38e90ab02f20ff6283856087973e647a18117001e498c8558cd70e024a7483790ac874b22eca188cd6871b12c425e90151f310dce31a8c750b4108363208cbb041904ce70286410dc24a2c0994345879642da01fc03f1ba9072e0e590a88663498c7024119882210ac08c8464807303ac00792d300721b9485a872d29fd0c56849899321310bce0dd8787053e0c5485442b3a5a603ac6b941e3a15a003c0798cc312b23904854414388b2410a01ed2a5253a0e940098142807303ec007803925a61b8437286eb0e5a028483d8c7f08221072001c80f037203ec00787970f32000c50d872d25a600f40f18ecb0586416c96c9098847f00143bc90b902f734448544009a16e38140078d172592286c96980771d96002401b817b0fca25641598c8483d74c5485b40b1878602c2022c205008a10643db41df876242b20eec3b31eb5068e2ed80d7215a00140738319053e42e44ac84532a5105f6a9584f0821b0f0425b80b182d64b4a007c0b1001e403c0be8036820f323485440b1821a42c469e8f432166043485892632156003c8078155092a3e640e191ff0df653b408386af0a8e15040d18fe70162) (ReplayFast.packedGroup 6 0x2ae0e892ac812b000c85790ad08960d3c01c80712156010c3ca90b101f6221203cc1b5036e174a021cd3f000642bc00280432162116423b84111ac60fc2021cd3f008501c68568003215e01e47a14039a15a000c8578f43075e01c401c80798962131c13781011f3101c61d78003215e42b41a7844b1e86003c00283db07be42c470290b701f600ec03b80d70dbe4a941d3817b12b100e600190af215a112c855803907c238140f190b68087358c4134039a156000c85790b1082603ec85690b700723f9c0e682030f2e1e549648d3f19de209c4ac8507287100e685880fb1e86003c01c8191022e012476f4039800642bc20982028007000c7658079201e3d0c0cc80ad007242ac0248043001e072c2088d3d1c0a45e4159400d875e49f2001d0ad00f2403c001842721623d0c01c90ab001e00347f38089022e06d40c88071016e02ac04a8005053e03ac07340c78be21c3a038c44500c603ec0248070801b02dc0558003084e42c401c90ab0762111403c900f01f6010c04a800f000a0734073829f0fd612c42638f99036e003205bc003084e42c401c90ab0762111403c900f01f610447a1800f216a031c0dc81e108ca06443cb8fe725920e3410240ab8006109c858803921560ec42228079201e03ec2088f43001e11741fc90b5018e06e40f08465031e06443c98fe702c244847cc400380f2403c01c90ab001e02ac85880fb016e117400140b7815642c403c900f007242ac0218f4301d202dc25884c7215a3e6422283b11a0e040690d87f0816f02dc70288b501d201e43f581ab0a82157c075c1d3215102de05590b1016e03a403c900f1e861fac4018fe681d301e480780ab216203ec01c90ab001e000e85a81b9018e07840c788b51c0a0f2400140c7a15a1c9c05b800f007242ac3958a1b0c82381496490b500f2403c0218205071a0584060c0e91f3102de01c81df215502ae03c900f0396010a03cc0392156010c00780051a2e031c76580ab08ae109c62e90ad07c2018c70290b700f2038414f80eb217216fc4ac88df08a6237466180c1016d03ae2138457012a189418c94ad26ca102205bce0525924b2c07a9099086e050203cc0ab08ae031c765842718ba0ebc8568039215602547a1800f000a25cc131860d216a21dc7f38f99097a045c03c8dd6815742c4856800f007242ac0558e050c821b9c3cd8a1b01ee017407580c71d9604047cc8cd5016e070c00d8fe7011204c40de90b508ba395a098c445007242ac04a800525960a7c073845f217212bc15290930406426408ec41121c1040622280eb0202003c01c90ab0156381432086df253a286c07b805d000a375c85a87eb12e63f9c14f808903764b2a080cf43022604540a840eb807242ac00780eb0dbe19040558e0481d712c401c81e7215502ae05580c780863d0c0638d3d033602b2063c101012e38140758e05096200e485580431e86003c856917905461b7c952929d1a0e031c43b870b08e5040601c80431e8604047f38197015a34f48bc804300723d0c0808fe7032e02b469e8e052156012404a800f05662004208827502ed040601c90ab1e86003c05b8f99022a3d2c85a90ad10ee375c25e87130f06341c062c3b5216d02ee6eb84bd00f31c4c3c18d068073010c7a1800f02023b2c01c90ad00f242c405680f10332065c8078fe703e6381443182a30dbe02dc7cc81611e9642d205bc11d19a901e6021845707b61122021c16d1d9602dc0268079216a42cc7a18005215a12cc02180b90822109c21590b121560814a9388a6808701e485a90b3215a3d0c0218fe7022e05b4765800f031e0e9408090aa816f01e485a816d1d9642cc1f68d171c0a04c40c980f501e642c484c900f084e10dc85683c11b0212cc7a1800f25a201cc855849502fa22ea03cc07902da3b2c05b80b51e86010c7f38005017606448f5900e817705b47658079016e02d421590ab000a068c80795b11f1a25ca05bcf43216605b47658079085642ac24a8049084e42c41e2841100863f9c08b800f000a02ec05b818f19ae1c243bb83750b0e0d9417540bb9e8642cc007804d026501e622e8f4300863f9c08b816d1d9642cc0078005018a42ac03c80bd017642440c7801f1c0a335c38184070e020304283856680f33d0c06290ab009211740218fe7022e02240b68ecb2166001413a8079003e013402984072832381482d85070bb601741e688e9201e25cc14f8267212607dc132873d0d960d248564079818a42ac22e8f4300863f9c08b816d1d9642cc00780050172063c66b870100f2068c80781a703ba102c607850702f206ec6388f9883473d0c85980431fce045c0078cd70e0a06d479590b1034607441e541dd83563a2c8548335062d03160b681011d95010e02190b50a42073413c80c5216242cc0b68ecb008642d422e8521259e42ac7a18495009207747cc94010342162480741dd808615a485a4043818a42c40b68ecb2166003c02181dd0342403c0dc80fb03c21cbc3cd85ef101d0776021816d1d960fb406290b1032642cc7a188b5085642ac3d584951409010e0b68ecb07da031485881932166111c7a1818f116a104421590ab078a07742328797256e235402141dd818a42c40b68ecb031e03f4a2a90988327381407b8130818b05b476583ed000a345c2138193216a077428d80c5031e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c08a8003215e0d3c225800f000a1dec3bf8d3f24320fcc6eb918b216a3f9c85480911a2200466a18ee6801b3e648568003215e3d0c0078e05007600342bc801304dd003670280011f3242b4004900f096212f485a81c7001a4fac431400d9e8600ec00190af215a112c007800d216203dc8348076801b0024103900e80033d0c7cc8115000642bc856844b0012403c0078411000242c400690ab082e3b2c0088e0522f202ec85a81c70286012468380138efe1e0c90c86e72a1e1c2a008cf43022a000c857844b0012403c007804d116a20b4905818f1fce42cc0dd83b3096e335c01e8700801b3e6400090b1082242b4002800d1d96004470283dd29aa42d40df8009201e004470281f3216612dc7a18003215e003c38587130f0609bc1df90b68023000c857800f002204348594011800642bc00783db00ce02c2006cf99000242c42088003215e42b42258009201e3d0c0078d1725a206840d38fe70376003484c92631c0a00ec07a801121660f6c62e845b1f3e16fc85b80cd11c900461e084b700ee00f436f400d9b024b42000c4111e86045400190af215a0d3c0318009201e02340078005082a104c76590ab00aa4a5c893882d031e069c7f381bb001a03dc07e8e05213207cc14882952166424c82d84b7000207dc367400d83763d0c08a90ad0012403c00190af001a1c3495b92af02b205e414f850d216a071c6a0846121720a9415490990522424a006c1bb08c63d0c08a8003215e42b422580630012403c046800f0e16375c25b90b52166071c0f98e0510c600ec03b821d05e61b7a004c00f000a00340dc80132162025407d8ecb002242ac01c84111a52063c0f080090e5500e601c80098012004c04a8ecb215a00fc93e8862807f000c857834f14364b2400990b101f63d0c0079547008653d47024039802642c407d8003215e1e5c23440118012004c04a8ecb2162000c857800f041a43da004d0ad075e004c04a8ecb001a42c407d81b9000642bc0078005069e00e48558009216612ccaa3877f25921cb40084039800642bc1a7800d002642c407d844d001e104c10684651c0a1e5c02192c92a8d00261d78013012a3b2c00690b101f606e4007800507be002439580118f2e00440f04013801a06e400190af1e86003c00990ab009200e401f805d075e0f8470290ad01e601dc50d815880bb004c855800d0372000c8578f43001e01c402e8eca80e300fc00990ad00e2230c8bc407180723d0c00990ab009200340dc8003215e003c03c81592592286c03b826f0086381202ec4171a0900fe859803f0f5e3d0c006801321561254007805d068a13ba02ec4b3215900fe00990ab001a4a940b54039807200fc70290ad00870034259838d097a0304859403f802642ac87c801321560034856800f1e86012406180770dbe000c857844d198605847cc803f213218a44ac90b68073030c7a180132156012400190af001e00e470290ad22f2041a01cc0391f3200342a580031e86010c08981171fce072493c86f12982052a021c0391f3200fc84c804321260aa431490b8808700e47cc803f2132004c855800d000642bc7a1800f0c5242e48568043074a42cc4618ecb082e42dc6738ce511bd010e7a1818f03323294765403f800a0a8415290a9212642e404986f68073004c8558f43001a1fc401c8e0508863b2c93e8f43022a000c857844d001e0ebc05d90ac8073486437280c3002642ac00781ea8027004c93185788027004c198800d03723d0c007803b01e63572009cf43031e06649688eca801b000c857800d089642b2006c00d215100460c781191a51003601c90b3216a000c8578f43000a074c006845920be424c00890ab009212541a580131c0a01741e680f3007e1b7c3708a1b0ede1dcc1b884171d96023c68890b9095e20240da81b704fd004e7a18039216600448558495216a000c857800f000a004c85c88cd1a223b2c04884170a9a045c7f34013802242d40e98005001a116482f90930552000c85785e1215642dc85688df0b521e02008c00d066200e485985b101e63d0c01d90b503a60014006845920be00e48598dd50dc21bac0088ecb0332027c13e8013216d0046370928b0dbe1ce47a1803b03a6001422c905f2126000c857800f011e33149688d1104ea063c85c8cff002204ba006c03921663d0c00790b1001a381401d886c801b00e485990b1000a42d404a8ecb011e344485c800d215a000c857834f216e40749648797114100e601c90ad008603148554043807242b481183c31c0900e685a80391e86003c00280430156381401d80f300ee1b84375807108b211dc2088431086901c60078f43216a02ac702803b01e601dc373879b0dbe286c02190ad21620254765805500e23e640db80eb016d01c685a8043012a3b2c02a90b100e242b40078f430156381401d80f300ee1b7c373879b1436074405b81b5202a3f9a05bc08f000642bc2258063011a00143c3829f047e039c84c8461217212bc849811d08cd02ae0218039062902567a181990159010e01c804300f303b407990f71d95010e04a8003215e42b4225834f007201c4855804300c60234002807926960a7c055808f09b642a2055c00500e2025422c800f1e8642ac0248003215e42b4225834f0072010c37080771c0a018c046807926960a7c055846b1d95) (ReplayFast.packedGroup 6 0x441b584e90d7a02445948603235a04343998785169a0f6404c8463169608b405893ad04a903f607480d281eb2c7c49d802516262d242eb8b4f09da1a2c3fa80f501fa0d841b48301165103f65a780fd01222ca207ed34f055a2d2a07ac93b09da1e7c3348b49002201a41b584e72a7255246e3843916522d3459c86c5149503ae3a587c281a724ec55a86bd1696034c5a4928d167204ec2e580eb2a9a03f2075cb3916962ad458f83a301e9034e35e8b4b156a18e49468b1f16720e8ca868f3c81232ad42688b4f0d7a024458f8d89167e516c59c927b002211ec49d84df0a9e1eb2064c6bd156a1b4417b8b4b2a1a010a048c5d701222d341d78ab509a22d3c35e8d89167e0324a9b80d3002211f40758ef281a71af40698b4b01d351240c140c98bae02445a685fd075e13445a786bd022a47942e3924309ea1032048c69d156a04040118b4f01322d2c33b822d01221f4452a8609256a2c7c01280c90422292c2c18237070d024655a869d0202008c5a78099169619dc4e585870f8a03a46f592b52776292c30482c1059e02445894101a8b2040208ac0110ada04543e287db2a0e164c2ca929314960d8410785e9165104562ed81b3169e2ad43e8810d1652516442e8b4b0da20c5c6b2410d8fa22ad407b8b4b0cee08b47be8a5481ef176c0d98b4f0ada004463b84d901ee037c58f945b1671026635e861706be0264317410796262ad45a7866f1cb20c5c2bd810116920b541788a4b0c42085c01f91130c121d9c42387f718f2422c867868701a20ccc388910d024504062688b4e81fb18e45a484f9156a31dc6bb8b4b045a172c18b90c729363f0207dc4f5270903de63b801106d624ec36880750bae0c5c8b590231c9103d609d84b481e72d2c49d8b39163e56d472e40efa8b62c7c49d80751d1e2ad437a8b4b1bba53ca076c6bd070a11c4a2240e996922c7c55a8b4b09a22d3c3e285c916521e7c2e886bd1b1203a4008836b087203ae274893a81d31af4069c58b013e2d32064cab5169615ac2e880c90f8a1724994859716522d341b584d10d3a00448d38b4e81931744116873304a601d449d40c594e6284a061cb3d128204ec55c40c18ada226205dc4f9133102de1c48d6881631e343e791aa815b527c9358296815755ac9338342814f498c38885a4814345f47e08e491de245d40869182813f182c42e881b250d025609581db0e2d024e32986b081230c4498c4079a6e218b203bc25d019101c63008fc880cf19c498c40638a76181c3f6405d88823f7a027c1ff04da4fa47d6404d8cfe2dcc2798f9c809319fc26b934d0caa1964245404780ca1cea021c22d000100ee2208e191a7500e623e851280232b7c01c878f002200ec17b803d9422000201cc03b0da2004601d86bd15be2ddc0088765102e4a1c304862f05824cb4598401195be2ddc008803d1822198c034875716620c2416c82ff0f82095c40993488023304c01e8c1100722a140088042807b00e402c8a8480232b7c6ee878f182600e4542821b043230442e5803d0076516c008403d982630442e58969175e01fc03a8e12807700ec60884d1182d00ee60b803905aa2a12007c5710c16003a01cc04716ee00ec6088039026e305a01cc03b1822011c5bb86d105ee00946098feb0b9600e401e8ade8077011c5bb86c100922b7c368878f2a1a00ea024c049182e19a40238b7700d200948a38bd31ea6181c0328ccd06162cc2024cc1715be304c8528b30808f01a40248c110cc6011c9d94049858a2b7c598830f0cea4c64754860904ae09744238c14808f2b7c18782750c0a18043038c11182a2f4c0248c171b961af46b494a1084619d431a82c1008d01263008c150c0a304456f830f0cde0b14023cadf0ab22cc2021cb770b96169c3388043182e4fe43ff876d12d22cc4034830927824cb466681db0582180c502829d016a2f4a021c6bd18262ddc56f866300d2010c4a98b3080872b7c5bb85872692180c7458bd30a7e151c6038a05162e2cc201fc30f058a4c6201ec64d0cf61e3c01f856f007900fe8868bd30c0e1e3c01ecd2500d200ec9d98b7680770bdc00040398cf61af4a864013881e2b6ca1b8526802325a45ff8adf02763e9493390c6801f180412e82d90bc900268b68009009e5204591400d801a314a004c009001e49046c7400f80120f7c1c2804f28b647ec6d280cf01a61aac3578d030246003c26a811f087d003e17c85630e3e0604878400d983e44fa004d49d1752013c8fd81d5021635a4a7040059c1e22547364003870640f2000c0010012403c0e18cc8800342b4004900f000a3e640068001097a12dc85a90b323d6063c1a98ecb1a7a02b2000c00d00023d0c7cc8115000642bc856834f0896018c004900f011a004c137800f0e1a34fc3758d8d07e6141c2ed8011216a14347f38039031e06847658041014203bc05386c7213209d40fa825b27d2424a01cc009201e07041d78df3030d00468568003215e0d3c2258f990002004c1d6800f0e1a34fc1f985db0b4e00448548461161100468568003215e0d3c2258f990002004c1d6800f0e1a34fc1f9860b2171003e00190af215a3e64000801304de0ebc1a7844b001a3d0c08a8063011a003c0028dd7231642d47f390a90e22416c023801107e61e2c36581f71a86424a008c0050122344400180108027)) (q (ReplayFast.packedGroup 6 0x5d661282351da101be907806f045e1af46718089011a022c44588c5012200446a283a080df1af40374159a4f219f49a684d70c32038c410406f834a3a2c0378f9e81e34574951925c80df0234043808b0d3e08bc0378c8f01e2326a037c22f24761a7c05a8159168a09cc03780e50815056611786c9011a022c65c8d33101a16f469b40ff9b6a4de413840f1a5460562065c8eb05ee1b4450888dd008621ba05dc5410c4e575c24440a38612024203ec2f91ded014605d81f0808b12c4014801905f207b40658f2f00fa3acc814804520560d3c020827500a240b4078841501461bb4964954722964002028c2f903da3e44451831d2049011600c80cb03da0be403e90291d6600a4258849302ea01440188dbf1e82409c022902c80a300a400c8175019607b417c807d20523acc24084b1092601442569027008a40b411d810b01fd014667c8c630ac20144800849e82eb0be46fe8f3680fb0be400c8029116a07b403e80cb01ff0edc24f407d83da22d46df92d11a52033c6818149113e0dec4ab401f8052009200cc02918fa0ad42a284810052006403e9243109a374c00f877d039101f600c854518fa0be4a6282fd269a0b9a00fc1f300fa03fc0d84019805200940148019003e15140c38175016a400c433873f1f8649fa0c3c545249200a406641758a8a12046e98029073606f49da88670539007e2a292491cb20be42408dd3081e007c3eb8381030e06c496a873f18ba070490e8174830f068493e80df913e262a00cc54524920be42408dd300523a2c06f81cb0032007c1aa84bf0c4a127c71881870e2203fc38340198902374c01480190735072e2a292491d16037c17c8029016a400c383873f03824bb40bac31d06f6127a083c2f903da40c4065c163004634d2026c317204900a60ba838b071213cc24089eb009a00a406580d523f605247518107019603540f4802902920be4253883d004620e2026c3e7009a072c17c404d809a3612083c67d09a501364f5817509e612049688e35009a0b94941948d0cfa1acc17c404d89e605d471a89eb25a20e2c1bc8d0d0902084c7a6946905ce03ec17c8841006a013408381d109aa45340a3802b04ce559a0e8d4b5285d013602694b5060d041e17c86af020e3ac20e5c67d1aed07263608ce2837f3a3c39d41bd8eaa374a015c5f727e617ea00cc0190d3a338c05784dd276e14540158402830f49f41de807c80af006c02b93b71ba6061a0b1c48d1315056e62d815b02c5046e2b585cb023506ee09b84ce8373527c6f2829682c737440b18f9480ab0e7402a829c836f0d4c678829c836b0aec6f2833e835708cc1ad41a394c64d8c78c4161834613640328683297a05844c4947d11720b544848b1d0c0239a20b0c9890bfa52f426c806527da06ac64487f50f8a05820d5c5fd034601947e48909061a2fda0d1c1ab034613647a68068835701a426c8f4d27da01a426c81ab09ca308429985af04ed06ae034897b0a6616bc4af41a389b23d2427092530fde0dbc034419b84360b920ccc4f509f200820cbc309195506460c8891a832735dc27a80208323278452c417d8cc623d20bdca3d026e29020bcc8f1114905de109829c80ef180403b416d89d200420b5c033183505865ad852529da0b8c73d40c98c2e032201fc675007d01161d8804482b31a7c28c41518a6e0d5a0a5cfcb14b5050e5d380bc82834254118413386124962098d401284504be34f8c28823b087c5914119819621ea007c30b001d045e34e869f04663bf208acebb01f60082086c2c10c5d041e147862f07ee18d2080d05515fd03f6747843c81ef3774637923c81e70aec00040398f3e1ed401c40efa56a11c430e927119c20ddc60d40ed81da402a064c57b0d7a5644064862e81bf02dc06640d38aea128423c8508819346549b8409181222c4c0648b4f01a604dc5a440d381922d3c178821701de034c5a585bb1672451c5948ab5043e01645258661110224ec5fb91c502761fcc3fb87a9246a2cfc03189cb11e612645ea84ff246e2aac7e840638626018a069c0c9169e2ad41788217041e01640488b1301de22042d393f90b9e08b411b87fb04a21cd43ea82c104a6217449d806b169a49043608cdb090a02dc6b494a10c6a2094112812307b61bdc8cb8dcc819302440648b12812303bc55a80f3169203f45a786bd28b6024459c8b290c06034c5a58c7701321b6426c8b4d1276004470180f70ada04ec1b687a30f3a1f243a5859904820bb2069c091165203bca2d8b390b4e15ac2e580d30022037c26f893a81fb03cc2688b4881e70c8408680f3169e041cae140f380b2292c07982c50642297407e810101dd043602c80fd064203bc5258a5d058a03cc7e48b4f020318e4008866523d103f619080ef00d218e44798b4f2a6e0e7c2d58e5881e703bc3008607169a0b8459440ef81de2d3c07e8939163e03cc5a585cd0cd61a143ff876d01ea0094178821b1626292c066893b268a4cc2079c10d01df03d407786f5169503be58f85d10b4e040449d80f5163e01d407995b501de3802080c20f22da03d207ec101169603f4086c025020d040607e8b4f163e17640808ab50cde1a143fd873501ea009416a82f11626292c107943a820304045a78b1f1276138c07d8b3882032c7c276893a81eb2c7c5a485d7127601d407a8ab501fa) (q (ReplayFast.packedGroup 6 0xdc01685750d9a01e4304804f0b9e3522027cb610bb23522026c037005a15d436680790c12013401f8d490b9e1764535404d95f6001c06693f90ffe1db451d89bb058a0ca44954037805a15d436680790c12001c6298037000e033400384bb154a0b140334037800e2e5a016ce59000e03340f682b50099001e35e800701da009437a8059006e00b403d8d89009d001e37a80370d7a01dc049937b08c2001c6138564812701dc37a80370d7a4fac22c8c27000d01de37a803700b21af407081d3038e048c81081ab00ed01ee07080778b0a01e2027c0370d7a32a2003c037000e00b435e847716323dfa01bc03700770bdc6984037806e016470c9335279e110435e931b00761694942859f1ad2083c49f81d50aee329c0279215237a024c8d2807b184e03b40a78103098a01dc90781a10222293c2964111811643242d6918680ef0624283811103224c7c048825d00ee44140458b92822340d475a903f206e40f4819808b1c7101ee01d859f0aee35a401b805908821af494292150c9a1a5404991a50b4a386499a81d526362c6401084110a7e151c25881311202255c43e903b034a40d201dc03700b2386499a84410d7a4f0c37a81b900763ddc0bb807a807706e401b80591c324cd422093c30d7a00ec03dcb1b163100ee35e803700b24f3c0dc81110076386499a8629108e1bd4931931b184e04741ed814f0d26049404890d502d201ec6168187122e003c49341b98dea00dc02c84411c324dec99a93c3194e372ca5086bd024610a435841ab9b960164a5041a5a06e36647ed41a1a2ee45cc0458a4e82ef1af46e585a507b6485201bc6bd0c6a18bc22d80371eee31dc9c28c810d261a6c326859f04c200849318cdb02ee01640cfc3170246528201bc6bd0c6a34f43178261033e068404983db004200da049c6bd0126167a0d0c6bd033e18bc31a845b09ee236418b81ab0d61067e35e862f04c218d469e81a109ee13d433e942904be0b8c10f81a5250a067a0d2c6ad1b05067e22d819e83431af431782610c6a34f422d86f5006e00841ed819f9ad205de584842e809b058c02640b98f223f7400e80b902ed043608691e8811720a41044005811600120c3cb3b15da2e0c5e28c3480f301e43174103886e040c89385a481bb168463a80dd06e505d611685a70cae194432e8c950b96431a02ac211041e169c2c386631466009455d81752626197432b82d70cb6325455883091f3e14bc0c3825705fe1d7c3ab881f0d5201743b290dd0bfa1644563932d0c122b342a1822b058208f402a90ba830f19c414b82c12632182430585f7159905d6328867d00420b92079c5a7045a03cc89d402f805e503a0b8c02f252905be017877882d700bc37e4159805e05ba089c02f059103fe6ee81b881e3021c35840cb8a9e2ba2064c97b03b62e1a063cd871d0d02960cc9322811b0bdc368803c8117022c121824f21d1022e619913080b7312c1168af88083141c0148da902e20c3429a802918622bfc23f8510802f168c479801723b2210c43488572a66234445780a510a1005e1c488f30b46161c1d78f011e6e15749e58da91d92085c10f8e87002e016c357937f287a314c3388ec32b8e02dc1ae8113055e2abc02090eb0c120b4ca0d4041805e327c6578d211ad635e4020806104520d2c20b940e81131994663406f8d3e150471240458626046a00fc01f008900ce19681ec80630be4000402f812221bc0458033005e19a401887f50e9a217c7548245191100c60488757006200ce017803319124fe40328f5311b900ce445806f0fea1d5c048802f026e00cc43940878aea02dc886854880df1fd401782d50eae1d14048802f004a0bc4107806f00662162037c089010e022c185830505160a1416c8607058221ac3608cda806702240458d54805f00bc065888a805f00cc430802f06220224043808b058a01bc04682890d46067c392876b266101be037802e811b1d1c3b4933080df076c419402f805e212202ec663138500ce065888b012200cc475808910de02645e288dc8067238c06580330112022c04883a1111500ce046808b0eb61f746ac85eb11ba455c46b40318112022c1d0402f91d6032c0178317050e022404680871fea3bb40d28f9e805f00bc4308091006223740198089010e022c18583030eb61d1c3ee881311c618046ac828b26ea235a018c02f00ba01bc018405d80660c5c04590fd0b52440a019c033005e03fa019c033005e031c35e862f08ae05ac86740338be600bc35e8c5f04d600cc02e8c1a80df0224045888b01223de433880c911b900c6044808d0116222c048886111c60e8430091cd0bcd00be018806f005e1474043808d01163b647768d031add00c6037802f010e0234072851d25363bb2017c02f241e01bc01880e501c60c6c0c3817524f203c434e83fb02b100c60188187862e01bc0c34031805e483c03780310cfa0c5c0ba9279034100c690780311c6605d4820882101e21a74997417580de02240438ea48063483c8ae869d00621a74a2c4031805e483c0378407006205d493c8def02b305640d0c0871dde3bac74a84bd117905d60378089010e0c5c752402f80de00bc0e681c7035100be907806f254e483404680871936147492e90410a3e00bc32f8563010e02340458ed901ca1184895817511b9061e043808b1dad) (ReplayFast.packedGroup 6 0xac62080451cb2034c064827500622bcc5a0808d188200ac72c80c904ea204c30b8ee0819303c406980c9187503c60698c410056396402280311531034e2688c408057310409b802a813b1b04069402b804a011404e80f1225203c404e8045019254cc4fd8575094200aa078c09d012231040328c890fea03243308045019a1b0464580f1153a51ec5f4830b084103c6064804518821b041788121152e09740388d391b91032616a8c40813b2d046208115188a2bcc7a9808da14a310a018c5750061021e1b58036808f0ea47da404581e200ec0788047008a19ec6bb80c9010e30ec5c3806900ef01ec54b4045819203c40238087011a02740228a99171227c45798c09058a00fc33291e90c124ad40884045813a03f4064807717161d040228a5680ef027407e80c900ee28e457a89b7008901de04e80fd019201dc29c899f0e6e302a03bc663019203c4023807b1536516c547807714910276046808701fa03c40a08667008e193c3a980c90222053c04e8b8b1536574403d409d811a021c07e80f10282199c023864f0ea60324088814f09f20fac2e58159157e2da452b9447045a02747638ddd1da5056604380c9022203f40ac8a3915a601120acc6630192023439b8919099a55920a7cb8912fa310c5798be503b608b44ea863b21a505060788d77008d03f64ed89b90192268c1628087142e18143318047011a507c39b91e90a962864826830700d103260788047011a032407e81410da21af4a2d93bb01324e0493d8c770582182426c814f13b626e48269320829f053c5c3932115e1053e0348c3f296652bc2fe812b1d3218dc98c89de8283032402385b3170e03240788047011a4eec95a82c10c1205049ee8af4828319c4046931881fb021c61d40c9810e30ec07880c905ee56c2064c7ef0cc62e1c50a8be3019203a6301948280ab1af47cf8657050e361ca1993d705ea0b448234047808e009407482b500a903a60748025006e021c07e8a17171225f460481db00ea13a409581672896442a07ec0fd011a03a44b3814106fe00dc012894920362604494807b1232241404c831701fe25fc0f680c9045a404207ec0e9004a00dc03a80fd13b61d04008836b09d204ac064871681fb00dc074807501fa26e44db8add03b60dac27491fc81fb03f40ed8a1481fb00dc0748075011a4934192854b0eca1d9c3cf871501fa280c1b584e902ca04d409d8a0d00d219f46f3849681fb03a401b816d01d201a401b80e900ea023419287670e2a059c0958141004a01ec54180fd03da37c20a0c025006e021c04685d7142e2e244be8c0903b613a409580751eb20c92074c037010e05042eb85d101d2310a0a0c0250d7a4a340108173241a07b4818915f01924132078c0471881021e02380071881018e8058471221a451c1c285750ab63a24a224047808e008c0318af31682036401286c1032a053a031c047005a205403140478fde011c046893d1f923d4c34e80230b9e1764621803701e2018a023c1410222011c016c02d08e9011e0a08111008e018e0318e58808f01cc92086c119e2011c0439402808f1ac47458046829f2bcc8528c431ea60cba0a0c2d5004630ea031c2f1041e15d416a910d1ea6198403185cf153628645c582a717cd018e3f7808d19123f243ff87f70eda018c4d1860713e9018e54b866100c6444c5b4408d9cb6053c1868b1102822d1c04686d116862aca0a0c14f061a05040118b40829f396c0a089db142e053c0118a1c829f023436889b9045a28620a0ce5b02820b5410d814f061a276c4ae8a1c829f2c444ae8b468283050430989a282830c2c18989c8826308b404640f18d8203c2038c5db00ca0c2c03841159876176c0d941118f9a3a4c3028a7481b3008c06c8b151cb242947a98b9881db2e0458a8e551299036672c80d900463d4c62540618ec21efc0ac816b00c20bb206cc5cf004619bc34387ff0eda1fcc3a587fb0faa3524308933b11a6287c188910b0646076c0ec816f256e08b491582ed0c8a0b746eb85b48127527ca884055931600dc8a58075062e38b2027c1db19a64acc8854037804a2d7c06c89ed012601541888321009e060c01b876512ae21f488540d9959219d4049832100aa013c33d80ed01b24ecc533915718ee026490784d90206060c5e08bbb009e51645d283ef177a15b463e801101fa11f41ac83970fce300ca2e82d7049a214c7274103850e08cc9998cec81b30c842978069009e31f475c89570042358406c40ed809e198c3328bbd022a004201bc04f000e51245d8803681270154049804f000e026445b409380aa013c8ab8bbd0bfa02645e0405580aa2efa03dc6630c0a4eca02ac055004a2d7a02ac3210b4e01ec5de85cb062e0154049822d1591024e6ee90c680ab0c8418b805502ea0ba202ac321062e172c0278055210d01ee003804e80ef15ac16c8671045a172ca4a83990e9a1d4485f87d5097216d2027c04f08ea127c027802d85aa00947a9802c809f013c537849f042a534a027c02516ca2b3c162803f222618243b28757164a127c7548e8104ae211c5e7404d923a18044c7403780d21f02018c4a10a1100b601686af000e19a4a668037009a48fc3ff876d222600c451d822d15410136178821f042e050426c9573122a3db49ce9112806f2e4c5608007299a0be476a402d809a)))) (q (q (ReplayFast.packedGroup 6 0x3260118b96818f008c53f40bb80462fca05bc023144902a601189ac8133008c562409780462b9203bc023154901ce0118a5e80e3008c57f406580462ae202bc02313c5013601189be8093008c505404380463152017c05716b500b67fc91850a1a45f2011c02305aa0122011c07100ca00b401780230d3a13440218ab7009a2c0418587ff0b9e1db45908ac320ca04f4297855515ad010e032802f09a2010c625407180ca00bc26885c5154d019601680230d06027404b404d805e13449fc8b00805b00b4011866900920bc416a806527f21fcc8e382170099019602482f1042e0b54011802f0cd200b403180b7170a398c8e480ba809b018c05d4049805e134462584d115f2010e8528090805f3d4c011c02f05aa00bc0248023005e01240168055009a01943f7804280cb0e2479b404d805e0124a1e802c809300bc16a8071005e01240398669005a0bc403b8161228e019434387f50f3e01a446d82cd17b24a141b0804d10562bb203bc5bb03fa2ea2039c02f009215cc034806500e232247e487f50eae00b488682cd0bba36b2038c091009201941858a3b009b32243f9874b0cd2352416c860903f501260248e59005e0b5401680a9089e4432024c0691cb200bc10a80438cd20244a01804318a201c4550404380ca5574a64402f805a01340248043005e015403995a9013201dc377409989a2019402a8a7905563f2203bc0430092015401780731d22369c021802f009201540398e9100ee37a40c54077808600bc024805500e656a4748840901c60612026c043005e134441d4049805e0124021806909a2019441d8fc88093010c268827a8087010c2688c4c808713440178a1f00ca32243fa866101220c34a9e8bed00ca13440218e5908e2107a017c02d009200bc032809119121ffc3b68077009a2d6c034407789a202d4a8986b30582515a026c4d10cd2019416f81a3111e2e42024c02f1cb2027c0dd8e590d8211e40158ea309a2019473187f3238e1d2c57c809100ee26bca4a854b278e04d4625821304320122017c4d100ca00b41d78e590d8202643518a79018e0a340268d8923c6104402a8471067619bc16c8cd1237e00ac32b8a8b0daa1fd43f98689025a04a423e879f0e96125ca0382e9069a08840fa802e8133396408c802d00ca026416f8471067604f48fd873a8133396408c802d0d0613440328cf100ae01a42678fc91cc60ce441b87fb0faa032439d813d005a1a0c72c8057023233c4ad48e910502019444e80990a82034c1f2846f1f1e06a40f292f115b1034e6e08b9e81331a0c0168e5900ae13442678e630fe6471c08c8cf11d2201945ee8871081e026437c854b00ed0326268868301920c2c0bd90a5154d032655b885d16a1026627f810480af3a4414081190a8a27ac292805517ba21c41718099028605fc7c9805725be1a0473a8789065a31cc9bb861f0949031e5a98601149902eea50812318f604fc35b40afa14e00aa054c0630059025e72c8575005a443404b409f811a072204dcf37005502662a2812f17c20ba204bc19f1b95024e1b38036811b0234167829d06a6023416782971aae318495e8b56811b023435682fb06a606c2046c77d0c1e1ab434f86ab0d3a09d4190832d03620cac935818d013602a405a829318c20d4467492fb25ce12a463682f502261134633406184264de2011c8f30059004e009806100462b6c04640618026024c2ae401380460184015853f00260234049c53f0d3e3e7a046c31713160be47d5913b02aa3d5a030c055011a0c5c030801103da024481d83d7120e4e4c495408d8a0e015418b801103da52bc826812b1eba3cc402583fe80ef491c57c4061862e0be489e405588e24e1a023c53f005500b601684d10087010c0128e590d0613ac0308077008e1514478817929e2136402a808d03ae52fc07a408da00606c46df80af1ca2324444485f480ab00943418e5909d6010c03b8061008e006433486870ffe1db43f991c729e213640bc8ab715d64cec184919308764cb473c854b03ae33e4160805480fb1974063407780c2009472c868309d601dc023c0d9137a011c0ed892c80ef0094341807d00850186012868300862b0c06c807d004a010c56180d9003203b202ac0bb0055011e06c8669137a2b0c1888dd88087011c012804301462532023c025006e54743418e630ffe1db43f9874b238e0be472c85db008624b44a69247299e3ff419184eb08aa0a9436e80f900c2141407986148087009401b951d0d060be48a580750a0a38da018c261012500ae0158031170d00ae012802b28b600c45c3802b0d7e0bdc36881b500aa011c57380431859015601586d1125204c44bf404795e200ac35f81b50aba04ec0238043149d00c60188c3b000e00aa022c1ad173a0a62018caf100ee00c42d380ff0b9608b41908317218d00c60158031013230f2018cc3d006230fc0158c77264619ec03b8587064201140c980550a8e0234a2d803711f6175c0088ba3062e45aa046c02b18ee19ec99181930bfa136403b8663011a083c4a98090811b0044046889b0f961e94a61408d808a00441b68e2a80ab3e7c08180ef00a900c6018802a80ef00ac35e80770a5e02347458a9d012e00c454d40978b96027a046c0770056011488987650e8a49d404b80691dee06646cd4031a64631dc0cc80688057) (q (ReplayFast.packedGroup 6 0x48c064807700e20b1405c8090806b534c021860100ed002601a80b100123fea01ac0350086180401b94d300ed014e1c293b100c500de0208025221a113c031403585c213ec9f780251ea600c418b8123218645c4116810f01b100ae0b4805f0056039c01a402983da04a48174019824a5082006c0c10085001601480fb000a008c09280a501f6003400c8005020d003607d80050052009415a8ef7020d001689b802901f6120400285a5250a35a425680db01ca038c88b831f004a0be40064005805203ec0669137025a020c002803700b6029c5fd8026806f04b41ca80cd006e555478a82b51a4e227a01bc07f00a5001604180fb015a00a489b84c90292047c174859d2b761aac0df80dd000a00da041c0ad072a41ac01480fb0902035407180830992073c0a3835b1c1600d42d082010cbd020e0678083019a0312056c02901f602b206dc6af242a228c58c86231d6d02b6066802505f207b40949031205e001409980ac818b009402940ad85f207b4094902c814b0094014c017014a510c01482e91d222dca052c0fb005213cc92280ff01f6008c05280fb0052084403b40a581f613cc922809f0046048c2b58055005203f42e5843280bb02ec00883910cca11f433891df23c2048c1f680a4803f028c2a285470a5e032405d80910022199405693b300ee0164011805d003d02b630186070046016403b40a5a9ee010a051c0a301910176070847d0c06063c331852f015a017440289350f421db48e38151014a02ae2a9855101da03240cb932d02be0b0c1638170814b14bc8f091df0d761824a848042803f048c0528123018a007c35686af0156352c05d40ab816e03140488011019202ac094819c81af2754096401f88221274297810b0236180c20886630b0e19c496e8077003e03d2062c49d0186004402380bb0246172c06d40a58b9614bc2a38545012202ec30180c902320c244ad405f81e203cc015403798ca00dc634405b800a016c33d80a524a1014e0f682f901bd001602d80d706c2014c011813f00aa0e2c1bc846f0282027c002804124ee083c1098e872b32030caa294f7008604842b6849d1131001602d9443000a4364174400580b6014c09f83db0716510c0a1857f02824b4402a926302961e247a785bf0c52091c02f8005018a12ccacc958f1c51052e726805a82870e2c960414196b6436473a413f80a60236092802280a7016ca1e838f11463e44993926301ae04fc0298e2f0b7e18a4066808d102104fe02d943d0049016e02d8123027e0e242e58022827f016c093812280b71af49ef814107b6320402d813f0b962e4a09fc4711cea172c074c66317de288453295cd01d1016e0038985028235dc09f86bd251a192c0038c2b0276016c17686db103e491c9e380c30d6105060038127024a312a09fcafb000e172c57c413d8b962baa01bc3bb006d04de1e48036826b0f5401b413387a200da03ac075006d049e2e88036824b175c01b4115878e00da089c3cf006d04462748036821f0e8c01b410b8a0e1522015c52b005503de200802a81e7101401540f1891e00aa073c491005503862a0802a818714f401540bd8d3e00aa01cc531007102e61848a2c815b198c9ab408f811e02b2018c031299902c600380cc802f18e400b40ad90ca02f2017c02f004902ae095812c814f042c053409f81e201a402a80f3022a00940648071025204ca046c025025101be0858d3d19e2128a032c5cb0161014e0879567019a07ba020c025059e1b040468043044e048c0298c6f00de4bdc04f80290056157408880ab008201940618fa28083010405b406f80de361423880ba80df10440468043044e014c637924104ce01bc071826920ca41b416780ad0a9202e47858eab038e070c0db80e109fe177c34084c316f208645389491187102e6046804320ca1524920805304ce01bc071906d059e11446bd8d6f038a06dc05c80e1aa8217c447040b9825a13fc09240ad811a010c920805304ce01bc071906d059e1b0455681e5036e35ec05682930b7102b609682e9024a0df427f406fa0da166a029c2cf011a010c14b821300de038c070829900a64904832906d01720d041e9842d006a17ec32c80ad1e163aac3068126815b35ec65a80ac81730234021822701ee01bc07180e1059e0a64920869d20da1b043c894ad155a04b40db8d7b072502b62628c9080df4904046804320ca41b418c814b066e3f3c2fc858100de151c2378406811b0b3c3608cdb11c202b42ed82cf0d8218d416786c108de2c24785808d103a21d2046c08d0d622ab40d38e9f053102b610a80230ada41b416786c11b0a238466d920308de182430f80e70172027c0378aad03ca1bdc25481130cfe135c32c80ad0b81044e01581110226143c05d40b98d82480c47082cf19b6176c05c413181a647cc05d412f830200aa07cc2d90cea0c243e0880525ba542c0cb874d25de154c2a880f905de07e48dd40238046313a020c0230081005e011801681bf008c06f412d8046262a080c0230201031601180c48187008c06141298046058a006c0230019048e0118c528243008c1fa411980462a1a08ac023169d044e0118b8e8223008c6d44105804620d207fc02305a503f60118bf881eb008c9e640f380464f2a078c023277903be011885481db008c47340d980462bba069c0231861) (ReplayFast.packedGroup 6 0x4d7465540498906000c02480670c1e016c4c3806f800e120c001807500de00d4092805f1bc5019e033801080df120c001808a80cf049c003848300060164033808b1259019e043856b024e016404486710906000c30786b700b6205c40c88930f8a1f4c03390ed0b2d003e044800e80930044024800700f2120c093806f010e45aa037c12700b201e42418003125a2b5c03a80931c7901262418003009201dc003807500de01e404b8e3c8093120c0018665000e01e40248e3d00ea26344978963001219d4301853701070244184917a8093024c046403b8092020a002c00500750036002800c80ff001403f4069800a01a204bc0050f75023e00285168087010ca22408d800a2f5a03cc005072d01de002896c80df001460c4051800a2b82025c00509b243cc025805080b3022411692870fd22064322909e802702f40374011800a0042007c5cb0ad619e2004c6090112004c62580910036003c002c043001200147dd8050801f0c24331804300d204340088987008617f43018c5117de1a7400e805723c6011c00780770e462882009c6090086004c02c80788027010c31782cb0da6004a045c0751c91022602185a72a1a007c04540138092004a042c0850112045409b8e488113390c089917e810b459471e813522d5020e22d8013802616fa022c045002101be070801c807700440438093007500060378000802f005c0744081802e040a03cc01700f101fe00b817c80fb005c6a94077802e5732039c01714b901c600b88fc80c7005c5e3405f802e34d202ec01725a9016ea2c800080b34f440004057a56a000202ad3bb0001014e63b800080a34944000404d89ee0002025c67d0001012633d8000808b13e400040438d7a0002020c01716fd00f600b8b6a8077005c5b64037802e2e4201ac01703d900ce00b894c8063005c4a5402f802e2542016c017172900ae00b894e8053005c4904025802e2b0a011c01715810086a2d8000803f005c18b400f82220042002c001000a13e4010800e803b3e7c00040098002003c0cc800880372e4c00bc03b0001004e00082392586196486d400f80020adc7f54003a296000493e8025062e0084747848700fe02040a28f63112e19f400e801b01a2033c641818505d2197414e94e91e3a0a0c47c804b0005003626f801080130004640854503da00140618d630d5e1a4c328864f0d36150c255802105d2369400683e900b60ff40008c81062e002480a802c801b55e445a83e8800f001c000400982b60282000c001000a003c0049095002e4ec447780210335002600780130002005c004800505f2290c0064013803e0002007c00f0002001401180131ded008e000800f00122664007800111e2018403e9243000a140a00fcef7000a004e010800900020154028400f8122003c05d80230cc6007c00980090192027c02f401f801e007c00480c901fa027c01186632765007e07e80090046198c03980c701ae02a2007c00f00020154046400f8012000402a8005062e008489f400d801200040028503005100260208025000200140048017290a00aa004cf53008200040128017005e03fc04f82810046010c2b680550242198c40287b30012026c1f182e90136083c41f40098002001407a8130800300240078a8d001a1b0488481010001003e1729443020200f2004c011001e003409680d300e2010403b80690cca0024048830b2a3247b2007c00d0082007c0218077012201c40078e810cea0b6409187590eb61d3c3ee82ef04462ea42df93af0045007e006804110821b044cd81230ce2007c46580370057008c0918077012201c408082d905de03ac6f5401f825a007c4cd80b7001a010407f81230ce2009403b809100e2040416c82ef0e9a1f143ab8deb2602008c0b49241011e00c404280331e89007e09580b6801b024401a8059001a007c24e8c1d0012008c13a802b012e04e4024402b813e1f043b2847d00560264029804c8057027c16c81390cea015c07791dd0ada03e200fc035001a016460e8023019201a4004801f031e0c248f48cab0f82201440582c103ae1d9497787a5008a02d4008847d0176017449a80ab02a1003601a8059004600440318665006a01a4004800d0146201497780c923d20b0437180bb008e01c407b895328fe084c10c802a801b018c01a8069001200341b08087019202ec332847119c2017e0948196801b028c021866500d200243e0800d28421d9402f80c880c700d4031804301063c0c011408380c6010c004836d01920c2415e80890f921d7caa581231026095c8dd807080c7032401a80590046002418482bd01121f243b68bfd2526017e125932c80a746bc0964035806a19940084035820a01a404880090f821d9403b8b210191002601a80090c0e01da01bc575019a02742d08053023a007c01b4009801202ea029c57509421684a50859f108e117c1244037825e364a01ac0090176004e30185ff00463c0c02140098012008c2fe8043002613ac01a8041062e0ad489f4013806a004401b8009004617f4021804108e2177c0098547016a49c467083ed01ee0d8486881ae802713fc00940378012008c2fe80431336048c338809102460024011856b0bfa010c03882d90d421a94116949507321d342a5850b015d00d600480230c0a01da004c00900a60094a6980351ea6))) (q (ReplayFast.packedGroup 5 0x26ec56a836d012900560038c4b002a003c00b4015800e000c0348c4b00f62a844c3801100260084013803b1859004e00180210031000600180050002010c174400f800a000c000835300aa015c08481d5244e01f403080b31e720a6a006c0210005002e03580058022000c014800d004e00947a98021000a002c0078ae9185e4a1c2fe88170fb61ee42f18a0f00b62324009400f80520014007800d00da009c0128f5300a61364024801515fa26ec2fe8878802b000c23d8673004a198c0068f5300a61364010813b009e4a1c3d68a23102e20647f0856d0f3e1f6c39884c11c06178c16d82dd002900a6001800f001a00943318f5300420044020867308f600e40114025801a003c0088003000e014c26c8021006e007e0178c2a801b000c003801f004a0084616800d0022312c00d80270092013c5104027800e0022012c987003f007400180070052008400f85cb027a009402884df005d007e001800500520084013801f2ad63d840ae903c804f009c0018005004200d402e8e570026032c7c181531fa500a600180070ce200140108029002201fc020847b006e00ae2b58032805308b4044928700b2206440f824f0e9e1db41768157064d00160018021000a006626c80530022006426f801d8052261a00cc00709b2014c6158c2d00322ba2002c00700060014026800f003a004403f8041001219cc23d8037004600ac00d8f53007300b42b6803381220b6432491ec803b000c00280450006001c002804d003a30ac0018007003a0014026800915d200fc943802b1522205c61687db1ea630bc2fe85e30f72283c009803911910076003800f000a11ec01980090092012c4dd87ad250e153c40b80bd0f3e0074701804713ed012e0038005001e00cc0348009009200d423d831103b602546fa858d1be10126003803b009218143238aa30d3a016a024c03b0ce61994034807322f500ee23d80130a9e385c3d688170f3e00e47018ad48067000c026802f800e11ec57c804f0f5a287c9e380128057169c2e5822d1ce24b5c709400f8062003c014c007130a24ac00cc5cb00b1003e4c3800700123d4c047806912564d7433a8082800b007c72240038076001c00c8003006600ac048800f0051000e24180030c1e001c037805b00f2001403a8e3c8033020400380110032021c002803300b601ba00cc081000e120c001801900b601e471e916b00ea0494019401980d23d4c003806f006600bc03880188077120c00180490096045c0038079010a228c01d8b190906000c05f8e2f085d012e0248f530102016c00380110cca012c034806f00e2019c02f8063010e0494321406780d2) (q (ReplayFast.packedGroup 2 0x2e00380110002002c0118031001a010423d8675006e014c015801a80270d4c002400b8002001c03f4001800a000c005805307be510c000400b800600540098021001600740088089002e172c024805915d1002e001801d00220084009800b002f001c00f400b80160054009800f003a004403485cb00b2) (ReplayFast.packedGroup 1 0xc00280070022004c0008031006e008c00680190082053409d800b07c20f7c0078009007a180c1b68e03118e01947e387a30036185c3ee85e30059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37522 : (runProg 6 (evenMask 217) (s37522,get4 s37522 0) p37522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h112 h116 h118 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,Z7383,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5012,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,Z5756,Z1905,Z1905⟩,⟨(R u62 Z2781 62),(R Z6804 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4396 u48 48) u93 93) u112 112),(R (R Z7532 u31 31) u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨Z1086,Z5268,Z1086,Z1086⟩,⟨(R u121 Z2112 121),(R Z6024 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u91 91) u127 127),(R (R Z6892 u31 31) u74 74),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4740 u76 76),(R Z7656 u31 31),(R u71 Z362 71)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5494 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2292 u76 76),Z6356,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3412,(R Z7025 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z632,(R Z4879 u76 76),(R Z7791 u31 31),Z632⟩,⟨Z1746,Z5619,Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z6684 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R (R Z7168 u74 74) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3895 u76 76),Z7438,(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R (R Z5037 u48 48) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1950,(R (R Z5789 u48 48) u112 112),Z1950,Z1950⟩,⟨Z2864,(R Z6830 u31 31),Z2864,Z2864⟩⟩,⟨⟨Z269,Z4496,Z7584,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5293 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6100,Z2164,Z2164⟩,⟨(R u62 Z3188 62),Z6920,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4800 u76 76) u91 91),(R Z7710 u116 116),(R u65 Z428 65)⟩,⟨Z1606,(R Z5526 u93 93),Z1606,Z1606⟩,⟨Z2336,Z6437,Z2336,Z2336⟩,⟨Z3449,(R (R Z7061 u74 74) u99 99),Z3449,Z3449⟩⟩,⟨⟨Z680,Z4928,(R Z7827 u99 99),Z680⟩,⟨Z1764,Z5654,Z1764,Z1764⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6732 u74 74),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3710,Z7223,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u91 91),Z7462,(R u1 Z40 1)⟩,⟨(R u20 Z974 20),(R Z5220 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1977,(R (R Z5821 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6850 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4598,(R Z7600 u31 31),(R u7 Z304 7)⟩,⟨Z1182,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1182,Z1182⟩,⟨Z2213,Z6204,Z2213,Z2213⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6950 u31 31),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z514,(R (R Z4824 u76 76) u93 93),(R (R Z7740 u28 28) u31 31),Z514⟩,⟨(R Z1655 u94 94),(R Z5560 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2384 126),(R Z6508 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R Z7096 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R Z4966 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1827,(R (R Z5689 u48 48) u112 112),Z1827,Z1827⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6754 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3763,(R (R Z7263 u31 31) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4227 u48 48) u112 112),Z7497,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5960 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6869,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4658 u48 48) u112 112),(R Z7621 u116 116),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5467 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2250,Z6272,Z2250,Z2250⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4853 u76 76),(R (R Z7769 u31 31) u99 99),Z561⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6585 u31 31),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3613,(R (R (R Z7143 u31 31) u74 74) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z780 u48 48),Z4987,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1862,Z5723,Z1862,Z1862⟩,⟨Z2735,(R Z6783 u28 28),Z2735,Z2735⟩,⟨Z3824,Z7301,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R Z7393 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5016,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1920,Z5762,Z1920,Z1920⟩,⟨Z2825,(R Z6811 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4422,(R (R Z7550 u99 99) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,Z5272,Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z6044,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6896 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4745 u76 76),(R (R Z7671 u99 99) u116 116),(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),(R Z5504 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2299,Z6380,Z2299,Z2299⟩,⟨Z3420,(R Z7038 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4885 u48 48) u76 76) u112 112),(R Z7798 u99 99),(R Z649 u93 93)⟩,⟨Z1752,Z5626,Z1752,Z1752⟩,⟨Z2561,Z6714,Z2561,Z2561⟩,⟨Z3663,Z7189,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3990 u76 76) u91 91),(R (R Z7446 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R u20 Z921 20),Z5043,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1955,Z5794,Z1955,Z1955⟩,⟨(R u120 Z2914 120),Z6836,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z287,(R (R Z4527 u48 48) u112 112),(R (R Z7588 u28 28) u31 31),Z287⟩,⟨(R u7 Z1145 7),Z5299,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6120 u74 74),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6925 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z444,(R (R Z4805 u76 76) u91 91),Z7719,Z444⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5535 u48 48) u93 93) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2345,Z6452,Z2345,Z2345⟩,⟨Z3470,(R Z7069 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4932,(R (R Z7832 u99 99) u116 116),(R (R Z699 u74 74) u94 94)⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,⟨Z2619,(R (R Z6738 u28 28) u74 74),Z2619,Z2619⟩,⟨Z3716,Z7242,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4095 u48 48) u112 112),(R (R Z7472 u99 99) u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z982 20),(R Z5227 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1987 7),Z5828,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6854 u31 31) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4630,(R Z7604 u31 31),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2225,(R Z6228 u116 116),Z2225,Z2225⟩,⟨Z3320,Z6960,Z3320,Z3320⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4830 u76 76),(R (R Z7748 u28 28) u99 99),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1663 1),(R (R (R Z5566 u48 48) u93 93) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2396 u112 112),(R Z6528 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3550,(R Z7103 u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z742 71),(R Z4971 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1831,Z5696,Z1831,Z1831⟩,⟨Z2669,Z6758,Z2669,Z2669⟩,⟨Z3780,(R Z7273 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4248,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z5252,Z1056,Z1056⟩,⟨(R (R Z2054 u48 48) u56 56),Z5976,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6876 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,(R (R Z4666 u48 48) u112 112),(R Z7628 u116 116),Z334⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R Z5474 u48 48) u91 91) u112 112),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2257,Z6296,Z2257,Z2257⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z7773 u31 31),Z599⟩,⟨Z1724,Z5600,Z1724,Z1724⟩,⟨Z2507,(R Z6604 u99 99),Z2507,Z2507⟩,⟨Z3617,(R (R Z7150 u74 74) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z805 u76 76),Z4993,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5728,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R Z2744 u61 61),Z6787,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,(R Z7323 u31 31),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R Z7414 u31 31),(R u1 Z15 1)⟩,⟨(R u20 Z877 20),Z5023,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,(R (R Z5768 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u63 Z2842 63),Z6815,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R Z7562 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z5278 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6060,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3116,(R Z6900 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4770 u76 76) u93 93),(R Z7691 u28 28),(R u71 Z370 71)⟩,⟨(R u62 Z1516 62),(R Z5513 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2318 u61 61),Z6404,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3427,(R (R Z7044 u31 31) u74 74),Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4892 u76 76),Z7808,Z653⟩,⟨Z1756,(R (R Z5632 u48 48) u112 112),Z1756,Z1756⟩,⟨Z2579,Z6720,Z2579,Z2579⟩,⟨Z3675,Z7198,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4022 u48 48) u76 76) u112 112),(R (R Z7451 u28 28) u116 116),(R u65 Z32 65)⟩,⟨Z956,(R (R Z5208 u91 91) u93 93),Z956,Z956⟩,⟨Z1963,(R (R Z5800 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z6841 u28 28) u99 99),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z291,(R (R Z4562 u48 48) u112 112),(R Z7592 u28 28),Z291⟩,⟨(R u71 Z1163 71),(R (R Z5419 u91 91) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z6168 u74 74),Z2189,Z2189⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z6934,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z462,(R (R Z4811 u76 76) u91 91),(R Z7728 u116 116),Z462⟩,⟨Z1640,(R (R (R Z5544 u48 48) u93 93) u112 112),Z1640,Z1640⟩,⟨(R u62 Z2354 62),(R Z6468 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,(R (R Z7073 u31 31) u74 74),Z3503,Z3503⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4953 u91 91),(R Z7849 u116 116),(R (R Z704 u74 74) u94 94)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨Z2633,(R Z6742 u74 74),Z2633,Z2633⟩,⟨Z3727,(R Z7252 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,Z7483,(R u65 Z65 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5231 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1995 7),(R (R Z5843 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),Z6858,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4644,(R Z7610 u116 116),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5454 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨Z3324,Z6965,Z3324,Z3324⟩⟩,⟨⟨Z547,(R Z4834 u76 76),(R (R Z7753 u28 28) u99 99),Z547⟩,⟨(R u1 Z1677 1),(R Z5572 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2415 63),(R Z6548 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3577,(R Z7122 u74 74),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z749 71),(R Z4975 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1835,Z5709,Z1835,Z1835⟩,⟨(R u20 Z2676 20),(R Z6762 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3786,(R Z7288 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4344 u48 48) u91 91) u112 112),(R Z7513 u31 31),(R u20 Z158 20)⟩,⟨(R Z1074 u93 93),Z5258,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u120 Z2068 120),(R Z5992 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6883 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4676,(R Z7634 u31 31),(R u7 Z338 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5481 u48 48) u91 91) u112 112),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2266,(R Z6312 u28 28),Z2266,Z2266⟩,⟨Z3378,(R (R Z7007 u31 31) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z609,(R Z4866 u76 76),(R (R Z7778 u31 31) u99 99),Z609⟩,⟨Z1734,Z5604,Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6636 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R (R (R Z7156 u74 74) u99 99) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4998,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1893,(R (R Z5734 u48 48) u112 112),Z1893,Z1893⟩,⟨Z2761,(R Z6791 u116 116),Z2761,Z2761⟩,⟨Z3854,Z7347,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,Z7420,(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z5031,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1937,Z5774,Z1937,Z1937⟩,⟨(R u120 Z2854 120),Z6823,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z262,(R (R Z4486 u48 48) u112 112),(R Z7578 u28 28),Z262⟩,⟨(R (R Z1126 u94 94) u118 118),Z5286,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2159,(R Z6076 u99 99),Z2159,Z2159⟩,⟨(R (R Z3121 u116 116) u122 122),Z6911,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4776 u76 76),(R Z7701 u31 31),(R u1 Z398 1)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5521 u93 93),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2326,(R Z6416 u31 31),Z2326,Z2326⟩,⟨Z3441,(R Z7055 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z663,Z4924,(R Z7817 u116 116),Z663⟩,⟨Z1760,Z5638,Z1760,Z1760⟩,⟨Z2585,Z6725,Z2585,Z2585⟩,⟨Z3692,(R Z7217 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4028 u76 76),(R Z7457 u31 31),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5214 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1973 u118 118),Z5812,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2936 57),(R Z6845 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,Z4592,(R Z7596 u28 28),Z295⟩,⟨(R u71 Z1171 71),(R (R Z5429 u91 91) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,Z6188,Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6939 u99 99),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4816 u76 76) u93 93),(R (R Z7736 u28 28) u31 31),Z499⟩,⟨Z1650,(R (R (R Z5552 u48 48) u93 93) u112 112),Z1650,Z1650⟩,⟨(R u62 Z2367 62),(R Z6488 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3517,(R Z7078 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R Z4958 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,Z5676,Z1823,Z1823⟩,⟨Z2657,(R (R Z6746 u74 74) u116 116),Z2657,Z2657⟩,⟨Z3739,(R (R Z7258 u31 31) u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4195 u91 91),Z7490,(R Z87 u74 74)⟩,⟨Z1028,(R (R Z5240 u48 48) u112 112),Z1028,Z1028⟩,⟨(R u71 Z2012 71),Z5855,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6864 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4652 u48 48) u112 112),(R (R Z7616 u99 99) u116 116),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5459 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z6256 u28 28),Z2242,Z2242⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩,⟨⟨Z553,(R Z4844 u76 76),(R Z7760 u28 28),Z553⟩,⟨(R u65 Z1695 65),Z5587,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2438,(R Z6572 u31 31),Z2438,Z2438⟩,⟨Z3593,(R (R Z7131 u28 28) u74 74),Z3593,Z3593⟩⟩,⟨⟨Z761,Z4981,Z761,Z761⟩,⟨Z1844,Z5713,Z1844,Z1844⟩,⟨(R u20 Z2686 20),Z6773,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3801,Z7295,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4352 u91 91),(R (R Z7522 u28 28) u31 31),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z6887 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4734 u76 76),(R Z7646 u28 28),(R u7 Z342 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5488 u48 48) u91 91) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2282,Z6332,Z2282,Z2282⟩,⟨Z3385,(R (R Z7020 u99 99) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4872 u76 76),(R Z7782 u31 31),Z621⟩,⟨Z1740,Z5611,Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z6661,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R Z7161 u74 74) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z5006,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R Z2769 u118 118),(R Z6797 u31 31),(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3861,(R (R Z7368 u31 31) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7385,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5013,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z5757,Z1911,Z1911⟩,⟨(R u62 Z2789 62),Z6807,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4404 u93 93),(R Z7533 u31 31),(R (R Z193 u76 76) u84 84)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6028,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6893 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4741 u76 76),(R (R Z7658 u31 31) u116 116),(R u71 Z363 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5495 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6360,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3413,Z7026,Z3413,Z3413⟩⟩,⟨⟨Z638,(R Z4881 u76 76),(R (R Z7792 u31 31) u116 116),Z638⟩,⟨Z1749,Z5621,Z1749,Z1749⟩,⟨(R u121 Z2551 121),(R Z6704 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R (R Z7170 u74 74) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3899,(R Z7442 u116 116),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5038 u48 48) u112 112),Z917,Z917⟩,⟨Z1951,Z5790,Z1951,Z1951⟩,⟨(R Z2877 u127 127),(R Z6832 u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z270,Z4506,Z7585,Z270⟩,⟨(R u7 Z1135 7),(R (R Z5294 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,(R Z6108 u74 74),Z2167,Z2167⟩,⟨(R u62 Z3191 62),(R Z6922 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4801 u76 76) u91 91),(R Z7712 u99 99),(R u65 Z430 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5528 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3454,(R Z7062 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z682,Z4929,(R (R Z7828 u99 99) u116 116),Z682⟩,⟨Z1773,Z5655,Z1773,Z1773⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6733 u74 74),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3712,Z7224,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,Z7463,(R u1 Z41 1)⟩,⟨(R u20 Z976 20),(R Z5223 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1981 7),Z5823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6851 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4602,(R Z7601 u31 31),(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R Z5437 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2216,Z6212,Z2216,Z2216⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩,⟨⟨Z515,(R Z4826 u76 76),(R (R Z7741 u28 28) u99 99),Z515⟩,⟨(R Z1656 u94 94),(R Z5561 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2391 126),Z6512,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,(R (R Z7097 u28 28) u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z736 71),(R Z4967 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1828,(R (R Z5691 u48 48) u112 112),Z1828,Z1828⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6755 u31 31),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3775,Z7267,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4228 u48 48) u112 112),Z7498,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5248,Z1044,Z1044⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6870,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4659 u48 48) u112 112),Z7622,(R u71 Z331 71)⟩,⟨(R u90 Z1316 90),(R Z5468 u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2251,Z6276,Z2251,Z2251⟩,⟨Z3353,(R Z6990 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z564,(R Z4854 u76 76),(R Z7770 u31 31),Z564⟩,⟨Z1714,Z5594,Z1714,Z1714⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6592 u31 31),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3614,(R (R Z7145 u74 74) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R Z783 u48 48),Z4989,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5725 u48 48) u112 112),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R Z2740 u61 61),(R Z6784 u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3825,Z7303,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R Z7397 u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1921,Z5763,Z1921,Z1921⟩,⟨(R u63 Z2836 63),Z6812,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4443 u48 48) u112 112),(R Z7555 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,Z5273,Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z6048,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6897 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4747 u76 76),(R Z7676 u116 116),(R u71 Z367 71)⟩,⟨(R u62 Z1509 62),(R Z5509 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,Z6392,Z2308,Z2308⟩,⟨Z3422,(R Z7040 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4887 u48 48) u76 76) u112 112),(R Z7799 u99 99),(R Z650 u93 93)⟩,⟨Z1753,Z5627,Z1753,Z1753⟩,⟨Z2566,Z6715,Z2566,Z2566⟩,⟨Z3665,Z7191,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4002 u76 76),(R Z7447 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z922 20),Z5045,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1957,(R (R Z5796 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u120 Z2924 120),(R Z6837 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z288,(R (R Z4528 u48 48) u112 112),(R Z7589 u28 28),Z288⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z6136 u31 31) u74 74),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u126 Z3195 126),Z6926,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z453,(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),Z7720,Z453⟩,⟨Z1637,(R Z5536 u93 93),Z1637,Z1637⟩,⟨Z2346,(R Z6456 u28 28),Z2346,Z2346⟩,⟨Z3471,(R Z7070 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4933,(R Z7838 u116 116),(R (R Z701 u74 74) u94 94)⟩,⟨Z1790,Z5661,Z1790,Z1790⟩,⟨Z2620,(R (R Z6739 u31 31) u74 74),Z2620,Z2620⟩,⟨Z3719,(R (R Z7248 u28 28) u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4096 u48 48) u112 112),Z7474,(R u1 Z45 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5228 u48 48) u93 93) u112 112),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1990 7),(R (R Z5838 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2954 121),(R Z6855 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4632,(R Z7605 u99 99),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5449 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2234,Z6232,Z2234,Z2234⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4831 u48 48) u76 76) u112 112),(R (R Z7749 u28 28) u99 99),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5567 u48 48) u93 93) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨Z3572,(R (R Z7105 u74 74) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4972 u48 48) u93 93) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1832,Z5698,Z1832,Z1832⟩,⟨(R u20 Z2670 20),Z6759,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3782,(R Z7275 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R Z4327 u91 91),Z7508,Z141⟩,⟨(R Z1070 u93 93),Z5253,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5980,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4667 u48 48) u112 112),(R Z7630 u116 116),(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5475 u91 91),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2258,Z6300,Z2258,Z2258⟩,⟨Z3373,(R (R Z7002 u31 31) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z602,(R Z4862 u76 76),(R (R Z7774 u31 31) u116 116),Z602⟩,⟨Z1726,(R (R Z5601 u48 48) u112 112),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6617,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R (R Z7153 u74 74) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4994,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1870 u116 116),Z5730,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2745 u61 61),Z6788,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,Z7326,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R Z7416 u99 99),(R u1 Z16 1)⟩,⟨(R u90 Z895 90),Z5027,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1925,(R (R Z5769 u48 48) u112 112),Z1925,Z1925⟩,⟨(R u63 Z2843 63),(R Z6816 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,(R Z7568 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5279,Z1108,Z1108⟩,⟨Z2136,(R Z6064 u28 28),Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u122 122),Z6904,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4772 u76 76),(R Z7693 u28 28),Z387⟩,⟨(R u62 Z1520 62),(R (R (R Z5514 u48 48) u93 93) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2320 u61 61),Z6408,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3430,(R (R Z7046 u74 74) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4896 u76 76),(R Z7810 u116 116),Z654⟩,⟨Z1757,(R (R Z5633 u48 48) u112 112),Z1757,Z1757⟩,⟨Z2581,(R Z6722 u31 31),Z2581,Z2581⟩,⟨Z3689,Z7199,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7453 u31 31),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5210 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1965,Z5805,Z1965,Z1965⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6842 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z292,(R (R Z4564 u48 48) u112 112),(R Z7593 u28 28),Z292⟩,⟨(R u71 Z1165 71),(R (R Z5423 u91 91) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6172,Z2194,Z2194⟩,⟨(R u63 Z3228 63),(R Z6936 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4813 u76 76) u93 93),(R (R Z7733 u28 28) u31 31),(R Z464 u26 26)⟩,⟨Z1641,(R Z5546 u93 93),Z1641,Z1641⟩,⟨(R u62 Z2356 62),Z6472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3509,(R Z7074 u74 74),Z3509,Z3509⟩⟩,⟨⟨Z705,(R Z4954 u91 91),(R Z7852 u116 116),Z705⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨Z2635,(R Z6743 u74 74),Z2635,Z2635⟩,⟨Z3733,(R Z7253 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R Z7484 u116 116),(R u65 Z67 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5233 u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5845 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6859,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4649 u48 48) u112 112),(R Z7612 u99 99),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R Z5456 u91 91),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2239 u99 99),Z6245,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3326,(R Z6969 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4839 u76 76),(R Z7754 u28 28),Z548⟩,⟨(R u1 Z1678 1),(R Z5573 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2417 63),(R Z6560 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3579,(R Z7124 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R Z4977 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,(R (R Z5710 u48 48) u112 112),Z1836,Z1836⟩,⟨Z2680,Z6764,Z2680,Z2680⟩,⟨Z3787,(R Z7290 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4347 u91 91),Z7516,(R u20 Z160 20)⟩,⟨(R Z1075 u93 93),Z5259,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u120 Z2072 120),(R Z5996 u31 31),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6884 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4696,Z7637,(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5482 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2270,(R Z6316 u31 31),Z2270,Z2270⟩,⟨Z3380,(R Z7009 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z615,(R (R (R Z4869 u48 48) u76 76) u112 112),(R (R Z7779 u31 31) u99 99),Z615⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z6644 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7158 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5000,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1894,(R (R Z5736 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2764,Z6793,Z2764,Z2764⟩,⟨Z3858,(R Z7356 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R Z7421 u116 116),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z5032,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1939,Z5775,Z1939,Z1939⟩,⟨(R u120 Z2855 120),Z6825,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z265,Z4490,(R Z7579 u31 31),Z265⟩,⟨(R (R Z1127 u94 94) u118 118),Z5287,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2160,Z6080,Z2160,Z2160⟩,⟨(R (R Z3123 u116 116) u122 122),Z6912,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4777 u48 48) u76 76) u112 112),(R (R Z7703 u31 31) u116 116),(R u1 Z401 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5522 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2330,Z6420,Z2330,Z2330⟩,⟨Z3443,(R Z7056 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z666,Z4925,(R (R Z7821 u99 99) u116 116),Z666⟩,⟨Z1761,Z5639,Z1761,Z1761⟩,⟨Z2586,Z6726,Z2586,Z2586⟩,⟨Z3696,(R Z7218 u31 31),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4030 u76 76),(R Z7458 u31 31),(R u1 Z37 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5215 u48 48) u91 91) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u118 118),(R (R Z5817 u48 48) u112 112),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2937 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z296,(R (R Z4594 u48 48) u112 112),(R Z7597 u31 31),Z296⟩,⟨(R u71 Z1172 71),(R Z5431 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2202,Z6192,Z2202,Z2202⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6940,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,(R (R (R (R Z4819 u48 48) u76 76) u93 93) u112 112),(R (R Z7737 u28 28) u31 31),Z503⟩,⟨Z1651,(R Z5555 u93 93),Z1651,Z1651⟩,⟨(R u62 Z2368 62),Z6492,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3519,(R (R Z7080 u74 74) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R (R Z5680 u48 48) u112 112),Z1824,Z1824⟩,⟨(R (R Z2660 u99 99) u116 116),Z6749,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3752,(R Z7259 u31 31),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z88,Z4206,(R Z7491 u28 28),Z88⟩,⟨Z1030,Z5241,Z1030,Z1030⟩,⟨(R u71 Z2013 71),Z5858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6865 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4654 u48 48) u112 112),Z7618,(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5462 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2244,(R Z6260 u31 31),Z2244,Z2244⟩,⟨Z3339,Z6978,Z3339,Z3339⟩⟩,⟨⟨Z555,(R Z4845 u76 76),(R (R Z7761 u28 28) u116 116),Z555⟩,⟨(R u65 Z1703 65),Z5588,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,(R (R Z6576 u31 31) u99 99),Z2440,Z2440⟩,⟨Z3594,(R (R Z7139 u31 31) u74 74),Z3594,Z3594⟩⟩,⟨⟨Z770,Z4983,Z770,Z770⟩,⟨Z1855,Z5715,Z1855,Z1855⟩,⟨Z2719,(R Z6777 u116 116),Z2719,Z2719⟩,⟨Z3803,(R Z7298 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4392 u93 93),(R Z7525 u28 28),(R Z189 u76 76)⟩,⟨Z1080,Z5263,Z1080,Z1080⟩,⟨(R u57 Z2086 57),Z6012,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),(R Z6888 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4737 u76 76) u93 93),(R (R Z7650 u28 28) u116 116),(R u7 Z343 7)⟩,⟨Z1455,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1455,Z1455⟩,⟨(R Z2289 u112 112),Z6340,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3386,Z7022,Z3386,Z3386⟩⟩,⟨⟨Z625,(R (R (R Z4876 u48 48) u76 76) u112 112),(R Z7783 u31 31),Z625⟩,⟨Z1741,Z5615,Z1741,Z1741⟩,⟨(R u121 Z2544 121),(R Z6668 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z7162 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z830 1),Z5007,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1900,Z5743,Z1900,Z1900⟩,⟨(R Z2770 u118 118),(R Z6799 u99 99),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3862,(R Z7370 u99 99),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R Z7386 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z5014 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z5759,Z1914,Z1914⟩,⟨(R u62 Z2790 62),(R Z6808 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z194,(R Z4408 u93 93),(R Z7536 u31 31),Z194⟩,⟨Z1097,(R (R Z5270 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u121 Z2117 121),(R Z6032 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R (R Z6894 u74 74) u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4743 u76 76),(R Z7659 u31 31),(R u71 Z364 71)⟩,⟨(R Z1472 u61 61),(R Z5497 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6364 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3415,Z7031,Z3415,Z3415⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4883 u48 48) u76 76) u112 112),(R (R Z7794 u31 31) u116 116),(R Z646 u93 93)⟩,⟨Z1750,Z5623,Z1750,Z1750⟩,⟨Z2556,Z6708,Z2556,Z2556⟩,⟨Z3653,(R (R Z7172 u74 74) u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3966,(R (R Z7444 u28 28) u31 31),(R u65 Z26 65)⟩,⟨(R u20 Z918 20),(R (R Z5040 u48 48) u112 112),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1952,Z5791,Z1952,Z1952⟩,⟨(R u120 Z2912 120),Z6833,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z271,(R (R Z4525 u48 48) u112 112),(R Z7586 u116 116),Z271⟩,⟨(R u7 Z1139 7),(R (R Z5296 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,(R Z6112 u74 74),Z2173,Z2173⟩,⟨(R u62 Z3192 62),(R Z6923 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4802 u76 76) u91 91),(R (R Z7716 u99 99) u116 116),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5530 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2342,(R Z6441 u116 116),Z2342,Z2342⟩,⟨Z3456,(R Z7064 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z687,(R (R Z4930 u48 48) u112 112),(R (R Z7830 u99 99) u116 116),Z687⟩,⟨Z1787,(R (R Z5656 u48 48) u112 112),Z1787,Z1787⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6735 u74 74),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3713,(R Z7225 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4082,(R Z7466 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z977 20),(R Z5224 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1984 7),Z5824,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6852 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4623 u48 48) u112 112),(R Z7602 u31 31),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),(R Z5441 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2221,Z6216,Z2221,Z2221⟩,⟨Z3318,Z6955,Z3318,Z3318⟩⟩,⟨⟨Z519,(R Z4828 u76 76),(R Z7742 u28 28),Z519⟩,⟨(R Z1658 u94 94),(R Z5562 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2393 126),Z6516,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R (R Z7098 u31 31) u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z739 71),(R Z4968 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1829,Z5693,Z1829,Z1829⟩,⟨(R Z2665 u99 99),Z6756,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3776,(R Z7270 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,(R Z7499 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5249,Z1046,Z1046⟩,⟨(R Z2052 u48 48),Z5968,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6872 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4660 u48 48) u112 112),(R Z7625 u116 116),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5471 u91 91),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2252,(R Z6288 u116 116),Z2252,Z2252⟩,⟨Z3355,(R (R Z6992 u28 28) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R Z571 u28 28),(R Z4857 u76 76),(R Z7771 u31 31),(R Z571 u28 28)⟩,⟨Z1718,Z5596,Z1718,Z1718⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z6596 u31 31) u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3615,(R Z7146 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z787,Z4991,Z787,Z787⟩,⟨(R (R Z1867 u99 99) u116 116),Z5726,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2741 u61 61),Z6785,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,Z7314,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,Z7412,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5021,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1922,Z5764,Z1922,Z1922⟩,⟨Z2837,Z6813,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,(R Z7559 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,Z5275,Z1102,Z1102⟩,⟨(R u121 Z2125 121),Z6052,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3104,(R Z6898 u74 74),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z368 71),(R Z4749 u76 76),(R Z7683 u116 116),(R u71 Z368 71)⟩,⟨(R u62 Z1510 62),(R Z5510 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,(R Z6396 u116 116),Z2310,Z2310⟩,⟨Z3424,(R Z7042 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R Z4889 u76 76),(R (R Z7801 u99 99) u116 116),(R Z651 u93 93)⟩,⟨Z1754,Z5628,Z1754,Z1754⟩,⟨Z2572,Z6716,Z2572,Z2572⟩,⟨Z3666,(R Z7192 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u76 76),(R Z7448 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z926 20),Z5047,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1959,(R (R Z5797 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z6839 u28 28) u31 31),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z289,Z4530,(R (R Z7590 u28 28) u99 99),Z289⟩,⟨(R u71 Z1158 71),Z5303,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6152 u74 74),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 Z3198 126),Z6928,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z455,(R (R Z4807 u76 76) u91 91),(R Z7721 u116 116),Z455⟩,⟨Z1638,(R Z5537 u93 93),Z1638,Z1638⟩,⟨Z2347,(R Z6460 u31 31),Z2347,Z2347⟩,⟨Z3472,(R Z7071 u74 74),Z3472,Z3472⟩⟩,⟨⟨(R Z702 u94 94),Z4935,(R Z7842 u116 116),(R Z702 u94 94)⟩,⟨Z1791,Z5664,Z1791,Z1791⟩,⟨Z2623,(R Z6740 u74 74),Z2623,Z2623⟩,⟨Z3722,(R Z7249 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R Z7477 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z986 20),(R Z5229 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1992 7),(R (R Z5839 u48 48) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6856 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4633,Z7606,(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R Z5450 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2236 u99 99),Z6236,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3322,(R Z6962 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4832 u76 76),(R (R Z7751 u28 28) u99 99),(R (R Z543 u76 76) u91 91)⟩,⟨(R u1 Z1669 1),(R (R (R Z5568 u48 48) u93 93) u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2412,(R (R Z6536 u28 28) u31 31),Z2412,Z2412⟩,⟨Z3574,(R Z7112 u74 74),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R Z4973 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,Z5700,Z1833,Z1833⟩,⟨Z2674,Z6760,Z2674,Z2674⟩,⟨Z3783,(R (R Z7276 u99 99) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4342 u48 48) u91 91) u112 112),(R Z7510 u116 116),(R u20 Z155 20)⟩,⟨Z1072,Z5254,Z1072,Z1072⟩,⟨(R u120 Z2059 120),Z5984,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3021 57),(R Z6879 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4668 u48 48) u112 112),Z7631,(R u7 Z336 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5477 u91 91),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2262,Z6304,Z2262,Z2262⟩,⟨Z3375,(R Z7003 u31 31),Z3375,Z3375⟩⟩,⟨⟨Z605,(R Z4863 u76 76),(R (R Z7776 u31 31) u99 99),Z605⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z6624 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R Z7154 u74 74) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z4995 u48 48) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1871,(R (R Z5732 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2757,Z6789,Z2757,Z2757⟩,⟨Z3840,(R Z7333 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7417,(R u1 Z18 1)⟩,⟨Z897,(R (R Z5029 u48 48) u112 112),Z897,Z897⟩,⟨Z1928,(R (R Z5770 u48 48) u112 112),Z1928,Z1928⟩,⟨(R Z2848 u56 56),(R Z6820 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4476,(R Z7569 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z2151,(R Z6068 u31 31),Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6908 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4774 u76 76),(R (R Z7695 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5515 u93 93),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2323,(R Z6409 u28 28),Z2323,Z2323⟩,⟨Z3434,(R Z7049 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z656,(R Z4922 u91 91),Z7812,Z656⟩,⟨Z1758,(R (R Z5634 u48 48) u112 112),Z1758,Z1758⟩,⟨Z2582,Z6723,Z2582,Z2582⟩,⟨Z3690,(R Z7200 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R (R Z7454 u31 31) u99 99),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5211 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z5807,Z1968,Z1968⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6843 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z293,Z4570,(R Z7594 u28 28),Z293⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5424 u48 48) u91 91) u93 93) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z6180,Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6937 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4814 u76 76) u93 93),(R (R (R Z7734 u28 28) u31 31) u99 99),Z493⟩,⟨Z1642,(R Z5547 u93 93),Z1642,Z1642⟩,⟨(R u62 Z2358 62),Z6476,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3512,(R (R Z7075 u74 74) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),(R Z4955 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z5668,Z1821,Z1821⟩,⟨Z2637,(R Z6744 u74 74),Z2637,Z2637⟩,⟨Z3735,(R Z7254 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R Z7486 u116 116),(R u65 Z68 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z5235,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5848 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),(R Z6861 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4650 u48 48) u112 112),(R Z7613 u99 99),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5457 u48 48) u91 91) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2240 u99 99),Z6248,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3327,(R Z6972 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z550,(R Z4840 u76 76),(R Z7755 u28 28),Z550⟩,⟨(R u65 Z1692 65),(R Z5575 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2418 63),(R (R Z6564 u28 28) u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3589,(R (R Z7126 u74 74) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z754,Z4979,Z754,Z754⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u20 Z2681 20),(R Z6770 u31 31),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3789,(R Z7292 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4348 u91 91),Z7518,(R u20 Z161 20)⟩,⟨Z1076,Z5260,Z1076,Z1076⟩,⟨(R u120 Z2075 120),Z6000,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6885 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4702,Z7639,(R u7 Z340 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5483 u91 91),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2271,Z6320,Z2271,Z2271⟩,⟨Z3382,Z7010,Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4870 u76 76),(R (R (R Z7780 u31 31) u99 99) u116 116),Z618⟩,⟨Z1738,Z5609,Z1738,Z1738⟩,⟨(R u121 Z2538 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R Z7159 u74 74),Z3635,Z3635⟩⟩,⟨⟨Z811,Z5004,Z811,Z811⟩,⟨Z1895,Z5738,Z1895,Z1895⟩,⟨(R Z2766 u118 118),Z6795,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3859,(R Z7364 u31 31),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7428,(R u65 Z22 65)⟩,⟨Z909,Z5034,Z909,Z909⟩,⟨Z1940,Z5777,Z1940,Z1940⟩,⟨(R u120 Z2857 120),(R Z6827 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z267,Z4492,(R Z7581 u99 99),Z267⟩,⟨(R (R Z1128 u94 94) u118 118),Z5288,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2161,Z6084,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6915 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4778 u76 76),Z7706,(R u65 Z424 65)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5524 u93 93),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2332,(R Z6424 u99 99),Z2332,Z2332⟩,⟨Z3445,(R (R Z7059 u31 31) u74 74),Z3445,Z3445⟩⟩,⟨⟨Z675,Z4926,(R Z7823 u99 99),Z675⟩,⟨Z1762,Z5645,Z1762,Z1762⟩,⟨Z2596,(R Z6729 u116 116),Z2596,Z2596⟩,⟨Z3707,(R Z7220 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4044 u76 76),(R (R Z7459 u31 31) u116 116),(R u1 Z38 1)⟩,⟨(R u20 Z971 20),(R Z5216 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1975 u118 118),(R (R Z5818 u48 48) u112 112),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6848 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R (R Z4595 u48 48) u112 112),(R (R Z7598 u31 31) u99 99),Z297⟩,⟨(R u71 Z1174 71),(R Z5432 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z6196 u28 28),Z2207,Z2207⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6942,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z509,(R (R Z4820 u76 76) u93 93),(R (R Z7738 u28 28) u31 31),Z509⟩,⟨Z1652,(R Z5557 u93 93),Z1652,Z1652⟩,⟨(R u126 Z2380 126),(R Z6500 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7081 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4960 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R (R Z5687 u48 48) u112 112),Z1825,Z1825⟩,⟨(R Z2661 u116 116),Z6751,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,(R Z7261 u31 31),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4224,(R Z7492 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z5243,Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5918 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z6866 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4655 u48 48) u112 112),Z7619,(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),(R Z5465 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2245,Z6264,Z2245,Z2245⟩,⟨Z3341,(R Z6983 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z557,(R Z4847 u76 76),(R Z7763 u28 28),Z557⟩,⟨(R u65 Z1704 65),Z5589,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6580 u31 31),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3595,(R (R Z7141 u31 31) u74 74),Z3595,Z3595⟩⟩,⟨⟨Z775,(R (R Z4984 u48 48) u112 112),Z775,Z775⟩,⟨Z1857,(R (R Z5718 u48 48) u112 112),Z1857,Z1857⟩,⟨Z2723,Z6780,Z2723,Z2723⟩,⟨Z3806,Z7299,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4393 u48 48) u93 93) u112 112),(R (R Z7529 u28 28) u116 116),(R Z190 u84 84)⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6016,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),(R Z6889 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4738 u76 76),(R (R Z7653 u31 31) u99 99),(R u7 Z344 7)⟩,⟨Z1464,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1464,Z1464⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6344 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3388,Z7023,Z3388,Z3388⟩⟩,⟨⟨Z626,(R Z4877 u76 76),(R (R Z7785 u31 31) u116 116),Z626⟩,⟨Z1743,Z5617,Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R (R Z7165 u74 74) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5748,Z1902,Z1902⟩,⟨(R u62 Z2777 62),Z6802,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,(R Z7378 u99 99),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7387,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5015,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,(R (R Z5761 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z6809 u31 31),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u93 93),(R (R Z7537 u31 31) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,Z5271,Z1098,Z1098⟩,⟨(R u121 Z2119 121),Z6040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6895 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4744 u48 48) u76 76) u112 112),(R Z7665 u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5501 u91 91),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2295,(R Z6368 u31 31),Z2295,Z2295⟩,⟨Z3417,(R Z7036 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z647,(R (R (R Z4884 u48 48) u76 76) u112 112),(R (R Z7796 u31 31) u116 116),Z647⟩,⟨Z1751,(R (R Z5625 u48 48) u112 112),Z1751,Z1751⟩,⟨Z2560,(R Z6713 u74 74),Z2560,Z2560⟩,⟨Z3661,Z7182,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R Z7445 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z919 20),Z5042,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1954,Z5792,Z1954,Z1954⟩,⟨(R u120 Z2913 120),Z6835,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z272,(R (R Z4526 u48 48) u112 112),Z7587,Z272⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u122 122),(R Z6116 u74 74),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3193 62),Z6924,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4804 u76 76) u91 91),Z7718,(R Z436 u74 74)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5534 u93 93),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3469,(R Z7067 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z693,Z4931,(R Z7831 u99 99),Z693⟩,⟨Z1788,Z5658,Z1788,Z1788⟩,⟨Z2613,(R Z6737 u74 74),Z2613,Z2613⟩,⟨Z3715,Z7232,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4094 u48 48) u112 112),(R Z7469 u99 99),(R u1 Z43 1)⟩,⟨(R u20 Z980 20),(R Z5225 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1986 7),Z5826,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6853 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4624 u48 48) u112 112),(R (R Z7603 u31 31) u116 116),(R u7 Z315 7)⟩,⟨(R u20 Z1199 20),(R Z5443 u91 91),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨Z3319,(R Z6957 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z532,(R Z4829 u76 76),(R (R Z7746 u28 28) u116 116),Z532⟩,⟨Z1659,(R Z5564 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6524,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R Z7101 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z740 71),(R Z4969 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1830,Z5694,Z1830,Z1830⟩,⟨Z2668,(R Z6757 u99 99),Z2668,Z2668⟩,⟨Z3778,Z7271,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4240,(R Z7503 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z5251 u48 48) u112 112),Z1053,Z1053⟩,⟨(R Z2053 u56 56),Z5972,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,Z6874,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4665 u48 48) u112 112),Z7627,(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5473 u91 91),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2256,Z6292,Z2256,Z2256⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z572 u28 28),(R Z4860 u76 76),(R Z7772 u31 31),(R Z572 u28 28)⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R Z2453 u127 127),(R Z6600 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3616,(R Z7147 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z798,Z4992,Z798,Z798⟩,⟨(R (R Z1868 u99 99) u116 116),Z5727,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2743 u61 61),(R Z6786 u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,(R Z7322 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R Z7413 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5022 u48 48) u112 112),Z864,Z864⟩,⟨Z1923,Z5766,Z1923,Z1923⟩,⟨(R u63 Z2840 63),Z6814,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4470,Z7561,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5277,Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3107,(R (R Z6899 u74 74) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4769 u76 76) u91 91),(R (R Z7688 u28 28) u31 31),(R u71 Z369 71)⟩,⟨(R u62 Z1515 62),(R Z5511 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2316 u61 61),Z6400,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3425,(R (R Z7043 u28 28) u74 74),Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z4890 u76 76),(R Z7806 u116 116),Z652⟩,⟨Z1755,Z5630,Z1755,Z1755⟩,⟨Z2576,Z6718,Z2576,Z2576⟩,⟨Z3670,Z7196,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4014 u76 76),(R Z7449 u28 28),(R u65 Z31 65)⟩,⟨Z943,Z5049,Z943,Z943⟩,⟨Z1961,(R (R Z5798 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6840 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z290,Z4548,(R Z7591 u28 28),Z290⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6157 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u126 Z3202 126),Z6933,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4808 u76 76) u91 91),Z7727,(R Z461 u26 26)⟩,⟨Z1639,(R Z5538 u93 93),Z1639,Z1639⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨Z3475,(R (R Z7072 u28 28) u74 74),Z3475,Z3475⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4952 u91 91) u93 93),(R Z7844 u116 116),(R (R Z703 u74 74) u94 94)⟩,⟨Z1818,(R (R Z5665 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2632,(R (R Z6741 u74 74) u99 99),Z2632,Z2632⟩,⟨Z3725,(R Z7251 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R Z7481 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z989 20),(R Z5230 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1993 7),(R (R Z5841 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z6857,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4636,Z7608,(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),(R Z5452 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2237 u99 99),Z6240,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3323,(R Z6964 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4833 u76 76),(R (R (R Z7752 u28 28) u99 99) u116 116),(R (R Z544 u76 76) u91 91)⟩,⟨(R u1 Z1672 1),(R (R (R Z5570 u48 48) u93 93) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2413 63),(R (R Z6544 u28 28) u99 99),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3575,(R (R Z7116 u74 74) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R Z4974 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,Z5703,Z1834,Z1834⟩,⟨(R u20 Z2675 20),Z6761,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3784,(R Z7285 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R (R Z4343 u48 48) u91 91) u112 112),(R Z7512 u28 28),(R u20 Z157 20)⟩,⟨(R Z1073 u93 93),Z5256,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u120 Z2062 120),Z5988,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3022 57),(R Z6881 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4674,(R Z7632 u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5479 u91 91),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2264 u48 48),Z6308,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3376,(R Z7006 u31 31),Z3376,Z3376⟩⟩,⟨⟨Z606,(R Z4864 u76 76),(R (R Z7777 u31 31) u99 99),Z606⟩,⟨Z1732,Z5603,Z1732,Z1732⟩,⟨(R u57 Z2516 57),(R Z6632 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3620,(R (R Z7155 u74 74) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R Z808 u112 112),Z4996,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1879,(R (R Z5733 u48 48) u112 112),Z1879,Z1879⟩,⟨Z2758,Z6790,Z2758,Z2758⟩,⟨Z3841,Z7337,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z7418,(R u65 Z19 65)⟩,⟨(R u90 Z899 90),Z5030,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,(R (R Z5772 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u120 Z2852 120),(R Z6822 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z247,Z4484,Z7572,Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5285 u48 48) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2157,Z6072,Z2157,Z2157⟩,⟨(R Z3120 u122 122),Z6909,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4775 u76 76),(R Z7699 u31 31),(R u1 Z392 1)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5519 u93 93),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2325,(R Z6412 u28 28),Z2325,Z2325⟩,⟨Z3439,(R (R Z7051 u74 74) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z657,(R Z4923 u93 93),(R Z7813 u116 116),Z657⟩,⟨Z1759,(R (R Z5636 u48 48) u112 112),Z1759,Z1759⟩,⟨Z2584,(R Z6724 u99 99),Z2584,Z2584⟩,⟨Z3691,(R Z7206 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R Z4026 u76 76),(R Z7455 u31 31),Z35⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5212 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1971 u118 118),Z5809,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2933 57),(R Z6844 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,Z4590,(R (R Z7595 u28 28) u116 116),Z294⟩,⟨(R u71 Z1169 71),(R (R Z5425 u91 91) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z6184,Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6938,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4815 u76 76) u93 93),(R (R Z7735 u28 28) u31 31),Z496⟩,⟨Z1649,(R Z5549 u93 93),Z1649,Z1649⟩,⟨(R u62 Z2365 62),Z6484,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3515,(R Z7076 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),(R Z4956 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R (R Z5673 u48 48) u112 112),Z1822,Z1822⟩,⟨Z2652,(R Z6745 u74 74),Z2652,Z2652⟩,⟨Z3738,(R (R Z7255 u28 28) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R Z7488 u116 116),(R u65 Z71 65)⟩,⟨Z1023,Z5239,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5853,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2960 121),(R Z6863 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4651 u48 48) u112 112),(R Z7615 u99 99),(R u71 Z325 71)⟩,⟨Z1235,(R Z5458 u91 91),Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z6252,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3333,(R Z6973 u31 31),Z3333,Z3333⟩⟩,⟨⟨Z551,(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z7757 u28 28) u116 116),Z551⟩,⟨(R u65 Z1694 65),(R Z5577 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u48 48),(R Z6568 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3591,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3591,Z3591⟩⟩,⟨⟨Z758,Z4980,Z758,Z758⟩,⟨Z1838,Z5712,Z1838,Z1838⟩,⟨(R u20 Z2682 20),(R Z6772 u99 99),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3792,Z7294,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z163,(R Z4350 u91 91),(R Z7520 u116 116),Z163⟩,⟨Z1077,(R (R Z5261 u48 48) u112 112),Z1077,Z1077⟩,⟨(R Z2078 u112 112),(R Z6004 u99 99),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3033 57),(R Z6886 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4716,(R (R Z7643 u28 28) u31 31),(R u7 Z341 7)⟩,⟨(R u90 Z1433 90),(R Z5486 u91 91),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2276,(R Z6324 u99 99),Z2276,Z2276⟩,⟨Z3384,(R Z7016 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4871 u76 76),(R (R Z7781 u31 31) u99 99),Z620⟩,⟨Z1739,(R (R Z5610 u48 48) u112 112),Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R Z6652 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,(R Z7160 u74 74),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5005 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5739,Z1897,Z1897⟩,⟨(R Z2767 u118 118),(R Z6796 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3860,(R Z7367 u31 31),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7435 u31 31),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R (R Z5036 u48 48) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1942,Z5781,Z1942,Z1942⟩,⟨(R u120 Z2858 120),(R Z6829 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z268,Z4494,Z7582,Z268⟩,⟨Z1129,(R (R Z5292 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2162,Z6089,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6919,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u76 76),Z7708,(R u65 Z427 65)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5525 u48 48) u93 93) u112 112),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3446,(R Z7060 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z676,Z4927,(R (R Z7825 u99 99) u116 116),Z676⟩,⟨Z1763,Z5648,Z1763,Z1763⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6731 u74 74),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3708,Z7221,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4056,(R Z7460 u31 31),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R Z5218 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1976 u118 118),(R (R Z5819 u48 48) u112 112),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),(R (R Z6849 u31 31) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,(R (R Z4596 u48 48) u112 112),(R Z7599 u31 31),Z298⟩,⟨(R u71 Z1175 71),(R Z5435 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2212,(R Z6200 u31 31),Z2212,Z2212⟩,⟨(R u126 Z3303 126),(R Z6944 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z512,(R (R Z4822 u76 76) u93 93),(R (R (R Z7739 u28 28) u31 31) u116 116),Z512⟩,⟨(R Z1654 u94 94),(R (R (R Z5559 u48 48) u93 93) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2382 126),Z6504,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R Z7086 u31 31) u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4964 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R (R Z5688 u48 48) u112 112),Z1826,Z1826⟩,⟨(R (R Z2662 u99 99) u116 116),Z6753,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3756,(R Z7262 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4226 u48 48) u112 112),Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z5956,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6867 u99 99) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4656 u48 48) u112 112),Z7620,(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2246,(R Z6268 u99 99),Z2246,Z2246⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R (R Z4852 u48 48) u76 76) u112 112),(R (R Z7766 u28 28) u116 116),Z559⟩,⟨(R Z1706 u99 99),(R (R Z5591 u48 48) u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2449 u112 112),(R Z6584 u31 31),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3596,(R (R Z7142 u31 31) u74 74),Z3596,Z3596⟩⟩,⟨⟨Z779,Z4985,Z779,Z779⟩,⟨Z1859,Z5719,Z1859,Z1859⟩,⟨Z2732,Z6782,Z2732,Z2732⟩,⟨Z3823,(R Z7300 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4395 u48 48) u93 93) u112 112),(R Z7531 u31 31),(R (R Z191 u76 76) u84 84)⟩,⟨Z1084,Z5266,Z1084,Z1084⟩,⟨(R u57 Z2095 57),Z6020,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),(R Z6890 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4739 u76 76),(R Z7654 u31 31),(R u71 Z361 71)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z5492 u48 48) u91 91) u112 112),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6348,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩,⟨⟨Z629,(R Z4878 u76 76),(R (R Z7789 u31 31) u116 116),Z629⟩,⟨Z1744,(R (R Z5618 u48 48) u112 112),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6680,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7167 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),Z5010,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R (R Z5754 u48 48) u112 112),Z1903,Z1903⟩,⟨(R u62 Z2780 62),Z6803,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R (R Z7381 u99 99) u116 116),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37522 ok37522)
