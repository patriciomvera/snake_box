import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28819 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704906874748956) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 8633977032190565351452) (lf 12013854883) (lf 12013854883)) (node (lf 936859236700815496) (lf 9150639012831959007304) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943847) (lf 1044942877501194288) (lf 16040943847) (lf 16040943847))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1053958868151468072) (lf 130304007577771) (lf 130304007577771)) (node (lf 16174948559) (lf 6125039683181291503624) (lf 16174948559) (lf 16174948559)) (lf 3227907)) (node (node (lf 10403111059) (lf 1117010364661170262) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 7822257256844736544822) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253801626) (lf 87970996813846) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522871)) (node (node (lf 1279039888305635340) (lf 8633941001194523066392) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953460897) (lf 8486484160886587736122) (lf 12953460897) (lf 12953460897)) (node (lf 13208400238163494748198) (lf 96767761055776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457387))) (node (node (node (lf 1597579) (lf 1080949681536499740) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 9150620974244193681436) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 8855419057754612645974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856721) (lf 1900728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6346382602072256233604) (lf 1080966174479351866) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1117021358502264872) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 828759097586614280) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 30238247673875) (lf 1080990363735162982) (lf 30238247673875) (lf 30238247673875)) (node (lf 12416639127) (lf 8486403093894271664182) (lf 12416639127) (lf 12416639127)) (node (lf 15101321435) (lf 1044942875756363798) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 10805829787) (lf 8634040080386325397528) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8633977051981774651456) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 91270471270436) (lf 136905372803303) (lf 136905372803303)) (lf 3473779))) (node (node (node (lf 11074117765) (lf 126452897726504) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 900819985864507432) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963874826322060) (lf 9150666044325327929434) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 811091) (lf 1044949476047454278) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 954873081494143048) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 8043645201829859950636) (lf 62126769446957) (lf 62126769446957)) (node (lf 22817710148) (lf 15570370568) (lf 22817710148) (lf 22817710148)) (lf 3522841)) (node (node (lf 7896026205551422750854) (lf 837753097467265048) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414197357163462698) (lf 9150566945342316298294) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 193520556818512) (lf 6493992588950267789338) (lf 193520556818512) (lf 193520556818512)) (lf 3473749)) (node (node (lf 53330676293657) (lf 837755296490520604) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 9150566950839874437184) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355992207350703931434) (lf 1044928583178731558) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 963864887317676076) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361715875) (lf 900825483422728232) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 127554489901094) (lf 14966989007) (lf 14966989007)) (lf 25233924214)) (node (node (lf 11879456909) (lf 1008922874092453972) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 8855392013067104190508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 118211594469526) (lf 96766418878476) (lf 118211594469526) (lf 118211594469526)) (lf 3408169)) (node (node (lf 32437539397651) (lf 8855211858086892765208) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550856863) (lf 7896107285733515526202) (lf 12550856863) (lf 12550856863)) (node (lf 811075) (lf 114359544709146) (lf 811075) (lf 811075)) (lf 3514795)) (node (node (lf 123708011454609) (lf 7822257242551085383708) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489704943750) (lf 8043744296414825070664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941677) (lf 828759099868315690) (lf 1941677) (lf 1941677)) (lf 837753102634795032)))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8634031075386093895708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249731208) (lf 9150548947436481200212) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911023) (lf 111062486171696) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1080981565829988392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206729) (lf 1044923083607244808) (lf 15101206729) (lf 15101206729)) (lf 3482023)) (node (node (lf 14161240211) (lf 1080983766396960858) (lf 14161240211) (lf 14161240211)) (node (lf 1466533) (lf 8855274924974350483510) (lf 1466533) (lf 1466533)) (node (lf 14832853205) (lf 6493992586751244533782) (lf 14832853205) (lf 14832853205)) (lf 3473723)) (node (node (lf 10537361549) (lf 8043681219631762702360) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 8634085135074296856634) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 127555698163744) (lf 131407277777095) (lf 131407277777095)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 94567060045864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 819749693805658152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 8855473100950141190230) (lf 14832722117) (lf 14832722117)) (node (lf 1085498367919587536) (lf 108864805060676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187979) (lf 900825487919087680) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7822239236948668891180) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8781442887394336833544) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 47832447000599) (lf 1080992562758418538) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 8265096208204882935862) (lf 12282290327) (lf 12282290327)) (node (lf 15101321423) (lf 1044946174291296278) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 10671579287) (lf 8855419023669752184856) (lf 10671579287) (lf 10671579287)) (node (lf 5704851525) (lf 8043735284817523802176) (lf 5704851525) (lf 5704851525)) (node (lf 1117024664621465800) (lf 93469494558756) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 131950455947304) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1035927976698888232) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 114362765934666) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 981894675969933323) (lf 1140957193) (lf 1140957193)) (node (lf 62125695639569) (lf 7822320301741961707564) (lf 62125695639569) (lf 62125695639569)) (node (lf 120960574963908) (lf 82472767504396) (lf 120960574963908) (lf 120960574963908)) (lf 3440925)) (node (node (lf 153933305790472) (lf 963853888912687128) (lf 153933305790472) (lf 153933305790472)) (node (lf 12550824107) (lf 8634112154473037873206) (lf 12550824107) (lf 12550824107)) (node (lf 123710025212113) (lf 6494019610548032061466) (lf 123710025212113) (lf 123710025212113)) (lf 3408215)) (node (node (lf 87046201075363972919787536) (lf 1053928081825529884) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 8634112159970596012096) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 1044931881713664038) (lf 131407411765419) (lf 131407411765419)) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 1080958477897957420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 1053947873035026472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 127555160989744) (lf 16040714443) (lf 16040714443)) (lf 16712007864)) (node (node (lf 14026940553) (lf 1053958870366240852) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564863632) (lf 8265123224305089069100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765696389844703002698) (lf 7674737324360576057356) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244331)) (node (node (lf 120407194837147) (lf 8264961083723387158552) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499311) (lf 8855337977568157040698) (lf 1499311) (lf 1499311)) (node (lf 15504007363) (lf 6125057710773940551712) (lf 15504007363) (lf 15504007363)) (lf 3424613)) (node (node (lf 8265006124671624773776) (lf 9150422815860589019164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 127555698245674) (lf 61030076833839) (lf 61030076833839)) (lf 963853892201398296)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 9150548916650155622428) (lf 3020234789) (lf 3020234789)) (node (lf 12175256455500754599946) (lf 8486511196778003169364) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 202317723713616) (lf 130853695766576) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 9887652990688889487364) (lf 864793392096739386) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693858444) (lf 1080983764853276712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101206673) (lf 1044925282630533128) (lf 15101206673) (lf 15101206673)) (lf 3178761)) (node (node (lf 1286297) (lf 1035951068658057312) (lf 1286297) (lf 1286297)) (node (lf 30239992635415) (lf 8265006136212335362102) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843421) (lf 828755799991205910) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 14832345229) (lf 9150485864056349065240) (lf 14832345229) (lf 14832345229)) (node (lf 13356277955) (lf 9150620990736868098106) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 111061412429856) (lf 131407143526567) (lf 131407143526567)) (lf 3441009))) (node (node (node (lf 2483134469) (lf 102263909990440) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 954857684640038952) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906513093) (lf 9150666042126304673878) (lf 15906513093) (lf 15906513093)) (node (lf 1085497268139327664) (lf 1044949475913236548) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1695889) (lf 1008911878707740736) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 8633895976193365557292) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1044942874816839688) (lf 14430134467) (lf 14430134467)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 7379400274593406222360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099679) (lf 15570485270) (lf 122610245099679) (lf 122610245099679)) (lf 3244363)) (node (node (lf 14966579351) (lf 9150593950447406153752) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 1117024664621465800) (lf 96768029491236) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473785))) (node (node (node (lf 319495) (lf 819749699241558060) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 864793387331960872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 9150666053121420951658) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 15570960464) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 1053952273028038728) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 8486403088396713525292) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 6125039685380314759180) (lf 65426780905495) (lf 65426780905495)) (lf 3277089)) (node (node (lf 12416393367) (lf 1053925882802274328) (lf 12416393367) (lf 12416393367)) (node (lf 12953542839) (lf 9150639002936354357302) (lf 12953542839) (lf 12953542839)) (node (lf 123709958095056) (lf 8781415875692177211418) (lf 123709958095056) (lf 123709958095056)) (lf 3391835)) (node (node (lf 106113677893785) (lf 8633850931400998748188) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023060679) (lf 9150639008433912496192) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071986469458493610) (lf 107763280150566) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 117656804573195))) (node (node (node (lf 900799099506311300) (lf 837769595577647158) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131685) (lf 963880277192015912) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 15972917358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1007675)) (node (node (lf 7674638256168252833928) (lf 981902375571374166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405331) (lf 8634085127377715462188) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350227) (lf 130851279847436) (lf 122610379350227) (lf 122610379350227)) (lf 3391789)) (node (node (lf 6862900449933387776138) (lf 7822257240352062128152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 8486457139288823463994) (lf 175926222913568) (lf 175926222913568)) (node (lf 1053968771877191842) (lf 1044925284241145888) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3359079)) (node (node (lf 2617548835) (lf 8633941003393546321948) (lf 2617548835) (lf 2617548835)) (node (lf 128106595147973) (lf 9150566955237920948296) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090855) (lf 111062083518506) (lf 132507192090855) (lf 132507192090855)) (lf 1035911486239457304)))) (node (node (node (node (lf 1335431) (lf 1035913683047514123) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 8855446047466539712540) (lf 11611185315) (lf 11611185315)) (node (lf 14698504387) (lf 9150621005030519259220) (lf 14698504387) (lf 14698504387)) (node (lf 132507192107241) (lf 127556906319946) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11611021453) (lf 1035930175722176523) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 91268592222216) (lf 132505178546321) (lf 132505178546321)) (lf 3293449)) (node (node (lf 1745053) (lf 1117015861950873696) (lf 1745053) (lf 1745053)) (node (lf 11437512780695877238806) (lf 9150449851752004452406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810589) (lf 1044931880639922198) (lf 1810589) (lf 1810589)) (lf 3506497)) (node (node (lf 6375612447) (lf 8634031073187070640152) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 7896107289032050409536) (lf 13624729795) (lf 13624729795)) (node (lf 1071984270166999206) (lf 130852622024736) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539313))) (node (node (node (lf 1122437) (lf 117656804573224) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652230) (lf 1035922479140667432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832672909) (lf 8855473103149164445786) (lf 14832672909) (lf 14832672909)) (node (lf 974899) (lf 7674755370644922777670) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 1053947875249963072) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 8855274919476792344620) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 114358336749576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 8855139800492854706200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711688377) (lf 8855401025763917086774) (lf 16711688377) (lf 16711688377)) (node (lf 14967038111) (lf 7305631313796454940698) (lf 14967038111) (lf 14967038111)) (lf 3244369)) (node (node (lf 18143888220177) (lf 9150638986443679940632) (lf 18143888220177) (lf 18143888220177)) (node (lf 954873085387358340) (lf 9150548936441364922432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076604459) (lf 114360215797796) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 1368199) (lf 900814492534374444) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 1008908577555300392) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 101165405528090) (lf 6375989319) (lf 6375989319)) (lf 7986798647)) (node (node (lf 5436088337) (lf 1117002667811340360) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 7896161321232462676012) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 1044925282898968588) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 12416393353) (lf 7379472332187444281368) (lf 12416393353) (lf 12416393353)) (node (lf 12953510047) (lf 8633941019886220738618) (lf 12953510047) (lf 12953510047)) (node (lf 123709823778976) (lf 7305793443383040573466) (lf 123709823778976) (lf 123709823778976)) (lf 3318163)) (node (node (lf 123708011454621) (lf 8633895967397272535068) (lf 123708011454621) (lf 123708011454621)) (node (lf 7896134315035445444742) (lf 8486457146985404858440) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941739) (lf 1044949473899970598) (lf 1941739) (lf 1941739)) (lf 83571943735320))) (node (node (node (lf 106507) (lf 954863185621057590) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 1117002666804314152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 82472499068936) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1958111)) (node (node (lf 1237139) (lf 1053959969609433174) (lf 1237139) (lf 1237139)) (node (lf 1466515) (lf 8855491092258906521644) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 84672461881366) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 8043618172539877081226) (lf 9150422813661565763608) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 8043744288718243676218) (lf 175926222913568) (lf 175926222913568)) (node (lf 23891312676) (lf 1044926383752790048) (lf 23891312676) (lf 23891312676)) (lf 3539303)) (node (node (lf 11476967587) (lf 7896107269240841109532) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 9150593976835685220424) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175194343) (lf 891813893100847152) (lf 16175194343) (lf 16175194343)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 286725) (lf 819740903148535836) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 8855337961075482624028) (lf 15235080355) (lf 15235080355)) (node (lf 8560226109437932765320) (lf 9150666034429723279432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943823) (lf 7674737344151785357360) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269899) (lf 1035927979182309430) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1080980466318344232) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 6493974564656153624584) (lf 123709085573321) (lf 123709085573321)) (lf 3318163)) (node (node (lf 12013723795) (lf 1035947767908483083) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 990912328639266970) (lf 8191075027137100775446) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 156132597514252) (lf 8855301930079440338968) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115288670369) (lf 8634058113476532584506) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 1044931881311010848) (lf 131407277777123) (lf 131407277777123)) (lf 3539307))) (node (node (node (lf 1335443) (lf 1080949681804935196) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 8855491083462813499420) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832771275) (lf 9150566962934502342742) (lf 14832771275) (lf 14832771275)) (node (lf 132507057856689) (lf 15973417070) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 385041) (lf 1116994971229945914) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 1117024657037197352) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 96766150443016) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 47830433718291) (lf 1117019160485757030) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388647) (lf 8633977046484216512566) (lf 12282388647) (lf 12282388647)) (node (lf 123710025162959) (lf 108861718052886) (lf 123710025162959) (lf 123710025162959)) (lf 3211591)) (node (node (lf 10805829783) (lf 9150548914451132366872) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 8855337980866691924032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404873) (lf 1044926384021225508) (lf 132506789404873) (lf 132506789404873)) (lf 3506547))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 13221601413) (lf 13221601413)) (node (lf 1333091880732508196) (lf 954863182198259752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970472298791052) (lf 9150621011627589025888) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 811059) (lf 122059079008326) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 963880280480464968) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 8265006130714777223212) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832804051) (lf 130851011411976) (lf 14832804051) (lf 14832804051)) (lf 3277083)) (node (node (lf 1253401) (lf 864774695634141208) (lf 1253401) (lf 1253401)) (node (lf 1414197357163462682) (lf 8634085132875273601078) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 193520556818464) (lf 6272640667264605274138) (lf 193520556818464) (lf 193520556818464)) (lf 3490133)) (node (node (lf 53330676293649) (lf 864776894657396764) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687948871) (lf 8634085138372831739968) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407546245323) (lf 828759099599880230) (lf 131407546245323) (lf 131407546245323)) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 963864887586111532) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 954868679756480552) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 101166479269930) (lf 16040730831) (lf 16040730831)) (lf 25233924214)) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 9150539918246993887276) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060220711062) (lf 1044931879968833548) (lf 122060220711062) (lf 122060220711062)) (lf 3457321)) (node (node (lf 50031738724379) (lf 9150359763266782461976) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532087) (lf 8043681238323460374586) (lf 1532087) (lf 1532087)) (node (lf 811043) (lf 122056126218266) (lf 811043) (lf 811043)) (lf 3539297)) (node (node (lf 7084274890716363292816) (lf 8043618171436002656284) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1646665) (lf 8634040106774604464200) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 96768432144426) (lf 1957999) (lf 1957999)) (lf 864774700399067160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213133319) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8265123246295321624660) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 114361021104176) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 1080963975456096310) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907620) (lf 1117010363385823272) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948553) (lf 6272631650169745866760) (lf 16174948553) (lf 16174948553)) (lf 3514795)) (node (node (lf 1253523) (lf 1080983766665396314) (lf 1253523) (lf 1253523)) (node (lf 1515685) (lf 9150422830154240180278) (lf 1515685) (lf 1515685)) (node (lf 1810651) (lf 90170020102166) (lf 1810651) (lf 1810651)) (lf 3506491)) (node (node (lf 14832345243) (lf 8265042148516679974936) (lf 14832345243) (lf 14832345243)) (node (lf 5033730115) (lf 8855446063959214129210) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 107762877497376) (lf 131407277777063) (lf 131407277777063)) (lf 3342703))) (node (node (node (lf 872488965) (lf 94567328481320) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 837764092583575592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 9150621006130030886998) (lf 15906463941) (lf 15906463941)) (node (lf 1085498367919587504) (lf 1044943978355015748) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187975) (lf 954868683179196480) (lf 1187975) (lf 1187975)) (node (lf 1433771) (lf 7896026213243641315372) (lf 1433771) (lf 1433771)) (node (lf 14295916739) (lf 12349145096) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 47832446984211) (lf 1117021359777448042) (lf 47832446984211) (lf 47832446984211)) (node (lf 828762948696850582) (lf 8486457137089800208438) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321375) (lf 114359276273686) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 1302683) (lf 9150566928849641881624) (lf 1302683) (lf 1302683)) (node (lf 5704818693) (lf 8265096213702441074752) (lf 5704818693) (lf 5704818693)) (node (lf 136355549880550) (lf 1044928583044513828) (lf 136355549880550) (lf 136355549880550)) (lf 3408249))) (node (node (node (lf 1105927) (lf 131950724382760) (lf 1105927) (lf 1105927)) (node (lf 32438613270563) (lf 1053942375476805672) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465227) (lf 8855491124144743727206) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 15570911306) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 981894679258415176) (lf 2214731789) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 7896107278036934131756) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 1044917586317459468) (lf 1761367) (lf 1761367)) (lf 3490077)) (node (node (lf 153933775577096) (lf 981868287690604568) (lf 153933775577096) (lf 153933775577096)) (node (lf 12550824091) (lf 8855473083357955145782) (lf 12550824091) (lf 12550824091)) (node (lf 123710025212065) (lf 7305676349792728727578) (lf 123710025212065) (lf 123710025212065)) (lf 3424599)) (node (node (lf 123705863954589) (lf 1080949679992406044) (lf 123705863954589) (lf 123705863954589)) (node (lf 127007083520195) (lf 8855473088855513284672) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207851638955) (lf 8781442903887011250214) (lf 129207851638955) (lf 129207851638955)) (lf 83571943604235))) (node (node (node (lf 110511187435657) (lf 1116987273641295879) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 1080969471201902632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 1507451) (lf 14966972615) (lf 14966972615)) (lf 2039992)) (node (node (lf 11879587985) (lf 1080980468130512980) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 108861046964236) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260715)) (node (node (lf 102814874558611) (lf 8633895965198249279512) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499295) (lf 9150485882748046737466) (lf 1499295) (lf 1499295)) (node (lf 15504007331) (lf 6272631663363885400096) (lf 15504007331) (lf 15504007331)) (lf 3457381)) (node (node (lf 8265006124671624741008) (lf 7379562406379015110684) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120437257) (lf 8486484168583169130568) (lf 44535120437257) (lf 44535120437257)) (node (lf 110620845065368920025317422) (lf 107763548586026) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 981868290710913048)))) (node (node (node (node (lf 1335429) (lf 963856091224653852) (lf 1335429) (lf 1335429)) (node (lf 2751766533) (lf 8634058096983858167836) (lf 2751766533) (lf 2751766533)) (node (lf 12175328513094792527882) (lf 8634085149367948017748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 202317723713584) (lf 13154844740) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9887652997286160605194) (lf 963872583899070522) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1433647) (lf 1117012562409111592) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 6272640657369000624136) (lf 16174948497) (lf 16174948497)) (lf 3211529)) (node (node (lf 1253509) (lf 1035951066443415563) (lf 1253509) (lf 1253509)) (node (lf 1396146124410372118) (lf 8486367065097252634678) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101304989) (lf 93468555034646) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 990879889489084556) (lf 7896161310237346398232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624713411) (lf 9150639005135377612858) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 114359947362336) (lf 127008828350631) (lf 127008828350631)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 105562176487464) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 963864884028997672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027366541) (lf 8634085152666482901082) (lf 14027366541) (lf 14027366541)) (node (lf 1007735) (lf 122058944790596) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 1035933476472012864) (lf 1302667) (lf 1302667)) (node (lf 1958063) (lf 9150404810258172526636) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 108860778528776) (lf 14430134419) (lf 14430134419)) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 7822122132363240767512) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136902151184567) (lf 8265105215404137693238) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070927) (lf 130851950936086) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 1826975) (lf 8634112137980363456536) (lf 1826975) (lf 1826975)) (node (lf 14295802051) (lf 8043744292016778559552) (lf 14295802051) (lf 14295802051)) (node (lf 136355549880520) (lf 1044931881579446308) (lf 136355549880520) (lf 136355549880520)) (lf 3506553))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 900822184887795752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 9127813128) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 130855843250256) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1053952273296474184) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8633977040986658373676) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672326) (lf 87970325725196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195173)) (node (node (lf 101715631349911) (lf 1080947480969150488) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953542831) (lf 9150666024534118629430) (lf 12953542831) (lf 12953542831)) (node (lf 123709958095008) (lf 96767358402586) (lf 123709958095008) (lf 123709958095008)) (lf 3440987)) (node (node (lf 123705863938201) (lf 9150359765465805717532) (lf 123705863938201) (lf 123705863938201)) (node (lf 118211393151171) (lf 9150666030031676768320) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062978719843958954) (lf 108862791794726) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 123154362793995))) (node (node (node (lf 900803497552822404) (lf 864791193073483830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131661) (lf 981894675969933352) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (lf 3113082)) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 8855446056262632734764) (lf 1499315) (lf 1499315)) (node (lf 122610379350219) (lf 6051225692985136201750) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 8043492070650799079562) (lf 8043618169236979400728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 8634031091878768312378) (lf 21475369008) (lf 21475369008)) (node (lf 23891558468) (lf 6494001599448057430048) (lf 23891558468) (lf 23891558468)) (lf 3408231)) (node (node (lf 2885984291) (lf 8855301932278463594524) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 8486511190180933402696) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175194347) (lf 114360618450986) (lf 16175194347) (lf 16175194347)) (lf 1053925884748972056)))) (node (node (node (node (lf 1597575) (lf 1035913685531148316) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9150593952646429409308) (lf 11611185285) (lf 11611185285)) (node (lf 15772246211) (lf 8855491114249139077204) (lf 15772246211) (lf 15772246211)) (node (lf 132507192074449) (lf 13960151120) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10537246853) (lf 1053944576446644282) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 1080990361923141672) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 1044926382142177288) (lf 132506252353681) (lf 132506252353681)) (lf 3178765)) (node (node (lf 1745029) (lf 1053968763756265483) (lf 1745029) (lf 1745029)) (node (lf 1396180759362191382) (lf 7822320307239519846454) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1826911) (lf 12349259798) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 2080595991) (lf 8855392002071987912728) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8043681241621995257920) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 6272640672762163413028) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 119855827861544) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 1053936877918584872) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906414733) (lf 9150621008329054142554) (lf 15906414733) (lf 15906414733)) (node (lf 1007715) (lf 111063962566726) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 1080969472745799744) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 9150422824656682041388) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 8191291192222633558024) (lf 1744981) (lf 1744981)) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 9150287705672744402968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622809) (lf 9150548930943806783542) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 87971265249306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375445)) (node (node (lf 35736342732825) (lf 9150666008041444212760) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 8265123235300205346880) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549514) (lf 1044949473765752868) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3375485))) (node (node (node (lf 1630343) (lf 900814492802809900) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 1053944574500093992) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 882793496149786656) (lf 7449731143) (lf 7449731143)) (lf 7986667575)) (node (node (lf 5436219409) (lf 1117002668079775816) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 8043735273822407524396) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 7453250294686092181516) (lf 122609976533143) (lf 122609976533143)) (lf 3227943)) (node (node (lf 101715631349897) (lf 7822194189957278826520) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581239) (lf 8855301948771138011194) (lf 1581239) (lf 1581239)) (node (lf 1859683) (lf 7453376403172240179226) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 106113677861009) (lf 8855256896282189807644) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486430125394151096454) (lf 8634031099575349706824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726061) (lf 122056931524646) (lf 15906726061) (lf 15906726061)) (lf 83572212170776))) (node (node (node (lf 221195) (lf 954863185889493046) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 963886874261880872) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 6051225685288554807304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1949918)) (node (node (lf 1269907) (lf 1080981567373705302) (lf 1269907) (lf 1269907)) (node (lf 12550856883) (lf 9150638997438796218412) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 1044919786011836438) (lf 120410684874907) (lf 120410684874907)) (lf 3359031)) (node (node (lf 1286173) (lf 7379562404179991855128) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 8855401027962940342330) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 93469226123296) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 8634112164368642523208) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192058063) (lf 12349472816) (lf 132507192058063) (lf 132507192058063)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 1044945627757707400) (lf 8265105231896812109908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 108863462883376) (lf 16040943791) (lf 16040943791))) (node (node (lf 1400971) (lf 1053942377423388726) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1117009263874179112) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595529) (lf 828750301493461000) (lf 132505178595529) (lf 132505178595529)) (lf 3350935)) (node (node (lf 14161207443) (lf 1053962168632688730) (lf 14161207443) (lf 14161207443)) (node (lf 12416606373) (lf 8486340043499488362550) (lf 12416606373) (lf 12416606373)) (node (lf 999919527894007962) (lf 1044923084546768918) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391803)) (node (node (lf 10805813403) (lf 9150449835259330035736) (lf 10805813403) (lf 10805813403)) (node (lf 106115221553312) (lf 8855419042361449857082) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608643271) (lf 891813892027105312) (lf 128108608643271) (lf 128108608643271)) (lf 3162479))) (node (node (node (lf 1597587) (lf 1116978478555529244) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 9150638988642703196188) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906513099) (lf 8634085150467459645526) (lf 15906513099) (lf 15906513099)) (node (lf 132507057660081) (lf 130857454469230) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 647215) (lf 1116994971498381370) (lf 647215) (lf 647215)) (node (lf 1450159) (lf 6863008545114027376684) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 8191147077034557440008) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 30238650343447) (lf 1117019160754192486) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388631) (lf 8855337975369133785142) (lf 12282388631) (lf 12282388631)) (node (lf 15101321431) (lf 1044943975268007958) (lf 15101321431) (lf 15101321431)) (lf 3227975)) (node (node (lf 1319071) (lf 8265123213309972791320) (lf 1319071) (lf 1319071)) (node (lf 1613893) (lf 9150485886046581620800) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 6494019616045590200356) (lf 136904835915977) (lf 136904835915977)) (lf 3539315))) (node (node (node (lf 1351813) (lf 128651921014824) (lf 1351813) (lf 1351813)) (node (lf 1333088032240467976) (lf 981884780365135912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062970471896088716) (lf 8855491120846208843872) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 679987) (lf 15570878534) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 981894675969933319) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416572945) (lf 8633941012189639344172) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916741) (lf 1044957168468213768) (lf 14295916741) (lf 14295916741)) (lf 3375389)) (node (node (lf 18143619768329) (lf 900803493189976088) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414197357163397146) (lf 8855446061760190873654) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1585320401457250336) (lf 6494001596149522546714) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539285)) (node (node (lf 87045020344130017658339344) (lf 900805692213231644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 7305703377987562766374) (lf 131407546245291) (lf 131407546245291)) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 981879285827190828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 981890277923356712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 101166881923120) (lf 13893198023) (lf 13893198023)) (lf 3080313)) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8855401020266358947884) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999917328870719638) (lf 12349177868) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522857)) (node (node (lf 85232590957989897410068490) (lf 7379517368183718068248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532079) (lf 8265042167208377647162) (lf 1532079) (lf 1532079)) (node (lf 7181492323) (lf 15570518042) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 8264866511433774596240) (lf 8633913981795782049820) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453701) (lf 8855401035659521736776) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856929895) (lf 1044931881982099498) (lf 62129856929895) (lf 62129856929895)) (lf 900803497418096664)))) (node (node (node (node (lf 1106053) (lf 900805696441352220) (lf 1106053) (lf 1106053)) (node (lf 2751766563) (lf 8634040082585348653084) (lf 2751766563) (lf 2751766563)) (node (lf 58829979639883) (lf 8634058127770183745620) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 122057602613296) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1116992772206690358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907596) (lf 1008926169741606952) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027399313) (lf 828752500516749320) (lf 14027399313) (lf 14027399313)) (lf 3547567)) (node (node (lf 1286291) (lf 1117012563415990362) (lf 1286291) (lf 1286291)) (node (lf 12349489316) (lf 7379562420672666271798) (lf 12349489316) (lf 12349489316)) (node (lf 14832853149) (lf 91269531746326) (lf 14832853149) (lf 14832853149)) (lf 3522875)) (node (node (lf 10805813389) (lf 8633977029991542095896) (lf 10805813389) (lf 10805813389)) (node (lf 5570601027) (lf 9150593969139103825978) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 7674737335355692335136) (lf 128108608413863) (lf 128108608413863)) (lf 3375473))) (node (node (node (lf 2483101701) (lf 100064618266664) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427555) (lf 864785690750451752) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832722061) (lf 8855491115348650704982) (lf 14832722061) (lf 14832722061)) (node (lf 1085498367919390896) (lf 111063828348996) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1302673) (lf 963875882433953856) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 8264961094718503436332) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 127555697967112) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 47832447049751) (lf 1117024658043895920) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 8634031089679745056822) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099727) (lf 1044949472826228758) (lf 122610245099727) (lf 122610245099727)) (lf 3408201)) (node (node (lf 14966579355) (lf 8634085116382599184408) (lf 14966579355) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 8634031095177303195712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131957033582792) (lf 8781415881189735350308) (lf 131957033582792) (lf 131957033582792)) (lf 3424633))) (node (node (node (lf 73735) (lf 136348502523944) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1080963973643681832) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 9150639029324633423974) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 130855440597066) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1008916276754251848) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 8043681230626878980140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 6051225687487578062860) (lf 47834326425623) (lf 47834326425623)) (lf 3522845)) (node (node (lf 10805780631) (lf 1008889885857480728) (lf 10805780631) (lf 10805780631)) (node (lf 12550758555) (lf 9150620988537844842550) (lf 12550758555) (lf 12550758555)) (node (lf 123710025113761) (lf 7453250302382673575962) (lf 123710025113761) (lf 123710025113761)) (lf 3490135)) (node (node (lf 106113677910169) (lf 1116978477548240924) (lf 106113677910169) (lf 106113677910169)) (node (lf 118211393167559) (lf 9150620994035402981440) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071986469458690250) (lf 12349390886) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9328459783))) (node (node (node (lf 684626317392527492) (lf 1116987274648551468) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 1116998268757737512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 13959651408) (lf 16040714439) (lf 16040714439)) (lf 1007723)) (node (node (lf 14027071633) (lf 1117009264881107028) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844702937114) (lf 114358605185036) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326251)) (node (node (lf 120409073885339) (lf 9150404799263056248856) (lf 120409073885339) (lf 120409073885339)) (node (lf 864793395251757214) (lf 8043735281518988918842) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15772442819) (lf 6493992592248802672672) (lf 15772442819) (lf 15772442819)) (lf 3506533)) (node (node (lf 8265006124671490523280) (lf 7822284264148849655836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1477224663142137864) (lf 8634058121173113978952) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13503521126143398363182) (lf 7674737340853250474026) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008889888475185176)))) (node (node (node (node (lf 1597573) (lf 981870489734168604) (lf 1597573) (lf 1597573)) (node (lf 3020201989) (lf 9150566931048665137180) (lf 3020201989) (lf 3020201989)) (node (lf 14698537163) (lf 8855446078252865290324) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792661942320) (lf 13289062470) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 95117487743109) (lf 981886982677020730) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 1053965465221333032) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353737) (lf 828753600028393480) (lf 132506252353737) (lf 132506252353737)) (lf 3227913)) (node (node (lf 1745049) (lf 1053965467167572064) (lf 1745049) (lf 1745049)) (node (lf 1396180759362289702) (lf 8633941017687197483062) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1810645) (lf 1044928582104989718) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 2214846491) (lf 8043735262827291246616) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 9150666026733141884986) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 122056528871456) (lf 131407143297191) (lf 131407143297191)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832771213) (lf 8855446081551400173658) (lf 14832771213) (lf 14832771213)) (node (lf 974947) (lf 15570862148) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1035933474257109003) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 7379535393577343860780) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1044943974328483848) (lf 14698569923) (lf 14698569923)) (lf 3293463)) (node (node (lf 118209782161559) (lf 8264843990133075312664) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 8486466144289054965814) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967070879) (lf 1071984264730230806) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 1318945) (lf 9150620972045170425880) (lf 1318945) (lf 1318945)) (node (lf 14295834821) (lf 8486466149786613104704) (lf 14295834821) (lf 14295834821)) (node (lf 1925227) (lf 127555698196516) (lf 1925227) (lf 1925227)) (lf 3539321))) (node (node (node (lf 1122439) (lf 837764098019508268) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 954865381221548072) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 792716006044074006) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 15571075166) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1080973870792310856) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 8855337969871575646252) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 6272631652368769122316) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227941)) (node (node (lf 10805780617) (lf 1116976278524985368) (lf 10805780617) (lf 10805780617)) (node (lf 12953542815) (lf 7379562422871689527354) (lf 12953542815) (lf 12953542815)) (node (lf 1013431976714698912) (lf 1044931880908357658) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473755)) (node (node (lf 106113677893777) (lf 7379517370382741323804) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 8043735289215570313288) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 111061815083046) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 126452897726475))) (node (node (node (lf 900803498022609030) (lf 900819985864507399) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1053952271081603112) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 76974940848136) (lf 62128917192777) (lf 62128917192777)) (lf 1941725)) (node (node (lf 5570224147) (lf 1035945571099918422) (lf 5570224147) (lf 5570224147)) (node (lf 1532083) (lf 9150593961442522431532) (lf 1532083) (lf 1532083)) (node (lf 122610245066955) (lf 6272586621870053474326) (lf 122610245066955) (lf 122610245066955)) (lf 3522861)) (node (node (lf 8043618172539944263818) (lf 8264979098121896673304) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 21475368992) (lf 8855392020763685584954) (lf 21475368992) (lf 21475368992)) (node (lf 23891558436) (lf 828753601639006240) (lf 23891558436) (lf 23891558436)) (lf 3424615)) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 8634085142770878251080) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090831) (lf 15570649130) (lf 132507192090831) (lf 132507192090831)) (lf 1053925885017407512)))) (node (node (node (node (lf 1204363) (lf 1053928083772227612) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 8634112140179386712092) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772377291) (lf 9150639019429028773972) (lf 15772377291) (lf 15772377291)) (node (lf 132507192074417) (lf 1071971072872398928) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11610988677) (lf 1053944576715079738) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 1117019159478976552) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906933904) (lf 6494019600652427411464) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195149)) (node (node (lf 954848893111255172) (lf 1053968765970890854) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 101717107957911) (lf 8043681236124437119030) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 1071957876451164182) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8265042170506912530496) (lf 15235342531) (lf 15235342531)) (node (lf 1071984270166769830) (lf 828753601907441700) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 119856096297000) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472298791108) (lf 8855491117547673960538) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1007699) (lf 8781560015069509140550) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 1116998269764829248) (lf 1695879) (lf 1695879)) (node (lf 26941055115281) (lf 7379562415175108132908) (lf 26941055115281) (lf 26941055115281)) (node (lf 186922681647172) (lf 1044949471886704648) (lf 186922681647172) (lf 186922681647172)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 774702701744554008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 8265123229802647207990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 8781370839695903424538) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 53328528777241) (lf 774704900767809564) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630151028807) (lf 8634058116775067467840) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355992209000575549482) (lf 15570599972) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3391869))) (node (node (node (lf 1122313) (lf 954857688062918700) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 1080966172666970152) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 10738425888) (lf 14027448523) (lf 14027448523)) (lf 2039929)) (node (node (lf 9731940489) (lf 963886877550231636) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8265096202707324796972) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060220809414) (lf 93467883945996) (lf 122060220809414) (lf 122060220809414)) (lf 3309863)) (node (node (lf 828750302635278472) (lf 8264916047727113371672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581231) (lf 9150449853951027707962) (lf 1581231) (lf 1581231)) (node (lf 843875) (lf 108861986488346) (lf 843875) (lf 843875)) (lf 3440993)) (node (node (lf 123705863905425) (lf 9150404801462079504412) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466154191170060422) (lf 8855392028460266979400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974509) (lf 15570616358) (lf 1974509) (lf 1974509)) (lf 774702707851493400))) (node (node (node (lf 352267) (lf 963870384875814966) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 981901273039798312) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 84671522357256) (lf 14027448521) (lf 14027448521)) (lf 3187075)) (node (node (lf 1466515) (lf 1080981567642140758) (lf 1466515) (lf 1466515)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 8781343815899115896854) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408183)) (node (node (lf 18143888236557) (lf 7822284261949826400280) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526449) (lf 9150548933142830039098) (lf 12953526449) (lf 12953526449)) (node (lf 61029808136231) (lf 828759099197227040) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 8855473093253559795784) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194319) (lf 127555698294832) (lf 16175194319) (lf 16175194319)) (lf 85770966990876))))) (node (node (node (node (node (lf 286739) (lf 837755301658050588) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 8634040113371674230868) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911055) (lf 1044943977012838448) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 1053942377691824182) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1053959967663112232) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 87970057289736) (lf 132506252353743) (lf 132506252353743)) (lf 3449251)) (node (node (lf 12013756563) (lf 1053962168901124186) (lf 12013756563) (lf 12013756563)) (node (lf 1515699) (lf 8633913996089433210934) (lf 1515699) (lf 1515699)) (node (lf 15101305051) (lf 8781370837496880168982) (lf 15101305051) (lf 15101305051)) (lf 3440955)) (node (node (lf 88521223397517) (lf 7822320290746845429784) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 9150566947541339553850) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 12349341728) (lf 128108608643239) (lf 128108608643239)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1116978478823964700) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 9150666010240467468316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027415693) (lf 9150593984532266614870) (lf 14027415693) (lf 14027415693)) (node (lf 132506789224625) (lf 7674737355146901635140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1044931879700398088) (lf 14430150867) (lf 14430150867)) (lf 3260687)) (node (node (lf 47830836387863) (lf 1080992562489983082) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 9150485880549023481910) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162911) (lf 111060741341206) (lf 123710025162911) (lf 123710025162911)) (lf 3260743)) (node (node (lf 14966595743) (lf 8634058094784834912280) (lf 14966595743) (lf 14966595743)) (node (lf 5704818755) (lf 7896161332227578953792) (lf 5704818755) (lf 5704818755)) (node (lf 136905372803273) (lf 7453250307880231714852) (lf 136905372803273) (lf 136905372803273)) (lf 3252619))) (node (node (node (lf 1613957) (lf 128652189450280) (lf 1613957) (lf 1613957)) (node (lf 1333091880732491784) (lf 1008906378532012072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1062970472298741900) (lf 9150639026026098540640) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13651140118577370775602) (lf 130855172161606) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187857) (lf 981894678989979720) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 9150449846254446313516) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832804037) (lf 828744804203675660) (lf 14832804037) (lf 14832804037)) (lf 3391773)) (node (node (lf 153933775577110) (lf 954846689523728408) (lf 153933775577110) (lf 153933775577110)) (node (lf 11585104749883086422042) (lf 9150593966940080570422) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556703776) (lf 1044926383350136858) (lf 193520556703776) (lf 193520556703776)) (lf 3359063)) (node (node (lf 87046200935750735069642768) (lf 1008892084880736284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962027) (lf 96768163708966) (lf 131407411962027) (lf 131407411962027)) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 1008900883591462956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 1008911876090232872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 11812167728) (lf 14966972619) (lf 14966972619)) (lf 2040040)) (node (node (lf 11879456905) (lf 1053958870097805396) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 9150548925446248644652) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 102815008792731) (lf 7896026202248525037592) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532063) (lf 8633977048683239768122) (lf 1532063) (lf 1532063)) (node (lf 15772475619) (lf 130852219371546) (lf 15772475619) (lf 15772475619)) (lf 3391845)) (node (node (lf 8265006124671624773784) (lf 8855274910680699322396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 40136939708425) (lf 9150548940839411433544) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 12349423658) (lf 62129856929839) (lf 62129856929839)) (lf 954846692946640920)))) (node (node (node (node (lf 1138821) (lf 900805692213133323) (lf 1138821) (lf 1138821)) (node (lf 3020202019) (lf 8855401011470265925660) (lf 3020202019) (lf 3020202019)) (node (lf 58829979607107) (lf 9150566961834990714964) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 15570698288) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887580933094851559428) (lf 1116992772475125814) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 1053962166686400552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079633) (lf 90169080578056) (lf 16175079633) (lf 16175079633)) (lf 3383707)) (node (node (lf 1745043) (lf 1117012563684425818) (lf 1745043) (lf 1745043)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1044926383081701398) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 14832378013) (lf 8855337958876459368472) (lf 14832378013) (lf 14832378013)) (node (lf 5033746499) (lf 8855473085556978401338) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 108862389141536) (lf 131407143526599) (lf 131407143526599)) (lf 3408241))) (node (node (node (lf 4630585349) (lf 100064886702120) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 900814488306286632) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832771269) (lf 9150639020528540401750) (lf 14832771269) (lf 14832771269)) (node (lf 1085498367650955440) (lf 114362363281476) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1433745) (lf 981890280943468608) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 8486322023603420708908) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 107761266884616) (lf 14698602707) (lf 14698602707)) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 702645107438092312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 8855392018564662329398) (lf 12416639129) (lf 12416639129)) (node (lf 14967070935) (lf 122055857782806) (lf 14967070935) (lf 14967070935)) (lf 3195211)) (node (node (lf 1302679) (lf 8855446045267516456984) (lf 1302679) (lf 1302679)) (node (lf 13490495683) (lf 8855392024062220468288) (lf 13490495683) (lf 13490495683)) (node (lf 136355080093896) (lf 828759099465662500) (lf 136355080093896) (lf 136355080093896)) (lf 3449251))) (node (node (node (lf 188423) (lf 136348770959400) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1116992771199516712) (lf 58827831894059) (lf 58827831894059)) (node (lf 6376005711) (lf 9150666050922397696102) (lf 6376005711) (lf 6376005711)) (node (lf 15168323762) (lf 122059750096976) (lf 15168323762) (lf 15168323762))) (node (node (lf 5435957261) (lf 1035937874518523976) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491159056) (lf 8265042159511796252716) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 10268893321) (lf 1035911484024356888) (lf 10268893321) (lf 10268893321)) (node (lf 102816283967642) (lf 8855491097756464660534) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890896033) (lf 93468823470106) (lf 123709890896033) (lf 123709890896033)) (lf 3359067)) (node (node (lf 123705863954585) (lf 7379472334386467536924) (lf 123705863954585) (lf 123705863954585)) (node (lf 127007486189767) (lf 8855491103254022799424) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071986469458690218) (lf 127555698212902) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9060024331))) (node (node (node (lf 7379382255801213173892) (lf 1116987274916986924) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1900667) (lf 16040845519) (lf 16040845519)) (lf 1007707)) (node (node (lf 14027202705) (lf 1117009265149542484) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 9150566939844758159404) (lf 3691405347) (lf 3691405347)) (node (lf 12765696388194831515674) (lf 15570403340) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375405)) (node (node (lf 120409073868947) (lf 7379535382582227583000) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 8265096210403906191418) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 90170691190816) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 1335331) (lf 7896071240443822080028) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 8855419050058031251528) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503516619794991923246) (lf 108863060230186) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008889888743620632)))) (node (node (node (node (lf 1204359) (lf 1008892087498440732) (lf 1204359) (lf 1204359)) (node (lf 10773096719422698307588) (lf 8634085118581622439964) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15772278987) (lf 9150593983432754987092) (lf 15772278987) (lf 15772278987)) (node (lf 202317723467824) (lf 13557497930) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537279629) (lf 1008908580172857402) (lf 10537279629) (lf 10537279629)) (node (lf 3288719399) (lf 1080987063388209192) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 7305658325498614562824) (lf 123709085524113) (lf 123709085524113)) (lf 3260681)) (node (node (lf 1286277) (lf 1080987064931844192) (lf 1286277) (lf 1286277)) (node (lf 1396180759362289686) (lf 8855301946572114755638) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832803997) (lf 96767089967126) (lf 14832803997) (lf 14832803997)) (lf 3473729)) (node (node (lf 2214846487) (lf 8265096191712208519192) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 7822320312737077985344) (lf 15235326147) (lf 15235326147)) (node (lf 1071984270166999238) (lf 15570567200) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506545))) (node (node (node (lf 9463472261) (lf 116557292929064) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 1008900880973791272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906513037) (lf 9150593986731289870426) (lf 15906513037) (lf 15906513037)) (node (lf 974931) (lf 130855037943876) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1053947874981527616) (lf 1695883) (lf 1695883)) (node (lf 35737416622121) (lf 8043618180232095678508) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 111059801817096) (lf 14698569875) (lf 14698569875)) (lf 3326231)) (node (node (lf 118209782145171) (lf 8633778871607937433624) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 8634040096878999814198) (lf 12953526425) (lf 12953526425)) (node (lf 14967038159) (lf 6493974574551758274586) (lf 14967038159) (lf 14967038159)) (lf 3211601)) (node (node (lf 18144022470681) (lf 8855491081263790243864) (lf 18144022470681) (lf 18144022470681)) (node (lf 13490495621) (lf 8634040102376557953088) (lf 13490495621) (lf 13490495621)) (node (lf 61030076801099) (lf 108862657576996) (lf 61030076801099) (lf 61030076801099)) (lf 3187075))) (node (node (node (lf 1237127) (lf 864785695515344940) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 981886979388424232) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 101165137092630) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 130856782774366) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 1080973871060746312) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 9150485875051465343020) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 90169349013516) (lf 122609976631495) (lf 122609976631495)) (lf 3162407)) (node (node (lf 12416458905) (lf 7084324427007554584600) (lf 12416458905) (lf 12416458905)) (node (lf 1581243) (lf 8043645209526441345082) (lf 1581243) (lf 1581243)) (node (lf 123709957996704) (lf 12349292570) (lf 123709957996704) (lf 123709957996704)) (lf 3490139)) (node (node (lf 123705863938193) (lf 7896026204447548293148) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023109831) (lf 8265096218100487585864) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 114360350015526) (lf 16175177963) (lf 16175177963)) (lf 128652189450247))) (node (node (node (lf 1138699) (lf 900819990092513334) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1080973869248479272) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 6124994647185017716744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1933532)) (node (node (lf 5570256915) (lf 1035945568885194763) (lf 5570256915) (lf 5570256915)) (node (lf 1466531) (lf 9150620983040286703660) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 828747003898052630) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 8043618171440365453450) (lf 8633913979596758794264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 9150539925943575281722) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719646969892) (lf 91270202834976) (lf 195719646969892) (lf 195719646969892)) (lf 3457383)) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 128106595147913) (lf 8855446071655795523656) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 882806693846089776) (lf 132507192090799) (lf 132507192090799)) (lf 1080947482513244184)))) (node (node (node (node (lf 1335435) (lf 1053928084040663068) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 9150666041026793046100) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507191877809) (lf 14899675230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11611119757) (lf 1080966174210916410) (lf 11611119757) (lf 11611119757)) (node (lf 7449468967) (lf 1080992560946429992) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 93467615510536) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 8265042165009354391606) (lf 12416639143) (lf 12416639143)) (node (lf 123710025195735) (lf 107762206408726) (lf 123710025195735) (lf 123710025195735)) (lf 3227973)) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8486403099391829803072) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7305658340891777351716) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424627))) (node (node (node (lf 1155205) (lf 123154362794024) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 837769590141796392) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280788394124) (lf 9150639022727563657306) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1007667) (lf 114362497499206) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 954873081225707592) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 7822284272944942678060) (lf 62125695672361) (lf 62125695672361)) (node (lf 22817710162) (lf 122054918258696) (lf 22817710162) (lf 22817710162)) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 819738698689347608) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 8634058111277509328950) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 6272631660065350516762) (lf 53332689952801) (lf 53332689952801)) (lf 3424597)) (node (node (lf 53330676293661) (lf 819740897712603164) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 8855419045659984740416) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355992209000575352874) (lf 1044957170347261988) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 954857688331354156) (lf 22541666230281) (lf 22541666230281)) (node (lf 102816082649251) (lf 1116994970222805032) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 11006861348) (lf 14027448519) (lf 14027448519)) (lf 25233924214)) (node (node (lf 10805715085) (lf 1008922873824018516) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8634031084182186917932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060220809366) (lf 1044928581433901068) (lf 122060220809366) (lf 122060220809366)) (lf 3326247)) (node (node (lf 1269787) (lf 8633850929201975492632) (lf 1269787) (lf 1269787)) (node (lf 1581215) (lf 7822320309438543102010) (lf 1581215) (lf 1581215)) (node (lf 876643) (lf 8781541976481743814682) (lf 876643) (lf 876643)) (lf 3490145)) (node (node (lf 123708011454617) (lf 7379535384781250838556) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486466157489772093574) (lf 9150539933640156676168) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177901) (lf 1044957170481479718) (lf 16175177901) (lf 16175177901)) (lf 819738704125280280))) (node (node (node (lf 614411) (lf 981884783385329718) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1008922871206674472) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206735) (lf 6051252706886319079432) (lf 15101206735) (lf 15101206735)) (lf 3195139)) (node (node (lf 1728659) (lf 1117010364392734806) (lf 1728659) (lf 1728659)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 828750302432985110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424567)) (node (node (lf 156132798865434) (lf 8265006119719660945432) (lf 156132798865434) (lf 156132798865434)) (node (lf 12953526433) (lf 8265123232001670463546) (lf 12953526433) (lf 12953526433)) (node (lf 13208400242012121219110) (lf 7305703374689027883040) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441003)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 8855491107652069310536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194287) (lf 107763951239216) (lf 16175194287) (lf 16175194287)) (lf 85771235426332))))))
set_option maxRecDepth 524288 in
private def p28819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b6042826c84cb02141324267810a099a134c08504d139d60428e7484d702141354e79810a39e21edc05b07b504e602b8138827f015c09f414180ae050203ac05500e9028604080a0827b015c09e413b80ae04ea038c05500e105ce041817282e3020c0b84177810605da1eec05b07b90f7e02d83de87b3016c1ec4f5d82a23d72753c3991d4d3cee0748f3a9f030acc7a24f7f80ae068c0a98138838b07140324f258346015c0a68f249efb15b401446f38f2a1bca7bdc4371d191b0e06f8081014239b40f243e18bc20a2a0b2c07b02c9094e02d83e082cb059436182528dd7176c14646c38dd61b0a399c70f0e653afe01d8ebe9ef307dc10e4f7787a2138273bc0851ced3dd602a803b00e13dce235859e9ee3168c0384f6f894239ea7b6c0ef1ed7118406246858d0a02427b4c60f08f11e7639086908cfb013403f867d0f393d9e3cc871d0e360dea7b2c7230e5f1ee43974f3385b60312053c0a71e6604c2210c08708413d8e02c82a301893d8605882e69e7b00ac048479d889601341c7879c9e3f01343cec3e9078d1a9635280a68e6b1cd423c46a58d4a1a5403446ab8d56029a23dc53f08f51a8635080a68df33c7c11446dd8f7e1e7432346b583f20a42356c62705cd1a66026823d005a0192113c6950df1001e0a280d1047e0a5c02686990eb21b74113800700061ab234cc04d0d321ad479e4f298016029c794867e8e3f1e9c38f4f5f8c3a3a4a7aec0f91e691cae387872a9d23187417346858d0a029a351c6a3014d11ee053847b1d221a82367cf5306f5071636781c49e6307dc7984f5b8d2a1a7a7acc4a50a3a13aa78ac0591e293d5e37187b09eab0aec1bd47058f7e1c12375c7870dd5010604080e1050e01027a9c7ad0e293d4615182328cc319847a7c6730f561efc3de46e38f2a1b8a7a6c33712d501b605680b900d93d2e2518f0a8d171a2c3a14f1585463c523a8c7bf0ea13d2616383728e231ac437447038e061f2438847ad8f5e1eb2354c6a9014d1cf63df873c8d1f0dcc34787029e8f0e1478cc0df1e313d1623180c49e6b015c0d7832102711b6e3d386da8d9f1b3c34ac7a70d291b9e3e48702859b1b9c79a82cc80df00e4037469d8f721a7273dc6470ce639ec3cd4f218c8e3c843b24041808202827a0c07d00a207d47a082510db21ca63dc86e68daf06540be80a7011e1a1635087b70d351a0e0668277059919f639580a70d0a1aaa002c6d70dba19f434186910e5200127a1c6a5014d001600280688e4b1e9c3924f4183ea08a279fc0f30d4d3cf60328001025d3cee01d8e989e7302341658f378d3a3cd63dc86f680db00e4036445d810e117406246a78d4e029a358c7a70d613cce35887a70d491a9e35386b3025d001600283c69e3302040c68f189e37013c01680d1028a01940538f1b0d213cc61578059063e08ca797c31f06193c8e79186d69e5b066c0974f2b80aa01b2390c7b70e413ca63dc86a282eb020c0ba4f27815a0b7a792c0f902711ab609780650d5a3c8e3db86909e431f243cd4f1d810a3c72752c0871d491df63df877c9e3f1b7405386830d513c7615582689e371edc3504f19807e028278bc059055e3c560fb823280e7015403947938c261a26344879282f3020c0bc4f13876a1c0628a84c88d1b1a343804f118402080c3274ed58a323b52787c12904463432786c5a50ccd3c2e25f86638e86198c345c68b0f653c260de85428e231c441ba4f07826a0caa782c6510cbd3c0e0b1817e8d0f1eb4343871506e53c0615a83729dff0cc43354efd8ebe1a2c38c83749df73aa4014468f8d1e1c4277cc1f90082087277bc375062e3bd638886fb8f921bea779c73d0f7e1d6a778c50b0ced3bbe09483169ddb088c18a479f8f3e191a775c4930c593ba6364873f8f5e1cfa773c129028d1afe34586be8e9f1f243a74ee58b42199a771c5a70ccd3b8627586470ea61ebc3cf4edf8e761d1e3e487469dbb3b6c32742d585ba0b540624edb804600942b84ed98a32025c0eb81929daf081c15682669dab075404b81929da7196c09484d49da30aac1324ecf8552099a766c5d90a16107421e4ecb8cbe3b262a08ec78f5a1ebc3ae4ec5894212f20fdc1fb03f20d3a761c34f1d8302140fc82ab04cd3afe02a80e700d93af628881a503c93aee04384650732108275cc0ad0162138429d4eb7816203040f2406f80aa03940aa806e8d671e1c3594eb587b63ace2c2864e9d630bd41864eaf816e02f40144ead8af23aae33987690f5e1f02754c1fb03fa193a753c05b08ca0f62752c46708413a8e07f84b89d4314442214e9f8c92137a0adc0e500aa056c0364e9d81f2047274dc511088d07b605580b903d1079e0f680ad03cd3a6602a83fd00e13a5e2f086769d2b118424e4e9381d60e0c1734e918f6e1cd2747c10b043200a2746c54f0ced3a2e2a486769d13069c0f2854b0ced3a1e22f805b07de0e441ed4e858ce60dcc3de87bf0e253a0e2f08e818a3219da73fc4e91cfb19cc3a78e7b8f921eea73cc5c51cef0ab41344e7583fe0992739c6610aea39c63d587678f7e1d9a737c2790ce61bcc3ca87c29cdb1784735c5110ced39a630385969ccf120c24b80c49ccb194c3314e63866a19aa730c6490b36165c15882329cbf195433144ad895612b40144e5d8582185a72dc67105da0d0272cc2230485) (ReplayFast.packedGroup 6 0x29e02780a6a0b7012401450598ad2193a82bc2d70bc202641465055818602c411a801300e1414e0d48101028140de232903685d3246c2a042e185d202bc1705051870a3db42ac504f8ed641362ae8574a097128425f50498ee21d92823c5130aa541162878676a087143c2645041895e13fa81fc0fb02e140f62548f12a07712a426450398bae19da81bc39907b540d63b4877ea0671e943448616a0631d0c3e0502f867619aa816c3370cd540ae39e87670ae6190425e5029892a1562813c7a50f021702812c25d069d408e39f8706a043142c20e84fca03f143480c501d8d961f0280dc75b0a8140660b684fea02f3b1c32f500f8ea63cce39f84be9cfb1eac32f491b8eb61d7439e89138f5a12fc31b865e92070e942b944ed923613b240cc5e30cf513b640c891309da240c283867689db19bc73e84ec99b714447a048f785a63cca2ffc5ff0bfa03142e1849b0aa91f562ff80c489db13b440c8913201e3ed22e2cf5306e9170e0eb81cb018913b640c8913201e13b448185210b86140433d82b311ee06ac159881912261f5403b807f00f201f430180c50cee171466d80e3200a15522e1c819122614842e150138566182a47bc60b11cb118c2a845c38cf60acc234860b0b8619da276c8191226403c03d807f201213b427788e50a36127c25288f709ba154474384c8a01f01ec03f85070a1e240c80488e48d8b1b9c36248b584ba173a44cc6730c66197a40cc91b0cee226428c88189133226445a900f0d9a142c481866f0ce5226680983571131405616c862ca02719c403d807d1f360d12808c1f904cd246e80885d9123601fc03e900aa0231e042ec891b0cda1e92807c07b00f206060df8180a01b1c1c3d6865ea017157c2e05009894613ba803c07f08ae1a82802c08101be0312801c5191daa03140408192a003142c281479b8afe1ddc3cd439388420e4c74d4fff8d3a1c8a3cec3c70f3a01a27fec5670b993fee06680330d093fe601783e7078e1e740334ff79c0a3fd61f38dfe9fe70a941be86ac9fe3020c2948521018a005c0b9452d8a5a12bc27e4fef835204040b84fed8bc211127f5c1a91fd3054409c4fe7895e141c28f84fc834303ec0d0818502e1033e067803301213f960b88175021213f279cc69d0e523ce2166c27103e60b327bec56f1ef9163e2c7864e8c3f187c1734fe38ae2193a7f0c5250aa10c7618e839d873a0e6c3274fdf8a2210f27eec45f07b53f6e2fe867a9fb3016c0624fd785e60c32356c0ef0d593f5623582529fa70fc41ed4fd180ae06bc0624fcf8a9a07aa7e6c1b102713f2e2ec85d29f933bd41b94fc792a23f162ec8e809f87180c33d4fc181ce3e527dfc4510d453ef62eb8fbb8be617427cac0391f29189631286769f7306cc1b64fb78a2a19da7dac5dd0ced3ece2ef828e9f630d540624f6d854a06cc7b64faf8bba3a027d6c11d01fa0c327d5c5670ba53ea62538f128beb17d40624fa781f205027c0c1af00ae3e027d2c39707710716015817d03893e8e192864e9f43117c1ec47bd9f3e037c3de4f9f8c4219da7cec3431f371b9c3dd4f999d52087239ac6a10e693e5e38686469f2b05647954f9385ea0d3a7c8c03b1e553e3e1b682b30cf53a3e1908e8e9f1b0e241e34f8b88be094a7c4c1af1f0f03e409c4f858e3619ca7bdc4950c613dc623680c4859b0a5416682509e83176433b4f3d8e9a1e8279cc08d0006094278fc68d0c8d3c6e1c883b89d7b03b40f24eb58ce61c6c1ba4397872e0e543274e8f9e6a04fc081834f0f930db415987c78a4a19ea3e2c0e502aa00e479547c38f821d7c2a047bf852e08ec3dcc0cd006209dc3dc47bd9ef61272361c03f031a1b0a3dcc0791e711a1603c86848df3014437c46d781961b5a3dbc05b1d6919f6229867c800b014c00247af832e3c6a3d3c1131d1d1e7e28c8ebc8f2b01547b84007832e001a3c5c44d1e3d1e2603c8f3c8f0f0a6c7a04069809a01a2032c04d00c9019e02680668b7f19b42df45c18cda17022dec66d0b7916ee33685ba89db19bc27644e98cde13a2048c0790121094603e8250878f014c1e3408d80f20232209c07f08250f1602983c48793014c1e4422b80a208aa114c051045104c602781308267013c099412f809e04ba208c07f0821023e03c808e812701e404943418ce20d02277c66f09dd13ae33784ea868f19c41a343458ce20d121a1c67106851e163d7879e8eeb1ebc3ba474b8f5e1d2a37fc7af0dfd1af63d786bc8ed31ebc3b447618f7e1ef2378c7bf0de11b1e3df86c680171e9c00546d58f4e1b52350c7b70d411c763db87848e371c7438d470d8e3a1c3237ac71d0de91b9638e86e48d9b1c7436646c18e3a1b023afc7610ebd1d5e3b087568e9b1d843a647438ec21d0a365c7610d951e063ca87808eef1e543bb476b8f2a1daa340c7c90d011dee3e4877a8ee31f243b8470f8e1e1e2a3acc7590f111b463c386d08cff1ee433f46d38f721b4a339c7c70ce51f063e286728f7b1ef433947bb8f7619ca3d2c7c30ce51e8e3e086728c8f1e9432347a18f46191a3cdc7a10c8d1a063cd864680171a04005467f8cfe002a0e2c0d1009a0712796c0f3009e3cb27c1c0dd006e3caa7a8c0591ea13d663378f589daf021476b4ecf810a3b3a768c0851da108ce02c8232846f016411b423580b208d211cc0590471)) (q (ReplayFast.packedGroup 6 0x1e4241ec087010a178c2f2883d110d213e05a801f0466002c492888f109e21c61118dce907b176c2e84827904e059641e88a5001621c432a88090cbe195404280830f561ea437d87610cde18fc3368c6318ae316418a829b03ea066c0798164913b19b440f889c90a71cec3a384d4904f201441e885305da33d428a88271e8224aa413c86f049a31ec48790d902c604644134cf5900a20f4437885305da19c44778cf51a7e43144954d418cb2159473d4d3f810e02142ec85d30ab6159c73d8659124933d60438083093e128c800890e99ab08442bc4ccf8aba39ea480c60b0cf507160ca81c4912b186c24e487b85c60e1242ad0650a85214e402888f107b002c33547ff8a221ffa418c4a720b920be0ef8384904712242ac481f8bae3eea3d0c7a10e8612f2221c5190885206e3d58e5e900b19c43acc7610bdb1eac33241d18e7a12fa005c33903a2002c2f687592192214a3ffc5dd21a11f3628d891b0a851d661be8081010a0c2c14446a98102021416c90d68bdb0ce40e88871001621546ab86551a8231ec44a85b78cde198210ac6750519002e19c81d100160854438440f8102020c7f442159062195410890a6841f141c6b5415b88ae17b4045c7590d51002e851881f10120ce40e8887b100a021404386750ba209bc00f800f043a02d4119808100ee020c0ad87ff105e1f3442385b7042a083c19b87db120220f40b18ccf19ea350c6a6808b024a0484207800b1aa20a7c22b8f428b6f02140418d3f06fe33520adc085010e19d42e880b5003e08cc054800f0106084469f8da71b3636ac6d68da50b6e15d43b786f504f20ad411f8c8b02b63a643168822900b428c19c81d110f6438c137801f001e087405a8233010a020c1088d3f1b360df41bf8cd5104620142fc82231035241e32a82ed120d438e338882f21370bb484d50a3903e0ce40e8824d0cea021c0428da50ba2180485e88838caa19444414da58ce2428a64ec23d04763272411c0851b4a33543ff82bf104543460438081091e110a40fc33903a221ec40f8676a14741d4443500d8422431a6b5c087010614842804cd58102021466a817d1ad5207e6a08c7b01523e5418590c9105e02d400f823304de02a42ec85dd05c6207a666c16321a1241e8068340903f02141088ccd103e09346d28c8b047e366a40fc907103d3fa628981d9032521ee338811910f6244e3e087a30e86244a43dd07510f53bbe28e8d2e98f7021c04185091fd11fee32d8eee83a320244528c7b03a2209c0b1890f0ff624062848d408ff722944048c7b03a2209c0b1890f111e021c0418f5b0a02140c480851b093e12a447787fb1dbf196c09484d51dbe12fa6a0c01d001e0cdc08e41d18616074428b850d11de243c689cd131a6f128c25f47fb866e1fea689c671206107464478d3710de19c404080830326074408c88ef1a263d6c856890e9a271fec0408085120204a46648d0b04ea344a666c081010a020c6668d3f04e635027f4c4a90a05355e1858d37810202140418289051e0e0c679c675032531ee1858d57066e213c0548081001e021404187fb1e5608446668cf31a7e31ec139837d06fe051469b4d57911e0bb44378081010a0d0c383876906fa0a3414485db0416431c49548098166007409c90df066e02cc4048fe91aae00740a090a30ce219ac413888f121e0bb47ce50e18056019286fc0b3016a0db286ec5830c9d436e3d286890c2143663388f9b068d435e2ef828c8e1309341a385bd0f021c223c9c7930f4943563d2876b0ae5434e108904ca1a3088c6a350cf8f0216f2866c081051a02a417350cba0de197a864c655217b19c43304d579fd2202408f8d57217a201230ac7a50d121852483c163120d428e043808321453eee04380851f75431e2af8574a18b19c484e50c386e61c54860c7ad0cc942fe38286fca17b0bb485dc655062e197c85cc68d0f6942de25184bf216b1d0c3d98e5e9f3b058c7ce50b38a4a154a858c49d08853d6e0438083095e140a3c4c02b00ce3d6c3c450af8d1612fa404cd5710123fa600e80b3022204e26abcfe91e4a355a856c4a31e673ccc3d150aba06212f26abc0810106355c672817d1b0d42a62f9862ca14f197c3d590a58ece1d8431d85749fd300740598fe8a14712bc2978504a1430aa40ff8234a13f0a8c84a509d849a426e3dd86e70681081610282070c9d42663278207069d425e3ad8542a12b07dc11a4fd387223f4a849c07f08aa1a82639c0cd01ae31ca848c23d03e2085a847c1ab069a05c2846c1a50189422e288842b0ced422607581a70189421e70983eb1c35421623683dea1070a8413e81f904c942060129059095a04727c8c0e51f2141fe2af8e72a0fb15e483dce710cbd41c602b9070a03312bc80c50798abe15da024c0491f4941de83180c501060d3a7c0cf81067941d67a78e5ea0e70b04742506f8c2641b634487b09fb31cfc3bf4f81a0da0bd47c0906d034a07ac0f185130cd60d3c041816b1efe0d94292867b0aa2138c2318fd89f0306940f581e30a260214292867b0aa23e04837907180b6138a837c1a503d6418c29284e3063711b433d4313862618e418d506d834a0db43e480af03d541ae2dc8412a0d30a941b65067854a0b7a832c75f0f81418e04282ab018941862ec85cea0bf0abc119505d8a4a137a349c67f0d25) (ReplayFast.packedGroup 6 0x19ac333833903d6321c61485a70b4a0b9c65183311696366c2a28d82985b40bc112866b06720cc405c80ab03d60f8c02d805900ae015400d800d1d3231e46598c99190e0f946578e91185a04a41dc8119066a204c45681bf11e53a6602d805907d23a646e98e919d223b945a54ea180b6015465f83e91c853a6602d805707d2348c0a28d8e9d231fb423a87f69d0f0b1c6e348a1817602ac11e823f1b6222841734e258662227a6f4c5a5080d3716163837a9b3f0e247fc4c97915a0b1c47d491f80b6016402a8c971b3e09046e248a19dca3b8c4504545923e0b1c45942258cd60cec1124333847608f4651422587820894335854500b20cc46f483331bae377402c87d901761ab46e382411c330c2c6d043338fb202ec0558b4b047e3b941738e0f0666382a6f4c05b00b2015465c8c9916960ccc490c6790b39151605c83c1015607ac33580550662187c2a28cb9190e360c1858dad0476328c7f98cc08a8b02e405581eb0c3e15146c1823d061636b22a2c61f00b6015c680830b1b5a08f441f89210a8a138419a875b093e074441b4dad80ae01543e7cd0b191e05146b7461f80b2015c02a8c991a1a05146bb43c1867219aa19ac05b00ae129c2704333817a02ac77285a509390896335833900ae34bc7278ca5017202ac11281eb1b2a051402c8ddb017637a43ec422580b6390c02c8ddb00ae34bc7278333194a19ac05d804b066a37a43e7882d025a04ac6d6867b0cce187c2d283f91c1a2104719829701a608941e183c1005e3ca26d6c05b1c860ccc6d68ee5106a0efc4204de9847e39543568e0c9b5f22044888223107d2d2e3ec8b4b0fbd32ee28a8f40994b015465f433380b2376c02b805b09c620e43358333194a199c33d80bb015608fc7488e0c994b015c02d84e306fa20e4444c23f1c190cce333867b00ae016c271866b00aa32ec444861b1fe6169447d8ca5107223d41638223115a0ccc43e4dad817a02ac24e8e4e9b4f3bc46d2c0bd0156177424e4d9b985a088c6c1c83f038220ca625c23b194d30b644081c110e530a646687e50382229a5bac05b00b217e42ce4b4b84461fc259cc42f0ced187e05d80ab0c3d1bb63768c889253143433b49218fb220e4094882c91fb08fc11e8dae914321dc11188ce913f016402b82f30655225611e8cbc9117247480d4889817a02ac44a46f9852e1be2002c005045121a60cd8ef690633bd41ba471f8c92193410443ad889610441d6871f0e611e1e75783da8eab11b41ed47298ace1752376cd83047e35e236fcf11046517ae258852d8742193a0a6c14d02750b0e28584150a59037606e8070857b014c2be808b80fe16e40fa808b0df208a43c386df05861c3c2f5408b8116094437687290e1e1a8c16485ea81170afc15e808b0bd50e4e2e28664867f194432a863707261f1c29282b3067e1d54288832510d22e3c450889f16122d6c5ba860706d620c406248698726195432887c7067e14943aa8511064a0d8c59782b311160d9c4448b4b0c0e031458b8637106312442aa81b506ea12fc39f87148eab0d6c1ab8b088c7315448388e66867f0cfc1c987c70566149432886550eaa21a4418836b0c72248448f8c4b0c0623f459c8a1e91fb194431c875511fa30e231cc3930caa19443e3886910620dac3aa833f0c7218cc3008c3d12523e7451149298f8e0acc3038601124e24a42928b398a26170c59c855490d30cfc1c987c705661494328865510d22d2c44588890c0e144461481a50aa530a6288836d018a30860f084910aa921a6288886891fb18e43198f9c90d30e4c3e3852511ca18e4319909d11fa3a5c43448fd872614943e382b306d623f25bdc0ed0aa52ce606285c301c6064c572c0fb02f123f62a8849120e203123aac33f07261f1c29285071eb612bc3aa904090632d2c3008b4e8eab3f9c23487c70566149485984df20e2170c7f743258a4a1f1c85988310aa23c9419284a709ba13242c78e86872719443298655167230a41c98c210a4219ec1b185e30c022dec61685070c7218cc31a86730f761c343bd83430b76057c2058500872719443298c290caa2ce431c863706d20dac1b18b7b0726146c29488fd11f603143aa8b7a872723f447d867b0bc6181c30083930189283e2e18c56872730b431c86330c6a427457285e107251d5650783430e171c2c3ab84ea8e131e043aa4393892230b42738a0f0e122b9404c83931d41283e0af81631db2283a6b5c059046a007c0624d578f561d9c2b94d518cde0bb40b18ee09a9b17e433d4d43894e193a69fc4051f16102267ac03900e5318e1d48c598abe15ca62bc5130aa924960d29062923b0ea481548a58f1e185a441c41d0889213e2f0809f0519210e04380851f55174e005866b0ba520f63b786e50485174e41386a90b5602d400f8233104e1aa400585d31116212c43889208ba7209c354800b010e0204042884f107a210c2ed85d3051a0a3c2e8855b056a082c2f18613108f223c2ba4843908602dc05a88470c161794712483d9106209c354800b016e02d40438085107a37a470c865f0f561d9c452860b123a16e471248a5810e020404285db0ba60a3c2ad820b0ae920f605a801f0466209c354800b016e21c441e88a50c1520f605a801f046621c441e8e24914b20f404080850bb60a3414782b50416184c826888f8ed2))) (q (q (ReplayFast.packedGroup 6 0x55c1bf87e30d32188472246998bc23e2c3fb44cd87c6366c26640a788b2012c0cf84cf0fa20006069823f052e1a84053869100020192266c51b20e2016402b8ec91c1e37742668d308d2f0ba402d81c7011e146c838805900ae385468d8dcd1bf613362678427847e20e2174c1c7011e146c83880bb00b6015c02a800d0032328c6598c79099e19dc2f085d9086e21841338c75043a237a0e3c08f00aa071c65583bf07c602f4055805b1c42189c24e8e15077e146c838805700aa0f9c68d8e13099e10c4746815d05d21fa21dfc05b1d4238541f48e1a838f071c04743bd87ce38d20e3c51b07c6016c33b81c70aa636941be84d10c4639140e482e58a3641c402b8055190e32e463c853f099e23ca0e4c3e91ca1071e33b80bb017202ac0ab838303d6154431285e105c9023e05d83bf077a023c1f48511038e072470d85591f6a3a4a0e4c3e70a223eec05d80ab1c6a189c7f441c7877a023c1df81c707ce02ec02c80570096006433b84311c66347c6e88ff50a9a109406982971b1638b40cb85e10bb210dc229826719ce1a6c6f541c787ce0fa41f1805900ae012c6eb8e2f1c3634ac70585590cee0c2c069823f02ae13346dc8335005a178421d8ced04ee314c36d408f877e0ef40478fab00b60f8c05d8057009638546918e3f07d603547148511061615646db8157005a133433b85dd1d260cd4702908b0bc210ec14b8e3b19d6112c649408f80b639141de805700b6348c1df8ca50a9a363c0a280d100b2374c70a808f038e1a6437b41c780ae016c691854d1b1e065c0a280d100b2374c05d80b90156012c34886970da2071c0e4817b06de1ab470282970cf23fc47238d5d200e05f471d842719d53fa674b82e28d3700ac34d45498a923eee21886769f170b043ee4ef790920b044194e43925a0b0445e4ca580b6390a37bc30b1b6d0ef61df805b00aa1bdc1de8cb2992709dc6298684877b3a8402a83e30176016402b804b18f2326465c83e5195e14441858c8f03e215640ab84cd0cee17747498335194610ec2f080db052e08ec63a803104ee0ef4629c7dd024e218237bc05518a632aa369c6d30ded322e2ef867698a70efc6528c5319151b6e14b81f104ee0ef63428091077a1a7c36d822899170c2c247854d0a9202ec055805b00ae01540258019196631e46438c8f195e065c01a8677084a17842ec8437196e0b8c1338c7508a6328c64580cb11be1a1237cc23b0df1322e02c8055052e0a546494c5388620efc7458ca491bf09cc13b8c8a8d3709cc34244d1817602ac17344cd803600341dc43bf9f76023c112891900b6016446f84cd07d23bdc1df8911066a23cc329865f0f561ec43b386890d36167c2f185f90c22245a266c8df1f76023c112891900ae015463c8c531f1613141df8911066a23cc26684d10cbe016c02c87ab0ece1a6c2cf864f0c020bac48a855f0db90efe1df833511e53e2e28a8f8a91bf023c02a88df1fd23fe41d48cae9ff3023c112891911be0e94332902b0f553fa60478fbb07c6006c00683b91def0f9c1f483e3017a02ac02c8e351c5e374424e86271dee3fd27f3c0b90156016c0ab81e503d605ec0c6836f0f7e33aa7ddc08f1f56016c02a8cb31c2a3a1e1858e871b6d3eae02d80591ba53bde11f883e9d0f08f441f407982fa01e234dc3a50ab615ca047c53d011e1a6c743869b1d4301546554e8780aa0c2c647408f8d36023c7434c9b8c921382625cc4b1935249e00b800d1d020472047c0bd01560f8c34d8ef7093a189c49382251d42016402a8c99194608ec0474f9d904a06fc45e4f8b817a02e402a84c9094e12a429d8cbe9d430f8c28a8ea09def249c02a8cb89b3702f40558d9a8daf01ec36b4d9b9f3e127234dc9271b361a6a59cc55d0ae51a6e34d892707c6089405e80ab00b22ce424e8dd7061636e411e884c8f7301646eb8297047a015c69580b90156050c0a28d9303ca07ac0bd818d06de1ee46764b3996721a6c493822500b20c2c4268ef7047a09046eb86271b8d3bde6d08db9047e189c6d84b3996723b2602d8e4496730f9c71a83e3124e2ce47284ea19b4a19da59ccda51671366e76486648d37249c1f1805b1c2a386c1f38da51672384a34ac33511fd0ba668d81451b0d023e42682e9106d01e603c802b011e1a7c34d86950d621a840328221025d249e6cd80bd01723bdc750853b08ea0fac28582250cee1774493892d0abe355c3324f43883a17326cdcef707d6366c1f1805b00360034714833507713bde6cd8ee180aa016c6594e918bc2027c2234d9b9d2208946cd83e30b653a661bf81ea9d230fa4743c0551981366e1f283e900aa366c6574411871e10426d6c0b9002e3a040b94d9b803600341f183b90bba02f405c8ea1066a14ec429c5090ced1e7634980668013196c25088530979000e00480030f39249e2ee85d9124d30b6108904e91430b641c2412582320792090c12502423ca2112c3c10449151611e823f1b5a0e0c6d84225985a40bc1128473017602e4055805b00aa07ac2a287d9106a360c20385a71b2a0b9c4248d810c1e19e46cc45459c4a02e481780ab03d61514616866b0cce366c3f2861f061622826cdc0bb0156015c2d385a505ce366c30f823f1a2e05146c04d9b815602ec17380590fc62d2c74387f68a8b30b481780bb017202ac02c80551932) (ReplayFast.packedGroup 6 0x1d3c2755179894a14747695177874a1bda8bac2c10c251e363b8878ca2e70b0415f8a66a2e3146c33d516f894613aa619c66f0cda30ca767c52f1d9d3036337866d18192cae32a8651165545b615f8278811f023c25e516b9e4a137a8b4c2bb06e5459e61b84a3182d42c60408087015202dc85847e580f21f928b2ce511b2e14fc72a51638106007c89f511d88ce44728b0c5650bca16f28afd157005245760b5913ea2b702c429d51598a3a30c28abc301060600a28aac1eb0325454e06180b105c54546337866d187d2266337866d167d11163da889881c71114071849c9667194c32a8b329e7f013c79f514f830a3b0a8a6c4a70991452e23683d8a24719bc89151498e260dea5a4c6510caa2d2280cd0190cbd1d2e3a9874b1da5451e3a58752a28b00fc05051438ad6193a8a0c03f22770384050511f8c9244ea17dc2fb223e03ec1a7513f869e0aac133513d8bba3eda89dc22f0b3d41e61d29078a2732b748698a7ea26f129456c50158bbe4052343c6870cbd44d631488dd0c5d41ee83d8c58a267082c73950e9a1d23162898c4a1225f0ea48748c62a25b128c895c4a1184544a61d484bca24f1da438a512584920d3a891c4a3215544861088e72a23f0bec1a7836102e54476234867aa237128434051198aba194473951178e363d5288ac0bf03c5444e24785548cd31684334414b8e8a1b040a551118916168c314452d873e14b2887c15f09fd443607782dea217127c25f5109837e3ad2883c2b50515441611d837283031b3438d81bf069e057c0c0837701120ad414646db8db61302881c66d2203157c87fceab0ae9438e05780b121c543f628e8854a1f706fc49b5017a02e150a87cc76918b106860d08552a1ef01e446c48a780f2229a468c07911a143d63298660a1e70a8413650afa15e1992878c48d018943be25880288d9f1b3c32f50ed87421082875c4730c2143a625e90e78e861db2872c74f02c64022871c26d004e108286cc64909b94356076849c9fb33f6425f50d18bd61082864c55d21a9428e0298684a13b03bc1735091858e2722845c1bf1449421e751864ea0cb00a4181904f8966193a39ac0db0e69409e8438caa9f4f3e9c0ae501b803202ec1364f859f0a0dda763cec70cc9406676385468cc7198c825500787523b127fcc59f0b3216941ec4ff5891215422e2c5c51cbd3fc60df86d09fd70b1c8194fe985420b9a7f3c079101922fe03c88be9f5706fc0bf4f8b83fe0aa41364f8187e6167c2d54f5f837e2f4a3dcc66d0abe409a15ec29505790eb61c583ac8cfb035433e445588e61152048c5db0f7100c60188090884f014421343bd877a3912441c50b11053b860e990469dbf128476f4e918a323a4276bc2a71ebd05360d1814c98e7034c6394ecf8a1a406244ec1011fd50376338889c806f00dc06e4ec98b8e3b5a73ac2a91ce9000e2be80029d4311bc15680c49d33076462b4e9383ee08ca743c7690ae938ee15182389c671d9c3704e2b83ee08da6ebc6171b7341b43324db786fe3e022e4c3830fa1001623482ad0b92182a001c003000936b6257852f09b9369e29790409b4b03bc075855688ab0fa422a4d9b81ce0b9a0e4ccc10392391226dc4db0655223e44786129aaf07e410e4d1f895213fa676c1ad207d33ae2b58028994b0e447d04c938b121d52629c1ff1d9d249e08484fb02f123ce0808f3491bf17642b6841b0b99237616f85df05cd1f4607581e303d60b7c17387bd8a26322a3dcc25d05151ebe03d80f303363ca237cc6510aba355c32f46f7894612f236dc73d0db31d6c2a346d583e21be2114c6d904511b4683285468d4310d47cf469b8972193a34cc75f0a8d1a5e29284e28d171d7c38c467f80ae346a311c6b10261023613b808d0d3e1b54848408d84ee0232266c2c106f5115671583eb1c8110ce33b862305c5109e03e81f50cfd0efe3d8865e85d318042cf409184ee0242172c7b10cc9071e1268e5a811f1a2c332407980f20b940e3805b00aa32ac70a842f07ce384a03cc1c70a22071c33a83e305ca369c6d68423086a146428a842f08e6023c28d907100ae0154213892702860cec19b807905d2133c63c83e71a3d0ba647988dd102623fc456891b037e151a03cc05b00b2015c02a804b1966348c6e98d8f19d638ec6ae819f01a21154079807885cb071c047851b00b60efc174842705ca3b847d58e3f1b1e14fc74342e58a360ba4213851b20e2016402b82e507d2375c695830b099e36e411e8838884f02e4055818f02ae0792174c017001a155c289850f02ae04720e3c08f0a36071c17483bf084e3b842a880b901560b940ab8e98884f0efc213805b1f56146c02b8e3f1c0a348c227823f052e0c2c6db85511fce363c29f87d30f5d109e1df851b20e2016402b83e91bae34ac705830b014e36e42a887b885d3071c047805700960ba434b84cd0d320f9c34d84271a2e347c069823f08620c2c7468d0b1a0200b421981990db63322213c08f0d32071c17483e70d36133c28d90711f76109c7fa469b80b23eec6e8469980b601646e9805b00ae348c0e382e900b61a647dd8ff68d33023c0cf81c705d213341f180bd0176016c0258019052e1a640a28d8f1d1a10c47228e290f7a10947f68ceb1c76176422a82671ff609cc6f7469985d2023c0e38697099a146c02d85530cee)) (q (ReplayFast.packedGroup 6 0x466c1b940058b7e211c0028e810bba1a643c1888b1352464c251912f15aa263c547d11714ed222e337866d18791f0e8918e8507520aec53b47839d02177417087830cde19b45478aeb057e319a3c1c0051d0217741b18783108e0b8434c86670b5a0d9417a816b02ce04e404190730f8611d448e875b0a82301c8b847c38a3246ec2518ad3154e256451781c1058e345c8748d8102520e940c381eb01da2b2c3cbd1af087d1a664238e810bba303434c899b15c2445c5414699800a211c60686990cf6146c44584750f851a660028847181a178c44584750c2a18444ad879703821a62445c9871592445c5374847800a3a042ee8847111626045e78a6917420ea448e806308ea46f2445c0051d02177417a884706ca0d8c3c1816b02ce04e40af8083157e2b0433385ad180e19ec28d8c5308ea222a629cb9b14c245bc2af82111d0e1d4a603c5190cf2473c2c485830c0e138c32784b9093e006c1cb80c5012e468c239843e957f2e8c55f8bbe95832b0455e8abf894644ba423cb97175e2afc5d684750abe298c8c88211108e185a3c1c0051d02177417a91ab227e0d3c761810d004e314c10282071d623cd433385ad0f0619e453ecc9309c51e0e33d877f89ae167a35ec7a50abe433a2dfc119000a3b3c333851902da105474085dd06c60bd4603913f069e0d9c2d68019004e09246298205040e418c7fc849f012e178c33c81930a0206d420585bf0efe1e0c35e873f0e3612fc1ba91de932746cc5d44005800a3a042ee836305ea04441b29163180e3b9c0b5816702720b8408c8a7d0cce16941e691af0c1619ec28d822521e203144c9809707f606140784a7da3a6057c2ee8a7d0cce19ac2d2890108fa470c1d2830b1ee2448c4d38aeb151e445c1088c5e9ee32edc5de851d201d3b9e603836502220bd474085dd0a3244fc1a78ec306ce00640118027040a3ac408c8f5d093e12e433385a5079a182c83191bf0cf6025c1d2851b032606d484b8a7d981a29f2603c11105ea3a042ee851906c605b47678415227e0d3c7618367003208148318eb102323d7424f8097032606d460384bf0e8a1c6c36083751dcd2be61638af89dcf2edc58a8ee71301301e1708c072372306c56f8b2d13322a0416382110252342275cc5650cb2179453dc2230afd26567ac87572339264e0b380830a3243c48ed9076920314ec48044158a66105428046f18e261bc413c47098ece316225dd14709a900161b1800502ce04440b5813902da057c25d836505ea458c3368e810bba264c7d486670b4a46bc1e689950c1619ec28d822521e2031438483a507e2316475c8765093e45ea4c9c00502ce05b40af84bb06ca0bd48b181110cda3a042ee8f71076a0e94088866d06c626548d989931eb243e43a9499393262b6488b8a7a9ee33dc433d853b08fa11ac23391c49ee3178c8e78f71239a4744878851d044900161b282f522c63a0489f834f1d860d9c00c82051d6204647ae91d9235643c400291d723b900162ee85190009477e5d38b0f1dce25f28eec5190a6613d406291db812e10fa8ecc2f5069e44fc013801906ce3b3c1e691bf23af0e948eac66d1d5631621e6c537079a138a8e9d1cf0cf6471e233853aa3873dc433d853b08d647128d7cebb21a214dc27147098a323dc421f867b012e146c29b8225018912ee1b184bb02ce04440b5813902da0d9417a91630cda3a042ee91c3238e19ec2f18709239e47448d78f70a3a311cc8788909115e185443251cf88d214b421050f188fa43c2384c5e30abe057c336900f0a3a4734384840b1ee20e9425190e88e13402438485baa39b11cc23e848d018a23ec430861511593dc628c843f012e471402d8f70a01f128c80784eaa397087475491c9804e12e28e3ce810bba0bd4088916306ca12ec0b6816706c605ac09c91c30a7611f42358467238a46be1d291aea38b146421f8f830801470e33385a5238a199c28c851b0a6e089486880c5012e123421f83a507e2138424f90e889770d9417a91631d02177428c913f069e0d9c00c82050976001424f85190a3614cc27a80c5012e12340c9843f036a0e9484bd0970979001633d85011e1a001225dc2f5227e0d3c102849f1d863ac47ae802700320d9c25d836522c63a042ee91ab0cce16948e191c58cf6138c1e6860aa387146428d8537018a46fc04b83a5032612f40da90978e7a425a8e0c4bb05ea46ac89f834f06ce19ac00c802721d20e948df80b108fa0f347ca8400a37f14642109063012e123421f51bd8e5a0fb28ddcacd14e6445c4c451b982322eb28dbc65b1cf546d628e8542a3672c3c4be8ba7236312943a551af89821d043b58c58a35744fc1a7802323551d2e28e874b1eb146b61ce8252a357009c25c8204a353439c2bc51a7857e46961118dc694fb2eb456f8999222e2a024cacadb175229f488b8994a34712fc3a0873d0d121d6c30891970a8145fe17a833922fd468615886dea33f412c618519d8cda1f028cdc6890e2d4666250808ea32f178c8b84b11a16e2c428cac2c71bad464e57c8bcf136e445c54f519185820afc531518f8222258a8c6c3cb0b2d462e1609032a31319bc856518780f223528c2d06d0c2d2bb6885864e8c2b0b0430a49a995da2a444d48bbf222f070488b8672a307128c85751818962193a8bfcec3061945f61608792a2f7) (ReplayFast.packedGroup 6 0x14941b383650f8e178c1ab836303ae17fc7d78ecf000a14941b181d722a20d9c8b1836506ae1f1c2f18b3d09462bac0c28c5708e63b9c45e886d0c2a24b259ecb3d178241cc57745ff95c623b45d885ff1dce307c62b82c1036a3d9c30941d78a2619ac770855303ae36da7b8d17b0f753dbe28986769c873c848264de986ca3b9c0c28c56921341345e645ff8a2617fc33d4905894644da432c65b1edd0026004886482cf00140b38ee70ad6457c482852921da011c0c349058cf6315c30385c280130d5c00444bb894612946044009800a3ebc3378e591586458c8d58f35120a002445e886d1c863a12004c00522c62b0c72c91ab1e6a0d941b181170c9e059c0af8faf0cde3b9c1d0915f030a044462b851b0a5243b40c384bb074a24245718ab315ce00244b144bb983e2d4c4dd84bb18610e861cb83a1030d2426327856b20e62f447f58bcc920b193c0028faf1ee2006400d805500b615c44828079230e216483988a6920b12246f4486586ae39647d78fd9120a219445789090cda41ca7f5c5e513513f6672c91ab1ee3059c8b1800506ca3b9c28981850ab13cd60b384b900360e5c1cf8365030f144c773843f030e025c62b852901893b9e248847f0189396600291630a2605b489f836706ca006476c8415018938ce16a83849a13193c675c56919d52eee8a1802895d30afc68b4aad8caa2ab255fc02704392ab62af912092b70b942ba4005823200123cbc5a30f2d1f0e088895a8607446c3b2409b89624162002c35701361f0c002836315590016002809b0f860c0c7678ae9216e2afa3e1cabf000a0c0c04d87c29623112c79447c386c63b3c6198b111f5e1f0a588cecf16222eea55fc09b000a0c0c7678c3306c641d4594400581360c0c767800506ae2f1c57a8c3320e63ebc624409b8606026c55f4c5f8bf235343158f6d0c51026e1ab809a95e319943d986bf028d026e578809a986b082c3a542e58ed60b92575c2f5069e09245754af1922618f4857409b800a026c5788faf15f92bc6002809b231e026c0028363158e050c0e08a3d0c1a0bd416382e1067a0c348a78d7c813700147679151186a026c881821120e63ebc551409b9d9e45445e08af1013626a63b087bb22061e3c3bd861304e22b0204dc4a3225e2e9445e82f51586458c2f185e5179a0f445368211057e431c3b2876f0ece1d3c372878f0486185c10f84730b3e19242b585690a3226a4014815f01360edc62f9008986b2f4474282bb15412cf67d78c4095e33ebc5e94abf86ae2afc181836315e12c3e108874b8e961992578cecf181a2bc483a8aa895e33b3c6068af1161e3a1415d8a4295e33b3c6069074957f0c0c0028ecf181a0d5c5d887610e2604441ba81c113390c0e1ab830293271264317474b9ce2431a181cfaf157e1d2c4c9830306c62ccc6198f4b20ea2cf24d1c6530cc50c0e3a58111000a0d8c4d88303168e0b845784993800a1d2c60b8c050ca6304c2af8add224229fa3a5cfaf0222264c55f800506c63b9c3a58995988a22643ac474b82be342461a91511c661d2c4dc899513451d2e25181c10e9630c45708ae69c6726ac5778c4103822b82684cb51167626545a04c458caa266a61acbc1130a2ee428e84bb8946196c25d499b8cbe1eac39e84bf0c7a244a4c9c11106c62afc60680051a12057c4c98c35133631140e085c49a130d8c17a80051d860cf47584c45965e2c3c8398aa8933725f44ad9073133530d65718bb120e6307a578caf5184e2f1c62481291ee12afe002816d06c60bd47618eb1151b044419e44bb825212ea44ec4a5097712ec275416b8ede1b9472c400586ae3ebc0b5800517860d8c5788c45113a30cc839489d97862bc462282c1168604444d682f502da2afc7618c25060604a41708a95042234223cbc3d10b3905ae17a916302d60f0408c85191f6a38cc002836306ca2a3461a886715ba128c89791d5159e0e9433591c102ce22740c490f10f2d30d63368c35220608448398a66986b440c1088a96911f0b1c44790c6951b2eec5748c3505822bcc863821115192bce3b7871b06e505ae1ab816a9587008c8ae416b8a3204640b547c39d0a41cc15d8a9682d738cc79a816705ea474c088836502d600147da87c30c9e3f645798ac315b93f6633385ad0ad215ac2c1867b0a76045c7574af3800a38cc79a816706ca0bd408891d315e63ed4088816706ca19b43d2876b1fd6245c54b8fd9042241e27f5c66d0f4a1dac088816706ca020c8c5847323860e9462c4af39162475c7ec4ac395d2128c4338fd9074a43a23e1cfb51c663cd40b382f523a604441b2816b0cda001425c801b072a3f640c4843f08e61f0c5618a371fd62bca3e1d00f20a61a643e18c34a0a72f148b99032a01f2eac34c8c149fb3020c87891c29e6b046479a4f718582345a79ace331dcf0bd48d54abf895e05b455f4e3382da45fc08c8e329d0f0b1c68b4e338cda00143b087131c6619b43d1873f02da0bd488589a89c672b745d58373057629fa004c12900110c0e829813d00460c0c89f4c5f881610fa629c3a9215519a61988668987b01147bc4c07858e184a575cfd915812b863b0871309992b062af85bc9117222c8634abf85ea26a684c913e91171bd43b7400586ae044400248479ece185a002c11900091e0e8638e33048d1a661608e5d0b7f)))) (q (q (q (ReplayFast.packedGroup 6 0x178c328865f0f621a242be8c07116115f607a89110ca2197c3d887770bc60d6c6d7857f0c763d3a07ad03b0afa03d448886510cbe1ea437d835b110236bc18a82ed06ae225a110c5db116903d648b805900b615f43e980550096167c1ad855b0c96159c44089150caa0d5c336865f1ce641ec44b901b0f561ec43d4820b04260bb434486fb061a0c5436e90bb06fe0df411d8221047a32741c680f51906375c3098427032e03647df457d80b2016c2be859d122e01e446685a512323d1472e8880a07724648b882248afb245c4588911015602ec17382c700b2371c163805b1c0a15f47084f45922e22c416380ab01760b9c32e8059061e3d1448a903b1b5e16ac6e4503b80b601647fac5670b3d3d1632a88b100f223348ca84731d1f016c02a907b074a100272ec6650f6a0d6c38d8f49116136a66a0835b1161350633282c720dd30362ca8dc2969f14447fa4b3f8bae36a2411c09f181910562888822819b142c20a4031819a00c2441c5d911052266283910a910f142481d414d81f20532192c50f064921a60139080811b03240464121809e04823ccc66d1a81056e03f815a8d4f013c3534441832a21a221fc1af1d1d0b5e2208675087d019e1f5802f00cd0b4616b82d1018905d60ba8f44890f06ec7744175891e2d3c8aa8b1502ea1e6438d8473090e0dd434c81bb156227642f08f6e82eb455458a906d090e123c5a7849108fe14442398899110e221433586670aa63fcc290852b1cba2cfc062906315620d944278b0702ea27640dd81631a754556248847f110e22148a3506da0da123c248847f0a2211cc4438885228e2d4459b8e650f621a248aa8b14a0db144444c90b29e9b18448368e649b73461432f44879132121c2888552890f121c58a8db9169e3d142398699156217847454db9891e3d12243cf4d1e8a22644438885090e36e43e3835f06ba118c06280ef070936e63358b51166e194c2438357217a2c1a243c96b0cd62d447a28899110a2c546dc848709361254710861b0c4e1f1c332867b0f6a292c295871b22d23e9c8318ab11e7600dc1444db98cd62d446dc8b151e8a11cc5a7915f0c2d45565a78e5d1d2e2ac27a2c8991cfb14442ac4b49894a07443298e7c91cb0694159855101da3d1244cc8991692276244cc8990cf60acc8aa8887110a23942e1515f858e292a5a4c899034a19ec1598b4922aa221c442915f12d6077447280c4a2bf05ec0a1915f03c5453e1638e849133148444c8529036a221c442914ea2bf03b42a851278576434c8938370a29f453c8aec1e1228d1f5633887608bfb17f43ea5155a2aa2d261bf8b48a2ab141c44c81b5229f3ad458a4b4986ae2c1c3388885110e07848a385290cf6181c5a44ee9894612fc7748f02969319ac5a88b490cc1451e1af835d018944de231867aa25f06fc2a1512b85220a3c168826c807b00f403951258b9e39d42cf50cfa19e0b8a66ec0830102337279cc083010e140a1dec3bd198104de09b8c9a992b325482746a39e721a8a891cdbd198208f46ee511b851e0a44169826ca22f07dc783505985e6416213cc24d04f1442e28f90409b5317c42e74ce1810602141a74cdd815202cc8aa4cd799ae378c67082751b61335e66b827104ee337266bccd704e636a287cc0a9016a0b7a876c4af0c9d06a606181a8a19f0a8415385cea1330a841324f2786163882704c0bf1e4d06a605882de820306a408081389bb706ac0bc4889997e22246ed4dd59baa32dc11f8e08a12f29fc1118c10a0f30b64148505385b20a2c80fc2ab04d9403e19581af02753f666558dfb047e37327e6cf071f630abc11a4f6788d60f6a003cd971982383c69880071bb93cd6179864e9b3b12ec8958c0e991b05a427f477b8ef616f262bc3911cb123f662b8c8d11fa3672082c32b020a193a770c10d0051396617b82f90051325617e8e5898af325462b4e5985fe00a26f4c0791069370e158823481170a7c045400180a2000264ac241047632526dbccad1bfa08fc6e74443813e110a62bcdc311fa32825bcc4a116f103f607e80ff0c9d314e05880c103d5303628c8fec8207040c2704bb3896e13fa59ec3531f612cbe1d491d4965b128c7b84b2b89c23f3426e4adb97322c34094897a95b32c544c08129176d2b0e2d98e20955301e442c45c184921702546c4310ab1170620585c0932b15442ac85290b8524161c883dc90bb121c24d90768b77157c2dd4009823200223e1c495080d00261ab80088d7f04a468d400985ea00220b3c36120ed00267d780091cb2059c1b189948c732a3418644d58cda41d20c3c4a309422eca0b3cc0d02ce0d8c83a8b2c82cf0d8c0b3818687430e9437c418786c60d9c002916315b6217455486551cbe1f0c83d87ab0f521ecc1d2877d0e8e1afc1d087c706ca178c8e78ac1030e44921d0caa910ba0d9c289890515b204a426a81470a3606d46f486390325059e6068005074226a42f187c702cd0e8683a8b2e82cf00148b18ac323563cd41b2864f06ce30344d485e30cf614a48768b3d0742061c0b383a5165641ea59ed0731155002617a800895d714946a646398a2619dc21b8c5683af14940eb45ff8a42407a004c5ff001118560ec85130ab117fe8b180050a2614943e38ecf06ce0d8c1b285e306ae18e40eb91510bfe185461f8c010946314a30ac00522c6) (ReplayFast.packedGroup 6 0x354033829f08a21a4438e85ee89e714147f784e484030abc78b823304020c32044c0890cd626c21dfc2af0dbd08a61cf84f50841022637287ef01ea02244d685670c02173c7fe822912d20bcc327839f1fae01140fc838d81fa00a2114c6e5011226b43008ffd0cf619dc27989a5103603de3378760811317b40448969186a3f5a044cda312ba25d42af866d0b6a13a44d786e50af60efc3b58c590aea082c01a830d05ee03dc4bf8677225602240c8803f0ce624d47d686cd0306058c28489a481ef0bb432a865f0f561ea43da87050dba1bec38d8e5b20160e343f68373052a07d407b82c704510efe32a83be8bdb157c2f6876719da15d26d1cda3220533b61058eb092b7400467684fc8dcb17644d691d70dca26c42f0895d0bb226b42af8da312b51b962f0895d0bb226b427489af0cce19ac2d2894d1316084415f90c70ede1d9c372878f048e45bc1f58dff06720b828b7c4e90c2e26ba831c5890cf53c46327859f1e22418a8b1c5e30c2144ce3008596a0c70abc191823289d31fbc07a84e90bba317a274d063074a13a432485a313160ea43808996a0c713a42b389ad18b21dac3d88ee50cca26c26d1c211129913a62748ee5136113a62ee85f91b46257407a87ef18be168c4a68b0f135a457c20588b10422353428d906312d207fc32a859f0cbe39cc75387ab0c8214bc3a884e91349418e45882ab22be03d43f78c5f0b46368c2fc8d4d06c6449413286a51d4d3ab61058eac9b4703d43f785df18be25342d089b10b4635340d985f91b4626b4336855f20c623dc3168493018a01d48a382af06d225a419e8655226623f2831c5df0bf23534230862d202a0ad4742897e9b47177c300915f1162353420b81b320c623dc7754d039ea23c5464ac2f70619324664a80289897180433d46d388de119c7fe42cb8c02166210bc2171896324210bc217047e08f46d942179b4609046e4419d833606540ce8d0283e7034c14a81f3005a09c412082cb0da6085a7b6cf6d0cf53b2e329851d1d950a0614082e08993143c02384c8967f159c59f4bb381f62eca7efc48f1fbd457e2f88ffc874710641d1400388b6000a8aac6592243088c3f6511788be0f7a347c68f1cb5442e6da8dfd0476373a5bdcb7b0aa132960168ca4a17708fc68650a79956051468d4897912e323a840cd17028a328a837cf11046941b61028264a07708147684cf98cf2167a63ecc7d028a33e2652c24100c90fbe1f78ca4871f0e3c22983c6a0170bb41a142a9835a05c20d8c1b1027d07fe0ff82a904653f36749803b015e3caa7dfc0e705460b9a232c0e503d5109e232839904a508a621382289ed7177c1454f69883a400227fc5070a4213fa7acc1511e893d3e15882389e8b06bc09f4e5d856a185a718c5091b4d389609a815c9baf17e42cb4daf889611e26d4c10b00512b0619782f3222e2b026cad0a70c6a18cc87f414b8296130268fc64d09bd327625984e0980f0cb47eb44778abe1dac3c084770ae92b061978fcc8da319c40de86d0923f17742f082e09233036c7b446a589ae0812026c04d0d49245e788823690570214040828910552456074805503663daa488c085055203121e2c453071e0f12466c26904ca081c2e648b58be618aa458c5f30b9d226e2848d1e912f0514685488183d60704433c05b00ae34042678d8e907f159c110481785ce23f23e9c1451b291e7602d805709c621f2349c6710cda226a2bec1631eb1100e05e80bb0bb6177c30542f199160012164c3a508e61002162c3e71c610ade02d8057095e14bc2724213a0921602090c69300d103d641f80f50242246403c8ee31199048616489110afa22c409082b50ca21a1a090c12106c6225c33882c912221944330412185922444328857d1162197432f87a90df622046d787ed112e1ec43bb807901ea15742c0857f08b6100c3d587b50e361b8c3be86c70ece177c3e9805900aa012c18a831305e20bbc090820b04260a2c14888fd01220924044833d122a402c08883730bd20e3c40b82c50f5e060a090c577048a090c1c4802f056e0b14090879c8fdb0bb418a457d81ea15f42f1840305b2177c16489110aba19442f989150fda1dcc2bf835b1b5d1fb63b3877d209a11de23b8ac08afb100c07a8079119a122c80a4477841609241454403859224442ae86512242219a164c0f500f22334106c5a316e903d616480f50cce246207ac477110201e446682c9122e03d42f1805b00aa195432f8c070f621a243098611058e11cc4588403066e0e943f6907d041a0ae223bc91701ea178c02c80571c4a0bcc48c847706550b262be80f50bc6245c03c88cd0b4a24641648da9110111de1968d4111610b2648b857d00f223342d2891901ea178c32a865f0f561ec43b386890c260b1c4588c07066e1fb410688b505730ad4105823b123d083648b80f50bc6195432f87b10d12184430982c900f215f42bd87d3089a08341c483c70e4a1ce423b420d85720b2432a865f0f521bec3d5876720fa15cc10682130476190c2b081210631301e48b80f50bc6197c3d886890c260ad43d587670afa016402a88fd041622d68638601122915f6488857d123203d405e80bb1c4a220432c8daf0c16178c055855d0afe1dcc3bc87670d1a413486983150416219c17582ed061a225c19c82e7012115f648b891101ea)) (q (ReplayFast.packedGroup 6 0x256419c8abd139e06ec6bb8a7d03cd150e8228543159d29f63338f5d0f8e417429284b114f9150e56a8e87145e050c67a836f05c219ac16383730e2e1a247ae86130c2e42042a14e8787823a1c82251d186623f5a743c143157a2b2c56a8eff154e3d140948a2f05c23a1a822d02f12b11a2e3458acf87822af2345c11906de1a2c08a89cf021e046c42d88591dfe19ac1838a2f0bba2b541708acf094e342462ac5ad0ccd2b3e4ac81bb058e0dec38d8aa715963d140948c550ce51a2e822868a8d8b058c0dd8f030d8a402a345c119139e2b3c4298acd0cd60ce43458abca39b130c33b489b8a36226a8e3c16320151a2e0df866f1d69150e2f1860f0cf60de43458542a38b19c47c24ef59dea0c52560cac11fad470e04d80288dbb19c417686dca3830b1c5174f698a5e12bc8104de59bca19247b4486d80b2015c02a886d109a1fe4108889718fd46fe0a28c748c8f157432b8646a37b162c7a751bb8a5246e6303867a98af016c62b506b88ae41aa8d9c39d07b1004e0098023023946be1578fb8a22b02bc88a51ab822e043467551a3808e3e92223c4470a16108416b519d866e0c328cdc1af232b0abc1b65193815e0db28c8c0a9016607a28b0c24d22c143be07f90ee97770bcc82c8bba9e8703ec0b94ddf873a0f726ecc1e71b0d36fe2ec8f429ae7009c132826b055a237a6b4c41d1f79320e2d08c5e98ff31fc6b48c83047a35ca6b4c2410476320263fcd6d18fe08fc6b440118046004410e4dbb807601ca662c5db04ba0a3a44ac5dd1cd514fe44a8d711b7e14fc6dd4895912a331411e8d790a7e377a662cc890a7e331244ac8951bb13d5e0dd85c48bef177c16c8630848b197c7ab82448beb17dc2fa518f8cb6198a8c3c5670b3e07fc8305185808a301a8bfc1bb1d693c1e0dd83928c6f18dc3198f3299c70cbc7eb4cdf85e60cbc78345bf8b7e184a66cc1b51d6907760ee855684e709cc6718cd904e2337a8bdc1ad238d45c60d68178a2df3d4c1f58cb28a87146c2928acf0382150a2f6c7890bda03127c6c0591f1944d60778e94a11b429c6c34de5883a3f2a221c5e108851bbe2f285650ddd36ce159908c9b573a04020427384e6379413a8db284e709dc1398daaa0d70e2c835513385ae178475d912b8a16111a82ac0af04653e360fb905a83e344ac74b40d585420352034c1f1005a01a26d7c07120aa36ba1f2c44d07ca3e327d9c3911f6544ae288849ca127176c14841998332424a88fc5930c9d44461f98fa085fb0bf488f9142994b0814136446d81a632921e4c4cf0791035613e82e2809b0354026425388da094a0a0c1af0281441e1ce83da9e4700548a547358c1e1cd2045c457011501a6791806888f7113c23d50e587ee163482a83daa0b70e5c82d50d7834a1f4281dc3fd00e93fe606a80688453119c1144fb387e2324a7c9c0c50bfa3f6c230862c9ea73d4c65783e91c5d3d4e1f283e719711a8e33686a29e030c346dac045023932361208dbc970737fc0bb47d78a1a3232351c66f0ce22e0a03bc077053a16e422b87d70d4536be00a83da8f1314a47ed473781921e22209cdaf0b721cdc3978412995b36d46e7823d195937fe0d5834e839f073c2ab4a67839e154a4e3cdff138e07040de89c2938f299c0dd89c69bff25344a181bf125d041e083817099630fa41f28cb09bc3039c03a4dd7837e3c0a6d1c2ed2189367e1268de09a8319246eb4ced849a318e160868e986b02040428fb2867f0cfc33048ef8cde337428b90ad11dd29ee24585dd0c5126962ee91108e53021c04287288ef7192c2cb46ef84f209343bd86ee933f020404290d692ff19c40df8f8492eb02d4059882706d925a605a80a92269257604280831f2524d62b39132911719b43b044fd804a12d4154d001055213f240dc27f054a0d3c0d580c48fdf14bc33d44e99d62011427447799d7e0e123a5c6a9104d1c7606a8d9e8457089c16741f183e208f411546e586261a343bc46e383b2154a36fcf531e091b4e29b8fda8bdb126c2dac1dd0ab115e62cc859f07a216ca282c5db0ace173a274c25d04c6087223bc65914f50e66780828a8487396c1b98249220d02260d9853a80cf019c30089ad0cda178c23b84e9135e2534044833912fe0b1c3c9406788ee019c27489af129a1b9433d824312ba084415f839906ae25fc8b490a50e250e664a6895d042225d41cc89ad111609e21ccc5671ffa1b4c89285cf073207fc81d84d71ff1090e27489af129a090c4bf82c709ea25d441f89ad0cda3a1227ac6711d09090e121847780ce25a404489b1067a397c3d583570faa25d2172c2b508ed040e0818b2a84870ce4044406781121fbc07a833105e626c4033899f0ca6197c3d58243132e043c08d811910d200a48a184a901ee2692121c9a3133d019e4a684e9135e0224196897f066226c43f780f50486265c03385e31a81090e1798d43021e046c675406784861b944a6806704222574044820b05ca26b4631898b07a21fbc07a84f50ad215ac28281370051141601f828f05220a841b1826c89eb0c7c2cf42e585e61fbc07a85670b9e09747fe90ed209e460412d8975081626940148671022e1eec87289348487022419882e51361019e4a6808906620cb44d8897f0e9613a44d782c70af60b942bc85750c6a197c3d886e30d12091c12186130c2e) (ReplayFast.packedGroup 6 0x162c788838d073e0b5a10fc03b1e5603a4903920907fd06761b18f8a82b7013c7018ce91c72363414c8457032e3fea065c2bb058e2bf2049c21520a501de8c08c9080a7013c03b84cf1c9e358c72b80531c1901de71f8d5d1c8e3814029c07b0e6900ce019814f03ee3ec402981f7240e024c019803b00aa1f1403b83f5079636a4040808705ad01de2cb8f790106021404080870e5209bc69a8ccb1a0a34a468a807719f5014e9038093019600cc035803b00aa0ac474987c50b2a0ffc1588f7900a60d6c84e405387fe118c029836b0189014e1378083010a02040438cfb1a4234646658d251a52345433c819d00a6114c14a8ffa819700cc0358093043e0fd40fb8fb10c1a00ec02a857b1a8217e47bc82af1e2e0d8c1b58f110bbe117408887c5208a40fc3158dab1a2a33ec69a8ccb1a0a3494694829d032a032c029815a843f024c019920703ee00ec02a83ff181a18bc84f83cb1ef236a480a8968812707dc0498fb0827712945d440939e2e04ec0fb803b00660cbc17981150f8a04447bc858b0b0e1694035879507fa082c10f805d00aa39f46968081050e0a0c8b58327096e141408482fb06b6024c68b8a9513de27c44fa865320fd2a5668890911445024e6888d1d1a0206fc6128c4701262a5268ecbbd16b2344c5d64d119a2234742dc8d269a5b00ec7bc85e103ee00cc78b80551a5a366e043810922d534b678b803b006608c47bc858b00d61e547fe835b06c6366c663cf8b05191a7e1ad8d9a896f193c122c4b704890c9e8778f76848b12d4014413b829e00ce0198fcd064e00ec79580af212a02a40fb805501f2470c09d4109873e4162049c653048900ce79880331f9a0bcc01d8f2b015e42540548055012603ec675409380763cac7e680ad015207dc3278109071a12d41b18178806700ec79580af212a03a490380330b1616541ff4033a4123f3401d8f2b015e42542bd80e9018e3e0c90383e300aa3de413782f300660e1c82c8869073e05ec66380931a5638f434f8725078e348a019c03b1e5602bc84a80e9018e02a47c18ebf1f2207dc1c685871a4234b468c8ccb1a0a33ec69a8d250066065422882992145482601d8f2b015e425405481f70b260f2c1c6520787f63c9a2cbc1f70b2e15a48b54df180fa01fc6f84e3d889a11442258e3ca40b2a8c51e82c114d904ee0a780f900da04ea872d09d018610427ffc66b1dca4534253811506623f4c56741a78ab2069c2a84d3d898a3a8a472c8e50aa5341e24d862c84a32e8c50181bf17ed07d60fa829b04a133f669e8d07032a33f269ec19b032e34f2375c25d0dd536be1fb90e50b1a009c6d780af04693a867ff80ce90c70204144886286970214750410783560d2c08340c98192000a901c0ad018212728f8c38503b636ca687d1f11d3d014602780511a1d480682a8070871b015401c838ca3ff12bc26f473588a21cd28fec64f01fe416a7b2c2f30c9e13147d2441181de12721e2c4111eca0f1280ec64d00b613827d5d01d1f5547ee8d9859e9deb3bd41ba47a187521e828fcc1bd1dd142fe0df81630d053cde41891548e07402c85f91548d071c0c805403180623cdc34151f78b46317a860c51b225d3c0e0a884de8d9306f478190c10d9147d63008ffca167149485991f3834a3e3a8f8cf67193543860b184a30e171c2c8054d679aa6183c6b3417d8192438203bc17d032a032c03b4585894e350c2c284e0a3cf129c8214b7b96f6078c2a9503b81d240ea87dcf0913093fbe1738288942f12bc2978da71fde137a4d7c1ab1f1d26b687d8bc3142e06ec4d64939935e260c0df89389ebf31247af8a26a33724c44f581c113f945ee2f987eea2df1934652431b8a6e0c6a8afc60120c141762b3905ca2373f148f343c988b20f2227ec41909f93f3e0d38fce9233114448c441188a6104283cc5e11de10ca6194919a9df30a0c77c505380763de27efc5dd1fbd0b2e2b382ca9ed70b647b548b18bae22c2488c05912213fae2ef9078984314446104f818bae457a264c4a7099121a601088689ea73e042d942ff8bbe414a082c2ff020926a62ef911a91e719b44d447af809e1eba21fc8f3087d3bee3368fea98bf2dd462f42bd88b60af2045c051011513e627c917a98eb011477d47bf9932323c63a87bf194538a67a9916f1c5147be2878550a3db32ac79d8e1aa1f743ec0de81c113e143ee87d89809d8f3b1c78451eb8a2a3a5a8f4c2b508e6185a178c50d05e1479e7418004a3cb0b1c7c24af182522bc2755ceab21a5478e2998fdaa3c308bc10451df85da1fea8eec0f90275414628990509ee3058c7b846e38a261b8a72ece5d0709476e2ae8476a1cf439c2b951138a22444a8b7d16f1c7d476625491d7808a3e628e9c5210cf545ae0898da8a0df14d433d47d7818a14cc7e145318a621f5a82ec6011ffa17542ed8e74a08b159c2b5826c910710744ad84b7023a011c01f88829d0f45ac2a94ad181d607aa567c4e101f22caa53ecdad0fde3ecc4434543a3a2150a42cc32b0d170abc83745438cce150c553866b067633d44ac8a2f0b422b44111868b15963d640948d0b18f234341208e3b1a2d1a2e2a1868b0cd60cec42c8faf0025216e157823890b3150c2d0866b06760c1c42d8859046e29f40868117005243bc1ce8b2a94fb19ac2a18aa7145e168456882230676))) (q (q (ReplayFast.packedGroup 6 0x21e20cec143017202ac143811903c5059e0ce8166850f015c02a908c82cf015c02a8166850b015c02a815c833b19ac87b815b036a01e444f85c510ed059e0ae908d0fc9056e453819d02b6059c2d5828482b7056c335419d833a0a160b3815b017602ac02c805510660b9c6db419d833a056c2d288bd113e21cc32a8e730abe087c45b427980b2015447e419d82ce056c05d80ab00b2015410588171065059e0b388b3041a229a0b3c16702b602ec05c8eb11fae0db20b3c20b22320674453415b914e056c45d8167033b3b8c45e41679066229c0ad88bb041a22cc78287ab0ece434c42b85df02ce3edc4554167914e056c45d820d116620cc78287ab0ece434c42b873d00b601542459079080245dc457415b9066059c05d860d01560b9c0ad805900aa22220b3c28502ce22f413c88ad033a14844578b49022a22aa142c167117a09e445686530cbe1eac19e83630faa22420cec16704f202f405c853b117a22b4329865f0f561cf4453903d033909e60b388bd02b6229c02d8055056e22bc838852501ea0cd445586650f561ecc39e875f0dee0b242a0416782b608940b388ad045314948384167914e3c34459805900ae0cc419d88731e1e1f8a0adc83302ce22cc2ae851b02b622f483888ad0cf6178c198833b10e61f8c094847704461b920b3c8a702b63c3445e415b8a36056c459821f116e20640b3421f80b601642b382e882cf20cc28d855f02ce016402b80550ca639cc865824104760ae42678c7682b7465c0ad419d915a412c455415b8a36056c0b3d0711159056e2bd815b0ca2197c3d886890f561cf428d819d02ce03d20cec60d017602f4305851b0a3a22bc81084a911563b141d290eb1d99056e28d805b00ae138c456805b00ae056a0b3c05b114e015c27188ad0ca2197c3d886890f561cf402a861108e610042a883a50a1e3b14455415b9c8e133c699413384823262097c6530caa21f202ec51d00b902960528cbd058a390206cc64b0c9a166c8d0877a81ab16cc2cd40cf855645ba052c455196232d2051ceb901271e34309407fa24242e47824053a06a16ea01dc6f504f100ce01d81f7006601c49008dbb00a602a402a82f3073a45aa029c1f7007600cc9008071015e4254029858b0b2200ec038805501520bcc25b8935239e47f401d807101d201f601b82d680bb12947b84053806636ec02981591c29014e01d803300e202bc84a80551b7602a40fb92010b2e161c7b2805300ba05648f64053806636ec01b805302b23392029c033007636ec03880af212a15ec02981591c25014e1f287230d3a3de413780ce806700ec0fb805507c6481c019821f028601ac04983fd1b5e014c14990951d2615ec2d185870b160c3c7bc8111061201fc193807d01020a1c14187a70212029405180d505f6381414a8dee81ab1c9c39286b30e723cb46b3847880fb015401d81f7043e024c6d780530526425474985870b1604441848033064e0f8c0a1806b07fa168c03f8f7904de0c3c2bd920700fa03547238e3719e23a8417d40d5853a0a6406c8f2d0d6e1cac17d8e0501aa37ba06ccd5301aa353a03fce53053a0a646f980d51c1501f610f80530526425474981f700aa366a029cf1703ee3ec404985a30452036410f81f70076024c7d881110b16161c2bd8f17061e0c8c1fe87c500fe146c6d78033033e050c90383e300aa04bc193805302661abc35b872f0e560f2403e8e3902b6389c8358dec81b307dc01d80931f623de42c585870b463c5c19182af00fe146c6d783fd043e01ac02a8ef901aa0a14097819d08e2059a03ec07d01b6036203ec44f033e013c1588d5f1aa634e46a5860f00fa11ea158c07b1e7d04be043864f073e0e3203fc09307fa087c0ac81f7025e3c5c03f815b1b8638720adc58b1ca501fe097815b012636bc10f81590f8a00cc01d81f700aa01fc6e18e2280ff0c3c0a1811f07c607dc2bd85870b1604441848d9b064e38f467e8e1101b6393403f804f0d561a9c39580f3071e357a0cec5cd198d056e049909f1e2a0a8c2d1869e825f024c6d7821f0f8a00cc903803b00aa0ac42d18587025e06740ad8f1504530d6c7df415b86120f8c0fb8f17022215ec0a1830f1b360c9c0ad822905f70e3c1f28e2c845308a46ad8d5907160bea193c083035612dc7a142fb88a2354c6a58d5b0c1e036c209422988a2013c03d819b01e61cd435380d981b235fa0cec1f70076024c10f8f790b0e178c02a81ff050a366c2e6819c82b71c9c39286b30e723cb448c8d52825f07dc01d809305620c2410f811102163de413785870b4615ec2f18daf07fa01ac0a187c50066481c1f18055025e021406a81ff050a3be41c6830f1b3617341c3908f1f160d84488844902b60f1c39386b31e5a35820adc15b1c4d04be2bd85e303ee14140978083096e2e0c0b9412f9c9e35840cd804f00f603cc17d8ded1c4e363432782291c72115c83587310e661ac4355812f01ae0c3c78a8e0285f7116c7178df30c9e0e2411483c71c921c8c397906a856307dc7d8409383ee3ec404985f914f5024e158835b05623efc10f81f7240e08c401d8f79021601ac02a836b1b360bec042808101263fb217dcceb005203141e58e68856300ec10f81f70216015411980b5056233ac8c68028843f00ec79580af212a03a40548f83240e07dc10f8daf0b0e) (ReplayFast.packedGroup 6 0x23e838851b1cda0892034c00100fe0cf41b187e10ce21d643fc404b8bca45d2016c079041a0a64034884900b6016402b88410096023c01680db107241c464d86791ea5036e14c806900f208344248841011e00b4239804b1cca1ec434486110bc60b1433690f4811f2134025c5a5106900b6106805b00b2015c016804b107241c464d8cf8809701e402d8055119e23d420083a500b6015c19a84e111c6127c047402d80f220d416482b900b6015420083a5005a087c422402d8ca6197c3d886890f561d9c106807f00f2016c02c805700aa1fc4276907d0ae6184c30885630ac2036c0168cb3193231e422681270da900b602d8057009600b47fc81210d22048c390878b1a450b2615c865d0bc60b16034829900b601642d58ff510890ae63298e8f1bd101a614c820d00fe01e402d805900ae015415c859d0bc6087c2cd8c9b058a0b2420387e511aa230c468865320fe34c46ee8cc1219604a4069806885930b1402d805700b20ae414c859b1936087c2ce85e300f2015423982c906460bec19388c311f2101430883a50e121e3a193c4731e990bee03f8079017202ac46a88fb05f6219c24481ea86470b2472a42fb836a01fc0ad87f7038206ec07a904710410b2602d805912420ae2162c05b00ae016415c859b1936199c2ce88ff059219e4333807f0ff202e4055805700aa34bc1628cbf03d61f4a164c66700fe1fe40ad80b901560b1444080f4858b199c02a805b00f223642448406857308344204299841a01fc03c815b00b6015414c8b750cce233c3f88923080e0a5423980f50382151c3ae891b0f5a238c732833511e90a6642085a31bd1083615c820d109a37a403f815b017202ac2d387d90aba0a644148e8303c61ff420a81bb044a146c838886710710a6642480bb01560b9c03f87d902b6016c02b80551dee0a6484088470e2611cc3b3890308010ae6106866710990a660ad805700aa0b0484084cc852b016c02a87c2841b3c143d9875f041a0a6414a42b18a3641c214cc3a100b601546f48849080211cc24a80f51b06151a14ac07f0fb1083603c88351e0a1eac3b3855d0ae60e94306865d0af6016c02a85ab080907b602c8055048208ec64c41858b56085a03fc001065e000403c807f030a0cec46c41e98f6a1c6c8b4418580f201fc0c2887702223f9c14a81e8830b045403f807911aa21dc0ad8143017602ac41a82e7058e01e446a88350caa197402d805900aa006c00683b90b6638047038dc9194e36e422682230e3901fe03f80a78616000203fc0bb030a02ac173807f014e016402a81ed0cba195432f87ab022a20dc4458217041a239a0f6c07f0002045419d88ec830b056c088807f022a2044053818511da195402c8055106e225407a81ed037e31fc15a86ce841b087c2d54167813e1784148407f8222059c0538e5f0f6a1c6c03f837302b501fe0b3807f014e056c106829501ea463c02d805705321a5c41c429980b6015c34b8c96841b1ff4163882082cf01fc053800102ce0cec10680bb0156016442682e723490836496815b058e21320b3c07f0002059c19d892282cf059c2d284d1125a21340ad82c718ce453a0b3c05b00aa101c2028473074a122400080f509820cec39e8f9d0db101fe0c2807f041a059c053407f814e01fc0b3c48b00b6015420083a502cd07a644a80f480ff01fc0c280a7028601e40ad805b00b2015424585dd109a088c20081e9112a03d40df912719021cdc33b843919a107a605c80ab112a07a203fc185104a016c02a855d0bba122c053865902b63c143d587b50ece1c6c20083a50ffa41ec66a857700fe2074400820b100e09741cc429582b60a160df85c4841b0834491419d844635da0b3d0b50981029e0b380a710fa061444686530cbe12243d5873d0ca6016c02a8401074a3b140ce8878830b0cec00040a782ce132c053416782ce045443c4167830a000482587430f6639940b3418582b603d43ce851b044a223408a8879123644bc088880282cf0cec44640a7814e21f2000c66b030a00040b387f90fce0cd43f48653050a221c2db87ea850b19ac0c281670ff200043f383350fd2194c1d2819f8df21fc410f907b0fe5059e02a805702ba059c08a8001113e21e40da85c502b506768f785210b6e21fa0b3c0010cd604544764001830a059c335815b00b6015c02a80010ff206740ae81b5033e128c250890d11fe147c271419f86ea016c02a87130e7a12f41d28489080106763358001030a1fe4088866b000206143fc81ed050900060c2819d000203d44d182290fd1067600080f5113e268c02a805702ba056c0da83750e2a1eb432f85c5025e029e292879c8003227c29e82950002067c097819d022206140ad805b00b2015c02a81ed19fe36146ba8c85014e1b3a0cfc05b00ae1f342714001852a268c29e815b030a02e4055805b00b2015c02a87cb03d61f7c67f8d851aea321432a8e5f202e1ed422c819f0e3600041bc42959346056c0c281b5037e0a5414287df1cbe1eac39e81851a6e0adc3f542958fd20444409419d825e405a0c2c287033a050c0b3866b017202ac02d805700aa07ac0f18185052a23b414c88ff203a2264838830d121a3f3c10584a308020e948d484bc853319ac14a867f0252227c4464295836a056c2e280b90156050c0f58229033a227c097887d0cc6)) (q (ReplayFast.packedGroup 6 0x5c87b801700f201fc43b8655001a22fc72f87ad1e1618f43d1400d80f2005c03f88771cbe1eac8f5800d10a603dc463400d80f2005c03f88771552006c05d80ab05c6005c02c8055001a006410e85b3042d006e2eb8aad11a1005e00d808f002e00b405e80690a121fac33790f480d3023c05e802d002e01a407a8e650f561cf400d805b00aa1f9c76283a5080211cc76580da817b00b400b806901ea01fc0478e650f661d7c3d5873d003602f40908125209621e2092c0570252346c093820c824303d405c80ab0a2e14240f28815037a219c78440bd9cca1ecc3af87a90e8e14742528f091da6268c401851710f100b600b84cb00fe023c00d806901ea02f405c80570ff22234094802d121a14ec777402d8ff21424286802c802f005c47f808f0ff201a407a8335056e23b44868121104a08a48fc88a28243146400d401780fe023c00b82250fbd005e00d806901ea000409080170a2e0cd4478881306ae1b2444940178036005c02b8055031e056c8464017811e005c006811c8243023c00d8069017202ac286812103ca056a090c0b90156015c02a850d03ca4232047c001066e015402b81eb02b9006e00d808f00d203d405c80ab022a04948a6811903ca0482092c01b113e023c08a8069017202ac02b8055074a04bc092908c825f1fe43ef8655033d048602d805700aa423444384010ff21fa43f584731d95006e090801b0b56023c19a8001066e0c2c03480b9015604640f2821f00020cb419b835720361a4c1be83e110da04bc330401b8242023c034801b0032168c33b90390c3215c419a80bd017219ec29d84a9060e193a090c08f00b601541da8404811f02ac03480b9011e0a1c0f28001066e003400c8279024219da13cc05900aa09e46568e97017602ac2194287811e005c006828702390a5628e8f70850f000402b8055066e0572114c357000107b639e8d36811f0004047837f03d5023e088807f011e07b43fc82258caa00041ab90bd0fc107b6143815b824e07b2047c88d10f2023c4d1887c811f0adc8c1887e80d322540008069065a227c034c069011e223428886770bb62214091c66d0eb1023e73580bb01560b8c0918001065a01a4047888c8247016402a800d0032087447e408f90a21764587888480d300040478337011e01a411487f70ff21fa472f86550f561ec43d486890df6056c29087eb094a08942f182950fe200041ab8122852b000402d80590b3e156c1ab86dd0fc1089632a90cb057e144474b87dc82b71fdc33d85e300020dfc8758556824744843f04069824601a4000808f028602ac02d8055024e07b40ec854d1d1210041d2822911fe397c738815a83db016402b8055061631fc84081ed112d049e1be80008247023c000805900ae01540934069861e023c00086e320e2048c47f812900d2143c2a98383041b015c02a820d18f1048e838800100b2015c02a8123024f04a463c8d0d06161512091c8fb024e47bc09141279cbe1ec4344847310321842091c1430002005c0068e990239023e09381230452023c3fb8e5f0f521ec43448655061e016c02c80570fd207ac11287e7094231ac68d8dcd1c2a0c445a584cf0d02387c2ad8cf8844b0004287855908e639720f5c00100b201541c08fd88247049c047800100ae015400b800d211a048c0ec811d0a1e19dc19a8e5f0f561ec43b3868911f6016c02c805502b60e948218401080a192423991631ea5056e62c8cd511f2176c4304127811e000402b8055002e00343fc908d03b2047434a8123825219fa053c3a90aba439c803408f8002015c02a81df02b901fe1ad800080d3132c034802d0ff101a600080b900aa077c19b8fa6805b005c006814302390006000830b005a01fc00080bb017201540348c8f03da023c651406980d200b403f8001017602e411f8123011f1724047406980d200b403f80bb0172016430f8da10fa207b46e3408f814e023c26885112051029e0ad806901ea070405c807f015607ac0168055014d023e034802d00fe01e405c80ab00aa023c0f58c29014f321c30f80a7047a35ba047c08f00fe02ec05c8017001a049c11284d10d5a1ef43e885590a1e0472112c02d00fe0154112812700d201e40ad80b90156328c16388d50f7a078c40681bb190d089600082250616048a112c02d000201640f6823f1c31083602c80572176345a093c02d02b6000455482bb015602ec16f80550616328c091c02d00b236c411e8dc6811f00b400080bb0156016402a808f05be049a047c0bb00fe048c01680b90fa2023c053805900aa35c4644823d1af1023e0ad8069038203d40dd808f0bbe3dbc14a8fe68247023c2ef8069005a01e40ad805900aa048c7bd86311d1a1bb40dd8f6f1019049e1858216824701a4016807f02b602e4055805900aa03d40f581c10dd9023e02c8055005a02ec05582e7014e085a034c02d017602ac02c8055001a006404788dd00d2085c090c5e1043901a6034807f0fca00b40ad85a70b4a1fdc3f882c702421f7457990d28243056c016807f0fca01a42d387f7058e16943f880bb0156023c46e805900aa100c2ed87f30bca223c6e5823d1951023e034807f0fca00b40ad80bb0156016402a800d0032023c3ee82df043a0aec10882170b4a1fc4579904c811f01a403f808f0fd239ac07a82250a3a19dc06dc50b0fd5) (ReplayFast.packedGroup 6 0x402a17dc0ab138a275417686591e3e4552090c12116c50bc632582f71da222c2172cfaf01790b8e1978ac08593225405e42298ace44920c1c1631a6e408c80540bd850e0f0405e8bdd172e2d7c5ea822903062b22162c68f05733bfc58d42b19ef2403a0c1c183172d08a605585e10cee3a0c28889f70f822f5c3658dd6817b0a1c05e82b8830702ac83940bd81560b1405e8bef173641cc56640bd8156128c05e8ad51dfe2c941768da317fe17647408a0302c64384805851b0e0e312c5fe855d030502f611480ab0f761b9c8e3822909460ac405587bb0dce0bb44e789eb22fa02f48628e5b0bc6102c50082490bb21742158c22905da3a042ec82b1157a43145d042b1815641cc56991030416150a114c4a301561e943dd876b0d121b9c11481631ee2146c33d85e30c260d0c1a286430aea09c477f8aa684533bfc05587610e261e9437984a3161a0ac443a89d522fa0b0405e8e810bc6115c2ec867b1646146c12691d50bce13341148b2c858b02ac13785e11cd60b145cd82b722122fa2162c5e11cd63a0c1628a0317ee47e4817898e858b3a0c05587bb058a1b9c8e380ab13d6453c4e242c58bc239ac1378eff161a0ac458f8a41037e0b1c8e242b996d22d5405587610e260ae48398ab4857317847418e6b13be2d940df8dc514a50ade5668e8313f50ac65538e8313a90a1e1438299833e2f7a143c12117e202ac489427b8bc209e604f828e849f1a241728612845309ec1d586d6844b067c5b5421f8e8634da106c2c714f100ee8698211057600ec3b741eb85da1e620dcc1c11d69060e32c878480d3128c87483ab02c6157c69b8ee90e821cec3a281b9036e1dac3c0874f0dce1b342ba84ef09d6060c108840d0a361a141278068833f02ac3ac4121815642b207bc02323910326055914e817b45f48cb805a8177149447287c6815719b405d80f7174204845fa80ab017a03241788a01037e0dd438c875f033e430433d419f815619b407b812117ea0d8c59180c901762e8431f86330bf22fec7d78a01037e3bd41118a748243000433680f711a602f429085070241063e77984be824b141c092415b8c9e04be0008f7c824f1424092c0010a42083c090c8e523a5032606480f7811e02f207ac52f23fd036e300883e819302ac1b180bd017619b431f8ba116462ffc06480db18021fbc5f18a75058e0dcc38a86ff0ff6263419d907905c2319206dc66d01762e8453a8633058e1a1a064c66d17fe02ec5d085e30cda29d416385be818f3bcc89740bd81921c5433780bd17d202ec5cd8375037e27ec33780c71f5e2fba064c0010cde19b45f680c717de175c46580ab0c7e18cc3d686ff0cbe2fc4641836314e62fac7768b1c818f19bc05d8b9b018e0324337866d17da02ac15a82c1159a176c12e86770dd610b42e840c98cde02ac063867b0a3602f45f480bb17360dcc38c875f223644bc4fd40c78cde02ec5cd866d17da02ac2f186010be62fac5f78363024102f6337866d17da02ac1b280bd0a523f0a05ec66f01762e6c0648bf101b62fbc06380f70cce02f433580010bc606d4337866d17da02ac76b807f159a1bac0d2900480ff01fc26640c78cde036c0648bf10cce000433780bb17362fbc3368bed0bb62b3416088cb015604943e3867b17c214ac1b180c5163a031c07a41258cde19b45f686010b5903de33780db17de03245f880bd0cde19b45f6860117d6178c0928e6301ee2622092c66f01762e6c090cb1d14e6024e31d82c7012611da07bc66f01762e6c7b789fb0376317205ec0010cde036c5f788cb0f8e19ec29580c5018e19bc0558363163a2f8405d8b9b017a03d633780bb17362324462866d0c7e18cc1b987150e2e1bfc3448317062a184c30b812d053e11443558a730e1e088c2f740db800219bc0648bf101762e6c3368bed119602ac31f86330be6175c6418a7306c60d9c5f58b1d018a088c6838315056a3f22064c0010cde02ec5cd866d17da232c055863301922fbc2f985d706ce031468382b50d0d0326000866f01762e6c3368bed119602ac319865f0f6a1c6c06485e30cf606cc0628373056a0b0456680990dd50326319866f01762e6c86580bd858e29ca05dc357015502e62eb88b48033141c00c40ab8ce219b45b3866f16c6023e2ec8ef080ff1c5c344917480f33bf42a340698cf6178c1a086430b79016e3378e7e80b30ecc38040578702435a02ac001022e3b82016c0eb1fd1003611785988003000400683390cd6003200dc29f019100662908552802f1284799400d801a37a402c800d109a005c000801900360cb44168e5f0f561cf402d8055080a0e9426083b5106d006e0068017109a016400c80f508e602e4055805b00ae015400d87d9080a423485383a503ca046436d8836803711cc08a883700b6015c02a840502ba0e940da86da803303d4239805700aa0fe400d8019005a1f640ae81b5203100b607a805700aa429c80c401b81ea0004196802d0cbe1ecc3af801b110e20ec7658541056220e200dc001065a00b432f87ab0e7a20dc00d904b107101660068017091237a200cc89f0059005e00680170032016c02a840100b220dc1d2801b233220e200dc01b106d01661d283351072194c732907b0f5621143b38b39043e2102016c6551059006e15b807f105a42dc41d4019801a213200bcde9001b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f6369844880bf017c1ab80bc8257144c12540bd817a2e5c14e8bd700be02ac88d910913ed02f605e818101563ed428590ad173502f60c08323053a02f4369805f06ce3ed4285895d06ca0314095911b0bba118c05587a30ce61da439f871b025a074411081bf06ee0aec0e1422193fe434c4e741d19a6e29ca095c4930bba257417a838f013218b414886eb239e086c7d282d6817b0a740c0832300be446c7da850b025602ac3d186730e7e1c6c09680bd22d2070e0559109139d02f605e8a708257017c88d8fb50a160d8c4ae85dd08c609bc110812b01561e8c39f9109025b34dc5f4412b901e202c4fe89f9138a27fc15b89d5140212842ae86590446147487481d1074e0eac37e87490eb61dcc189831509a646d42bf812d02560bbc1e181c30bd23ca21a5c1bf1dfa46d2000c001069512de00084b6848b000412244ef8002239203bc00100ed13b60008d9a89d700048f844d1800231d2265c00122d512f60009050895b0004877449b8002283a23dc00119d511e60008d0888e300048d544638002320a22ec0011775116e00085ec88b300042fa44578002416a22ac0011b65114e0008f9288a3000440d444f80024192226c0011ed90b4600082d0889300048a3443380024572216c0011b51104e00085fc881b000459e4403800239621fcc0011dcd0fd600090f087cb000471943c98002455a1e3c00112490eb60008868874300048444399800241da1c7c00111ed0e3600085c28713000480142d580020b521c3c0010f4d031600080c486c300047334029800200a21a0c00109590cd60008e608647017c14e911b01560c8c5fc910914090c8e02f8181053a446c05587a30ec21eb43ad8e5f1e0a0c8c28d8335225e0d8c4ea433586c62c7a191cd4d06c62c82110c5f3044209743258fbd069e13e433d42e5837e43f2162c5df18bd077600081dc853b22540c041dd8a4a1f1c1b385fd0936077214cc00105ea1b4c292836506ce21740ee9076830306045ee82e5058a0a6481789f7172e0a744c342e583022e5c1728299064640bc4c3432393ee2f7414ec0ab0ec21c4c19a8a6e8303060414e8323173a0d0481789eb12f606f40558f330f82215424f84a30d96146c5cd817f0a16443a1a0c2c506470a744548e6d157a144473580bb0bb22e645d0904b0e821dac863821114c10a7614e834100be0c8c5018bf704a20bd40558fab10aa3ccc0af851b093e128c1a7867b0c9e2fbc83c8ec886470604817834106c20c8a1bcc1bf09990d8605587610e260d844c58945037e3712191c29d068202ac8cd832315c2273a191c26f20f2271419182b686c302ac8bf4341853a060402f83411406235c817898f0376144405d8be520961d14360814706c604a4592434183020a7402f895d0a223a5c1a080bb800202ea1a0c0ab0ec21c4c817834112b2462c266834588e60d0e0da8558868302ac3b087130f821d0c1a081bb099a412c565434181561f043a1904b13f10cd616381bb06f50c9e2b6918086470b1c25181d122910b9602f8513001106060558181050f1d645d24181853a0a1c02f819f18062fe40558a050ec21c4c33981bf1fe20b940c042fb8a16369a0c0c1bf01560bd42668ad70bc2060412e82490d7a3002172c60f06e10a1e00082870a4a1f1c28882e511522392172c0010a22017c143836706ca14943e380ab05ca236c7738cd90aa90b9600085110bc6017c1b182e511ae2392172c511015645f483a8e97154d0a7628c829c858b446c02f429d8012017a143c0bd033e2f9a125c0011329002674b8fc5001102f6055801680bf02f4090805e81c700042ee85f3103e35a4071824b20de095c47b8eeb0fad092e2ee85f3083a35a415588cc844b3a9c2cf40e38002030c05880c10fad017e14383c100be2f741438225017a139c0558b9705ca092c3d1876901c62f6c62c9103006a0a7483c8ac8853b462c12683ad0f71038e28580ab083a17648fa8bd921920e9476680e3240614cc7f280cc84973f145ed8e83159209345cb8bdd05820b12071c5d9083a142c0718ecc848f057c6d3405f850e0f0414380bd05ca017c5d18bf720f20c9a02fc2870cd60b941918225050e02f405582fb13d62e743ea86730f4a1aec370875b0f1e1b3437a876b20f20cec55e897b14c23c240de8cd504220afc8b68247028e1b440bf844f074e0eac309829d0496017c3d742fb844a0bec83c80bc86470b941438e8306462e8c5fb832795aa19ac193833b131d0c9e0558a8e8647089405583230ce61bd47418abd1d0217645308ba1042209348b64323844a3a0c17d43218aba195c72142fb815641cc8e084f485cb049405e42c986423d1215ccfe50a010a1e11280bd033e2f7c05587bb0dce1e8c39f850b050e2f9c6d3815f0686191425f42878156005c5ef4225817a048411283c116d22d7c05e80ab16aa1e8c39f9079156a45f42f187ef20962d82090c5dd1de102f614383c1050e02f40908bd516be00047d789f702c617744608c8317b229bc38182b882430b941648287017a17740908eff064e0bec5cd89fb17d22fac5398b1d037e3cda17dc0ab09460bec5cf8b0d14c227ac2ae82ed0cb2088c6a891970f350bee17d8322864f000486f8c8286472fcc59090bf13fd0bee25180ab0aba0bec0b18323163e47e4817896486470bb432c83119f2e) (ReplayFast.packedGroup 6 0x134a398cf5706e60b1c511472f9eae2722269c33d09a51b3e32e833d1d62082c6ca45758aea0a8c83a45758246195432f87ab05de1cf432e833d1d62086c2ba8bad023a412c69b80fb176e0bec5de45758246195432f87ab0cba0cf4758821b0432082c17a88b90ece043c82683411791134e4d68dd885df15d417786550cbe1ed438d81231f5e134c8b48af906e5134e51d84d3153d15d609182ef1f5e04642f08c450caa2a0460d82c70d9e07047358c1285df048c1778ac51f5e0b8432e833d024629a43928bce85df048c7d78bcf0caa197c3d886890f561d9c08c8bad20560e94177820b0aea1904857472b80c632822c7c58f09c91c9e0dd86f68e4b0afc6fd4723825228ca016c167005a09ea390c28f21e60a4238ec1e7138e361a38cc6630432015238bc50719151c3e1118d7485df0bbc0b3448f8a22123c29291f3051517a62f4811c848f142c123470b8a2602ea384c0bb016e1a5a1e1c53907851c1e09486f99eb234c237bc9f30382286224dc20f093502ae2ee80aa874f0d5c1d340098a32002237ac08510c500362b5800c872b0e5469e44fd8a1613f21a4c0ed1f9d033e1a480ce8de719c47b8408d80560232378c50b11051bb61798f0088a3020422846bd8cda1af2001c29f0005170613d85c110451bae0238fac8dcb15a42b5819e8dc328248258a0c8c6714943e481af1a3d13e628584af0a5e13e46d344ff8c661d62083c64d020e13fa36dc6a30eb11b662538b2a8daf181c22443b18762410a2aac3f90aa90d0623d83408dab3d6c25784788d9b12a429089af09fd1b2e3da871b09a50e661b38365073104ee09d8ba68c6719c4319863d0cda3c2c5b943b18762067a364c4ab033d14de29b84488d6f076428980fb03251ace25086b18dba1eaa1d1c56907960ebc25a83a2893714848dd867b0c12126a19ac02707360cd2357c15d01f20502355ca31099a298a353c1df08291a7e33680168907120c24b84488d3b118489b4697a0261f1a07cc0f902b91a5629c867a812b086c04a82908a9b0bd42a643e58da602f405681d507c91a4e338866d14b514c6298852f1f1d1a3e330861f8ca2187a343c025002a0472342c1ab207d19fe2568ace820719340814663861a045c2014643836606bc271463b861a18ae0088db48b0b0d74242862f06fa0b5410085848c3f194c32a8b348c330bdc0cf46179d62045419e41699bb605a42908f8e8c2314942cecc2108910fbe31483ef0b3917f60ed83e484a7094c7ea867a846b428411a45f581fa04722f7c9c314a2058c53245ed863e0822151c6710cda2d62145c5250aa908d611a82a3051512062498481018917a676d80fc8bcf009c00a821c8a6312bc29845c9895214244ad43418682193a2e1c36b06d212122dfc4a90c9d12162428499018916f61e584b9223d0eb600a83ac8b77072402f419f8236067a2dbc113043916d62ca84e28b5319242c984e48b2f19d431545918c9213642cd45858bf60f3c2ce41059ef20412093d1bb06d2049a2bfc0fb02ed067e0878028824f067c1b081268aef144c09585530a560d8222ec24508b9158e1ce859a820b0414807456185e60cbc2a6c3870619151625884788a8703ec08e45419982448c6468f511c1d14f6253850f1d0d145e2478e7c8a0b410425784f98202137a25ec1d9081e12f43714225844a3ff21b8c51d1aa10a1e102826a84a31b4c33385151ffd092e0b1870281570b74775405f815644f402f41a188d646ca0cfc52b14cd03260b191b0815703241e0805f022a06840cf8991049602ac5b5424b86ae0322055c05f01561eec37d86e701920d6c59391df20162f9c0af81631c622fc20d0c24b033e2812064c05f0496068406482510cce29842d68287157a08448818cbb17410a1e335833b12f63bfc1b382f50cce017c4f5828703ce2e740de83711f0e16121b8cadb027e3402143c50f1d2d094602f811501922e9412589eb00be25ec12881e7173a06f427c425181560c9487a8b98824f16d406240c98192045402f40c98496094402f850f050e235c096852b04960684064898f0376049c17a8a771d2e2b547a182bb04220d3c1b882490de10a1e12580c90156453c75a81bb1289032650180c9138908362d48d96834306848178286834308344bd8ba3049627ac02f82870cd63bfc5868a610342079c5ce81bd0a2a3a5c55e82e1057e08441858d6c83432d54454850f064a06840968b991736146c25281630e150a1e10680ab050d14062538478841b0834335833b0a02092c1284501841a017c0d0832504963bfc2808b69131e280c59286c517dd1406280850501561e8c37f914f128a29c48ef8a408a0b02ac4b78a5303764792280c9df126227144ea89f9058e3f248ef420d849614040cf8b6b18062fe41068a048a03017c0d083250a1e092c28080ab033e2dac46d8be717e212947b8851b0259140619280ab140a43d44fc44f98b66365a0d0c50f095213fc29081a089df16cc6c444d385820dca106c20d12fd094605587610e260dd47428251058e271a1e2c0b10182078a1e1c53701890eae26783c4874f0d6c4ba8448864714dc8dc431387f204aa177d1e91d210ade8408d80853b070441891de8497046402f42218c0239da0e8c24d0d1d070e324864d23f5060605980bf018206ac0d2849b086e33ca096c4ef0cf5)) (q (ReplayFast.packedGroup 6 0x89e3748c9881a7177c35482d9078e115414686a120290196069823f059e089c03246f99bf237dc1f38ca08247048c3998cf48247048c1b787330e6e301c0098735198238840a5854112a2292c54386f9028a2bc239cc0470be91cde7938735878216ca399c6d10b66048c1b7865d02951cbe55f83b88e5b38d466083bd07d6445c728471787220722388d1171f4215a400a85f482930fac7d08e508247048c0a44707860e2bb2374cdd107ce374a0f2c0af017e0792370c33700dd1abe1ad86ae8da30cdc71040a5814a017a367cf4505e618da363c45f08211b0e1ec8e2880e31624714406f807201bc03880e707091aee1ce8eaf2365014e02990c68d731d9c86346b1816e1b5c33d846b1e210f7e1ef8e28805f00bc673400b865a25740054645a2760b5a2a3d1b308d61542120c307236508f606180b11d6e21ea0efc8f3154905260ef83c10c8a2f9c5ef899120961d143608547065a29e47a28b2702520524009830b1a1608f41208d0d1ea2345a2a3cbdf17ce1284358854706a22daa358c99117ce3d1435f8b268d3b04a4545464587820fb419685b3165e2674604870716610fb61e08ac284570fb470941df84560cdc417835b03be039c08980708c870934571422ba05a0cdc14f8e1b04562fe460b9131184d08ae115847500bd0a7e34e864084570d6c1ab8c0316a630c460f8b950942196c176866d0abe1e820bece23195637ec6e68ce5053e034c115817c8c83104486a83848743167c7888f150c9a0c3217dc46b07b213f429d414b82960bec1d0418f87a2138c270851b093e063c78442fb82fe3ea417d4637861a011474e463387a2040c270830d096636d2219c3cd08650bee1ad82fa862f164c19542fb8782307417d817f862e0f044dc8c2f06b62d440948a250c6630740bf892b06b6143c5a8865b024a04b461f83570a3622740b18b9282ff0c5c1e089b9144a30bc1ad8b510c6605fc60e4633825224ac8258edf0e8a146c3608147036a06f462384830aad0a9e153860a8c4746ec2bac4830866156217dcb51144a0d5c5c9868503060bec61f417f937228946238c2f037a04a40a386bb0d721b0436387470ec605fc8bc8f0902be226c61f43178aea40b408a8c1d06b60d5c5a88b9305da1f5468986370dfa30fc18b811f01e915d68168c2f022a3074250854706ae2e4a2a3c6711e650e860a585310741077e19b81df0d5d14c6816833715850fb665583e71c290e860a583c11372300455080630b6633d466043458f4a1dac1d485730c8242aa0cec4750da1052e5e8902f02960d144d681e7033a361c1988fa91eb22b64680419d868a079c4d6814b1b0e0cc41858013162a35bc53482111b2e2b142d285e1046a06745e4434582963bfc58a8f0d17922f3c45c8b4f0a22105488a83c507423a5c5348239234e2b120a5d02f0a6214444c08ba10a8e2eb448e83a90e5a29a4031814b068a0fb22a3c511179e22e477f854715b23d1474b8ac505c22ba453445478cd6199c2648307021e14042d6453197422f3c5e18475205e2f0c5d089ad03ce151c3ad891d175a26045d0811b14d201cc0318c86896b3f7c2108ea5078a444a0aac3b5096a39b40aa445b8a220dac3ff836908b513560b3827b05423292220c6510ca62ed2098c131024605d4098812316862c5426989d9062b06fc1c942ef9d9e14c20facf19014212442ac41618576319a098c13109aa0bbc32a865f0f56429408a81610422266c540416193362b7a098c5e11cd6134c13784d505de050c3198315022a04c432a865f0f521bec3d5873d0e0a0a146098b8905da402c72d87ed062e11040b081f50dd2412c31141318caa197c3d486fb0f561c144f2867105da402c72d87ed21ea0c5c22080f303ea1c4409843158c66135426982ef0aea0c5432a865f0f5a1eac1428c130e7a1e8c8528c3304163ac42e2904b18490c564e481130caa197c3d486fb0f561cf450482f50caa1b8469b84bf1426191428583150216088c36a8a1c8c67135432a857513362eb22e2c15101e90a6625186b083bb142c50b41cf8a4a0a6405981cf092a077214cc52505323e3a0eec78915d614940ee8f8f0c66441c3214187a20a1fb20aac4890a2210542a88f1902aa148416b8ebb080104ee0c3813a8aeb0454177430186020964281c34f1bfe3d0a269c11105dd12d6287903d1e260ed424484ab23de069c2ac86c31d4a0b5a177c12305de292c58a896b0cca1ed438d84b515623d540e08175168512d609182ef12d62c547418f0713b10bbe09186550cbe1ed438d82ef1302254425a916912bd12d609182ef1302254432a865f0f6a1c6c3d587050cba0cf425a893709a625dc80585c506e6058c4d682c7134e1c5c4db44d382460bbc32e833d130212d432a865f0f561cf428189991d62134c10d811d1a6e463c07d89a711322682281c12305de197419e87f50caa197c3d5876705ea3ac408d820b0432043c82683411365134e32e833d02460bbc4c084d3096b195432f87b50e3612d44bb890706e6092415a884e896b1fd432a865f0f561cf408c89991d62086402a8d37134e14340b684b50832140a177c6550cbe1ed438d812305de15d439786ce8e6301146ab472f9e0e0dcc4e482bb13a11b3e32a865f0f561b3c15187608aeb0bbc32a865f0f6a1c6c09185750e5e1cc444a81230cba) (ReplayFast.packedGroup 6 0xcdc196802b035a004c1bf85110b660dbc82f85530ab23d7410b85270a3e10dc7a18042835b0c1c735800b065a00ac087853d0992479c2808523076610c40d64227912a01c20e2c0c11f0d05ce2ee8677085e18c47d9862c80e30cdc0388047044e01c40238339060e002c19b802b021e0ecc0b98eb71f6e44f428084310b6606b61ed85ba82e701c41d9810f0056129c0238339060e002c1b78f5d227a16cc7db8501087610c4345821700be07241ed80c1058605cc02141a58b660aba038c37f06720cdc0d2832d0026417c0998f5d00e216cc02f8e351b2e33046988145047d01c67ae8339066e0694196801320be04cc005802b06de177433b80710b2e18c41598435090206ac02140718bba16bc02f81ad00e218b20d6c4930179069601584a70e0106063ac8a3c808733046988d9719de35940a281c48057010c015811119e905f60d9818080870f040218047005604641a683b900be0e440e484311d0104fe66491bf19a503ee8d986bb018609a41044043805604640be81110a323a5c740813f03b2103c25e86e30c2a0cb423081b1086e12442d981931982365c18581ad01f6010c7b19122827f0d34157813f069a00ac28c8e97034904fe0be9203005604447408437069a146474b8c0700be04fc1de845f0822010a1a6c17d0b650cce53c8a71134629ba0d2c5e70292017a0becfb50a3200ae015811519ea05f40d242ff92aa1a7452741a5834a017a000c2090002167a0d2c02b0666131c7dd81a4808733bc7078dbd198234c413b8c8d0085069617f82f7066600ac0d281c9120a13148a1433385fe009c0d281499c6a0ef40a48cc0834b0ccc0d242ff8056046c01581a50016043c17f83b300510cce19c85b285ff0694015800b0d921c02157c1cd00bd01962d78064855b2574413426592c62bbc5598abb15ea2b9c06489d2839b38d466083eb1ca10696091817da27a00aa091c66b1585022e26383b32162067a037c6e119e900ae0158cf50dc200ae015812300de02e403781cd0056048c2f985d70c5205f402f406f839a00ac09181a500de175c045406f834a073403780130056048c16c83831d620f0484c82ac834b048c01585f3039a00ac091806f0026069413283392072175c31682ad086a3fac1ab8ed084cb0734015812300de004c1be81a58bae22841c2830d1d62187484c826480df01bc0e681230056175c157808b834a022c85442af85b218aa037c1cd00de048a156cb3f0b5d099632585ce839b1b4419b802b02460994603919d1d620be417b81130e9610b415681db039a116446f42ad8bae22841c2861d213200ba132d02d2072011408582ad0b5e175c2f882651f010ab62eb82d90c3a0902132c4230c5909066ab802e82471cd40918d9706fe0fb211fc3a9128d048e29883c10e6a1cdc6608013180e150407dcf451a6205144a4894713462552067c0eb219d02861568264805f173c2e88087025d00ae0178cf50055010e5148723127900ae01780cf0056004c603812320be010c17a8eb1014244fc1be80fb042e04741a6803f19ae0d4451740a18bee3fac21a8c8a8087048c0678c07005e004c82f802b05fe028402185dd0c61010e0918043085e3ed2021c02f0056010c02f40a1805600bc09182dd00be05f40e480a1072224142ee914b07dd02860e48ea70bba0b5c3148f23014105f6312842f00871c441de402b819e00ac021837f1d61010e015817d005e033c0098c07024609ac11f8383048204cc02f835119ae037c05088950d4200540218eb70d850906119889503c908fe01780cf02fa004c135802b180e048c3678f19047e335c82f8fd9145224f435f8a32847f1bac313902700bd04ce0998333191e08fc6d841339b8e04cc6d041b7836e28ec2b28a38805700ac157833902fa048c2d7805f06a609042ee86770c5a10e42fd80f1074d09060918e29048211ac7ed435386fa0aba167c047044f1a1c1dc41b7947a28cc5158a291462187c359865e8057048c157800b00560d541a98480805700bc38882af0672033c603805f02fa00bc009826b0b5e15ec091905f05923e7c1b78687086a00ac076c047077100ae3138cd7059e186c015822706a2018c63f80ed036e1efa1a8ca3b057b2cbc51842af819e301c0178123070a0c3416e861d1a0619343258fad002a0f042d7859f0d620f620bec123019e00bc009835705fd033e18580ce829b0ef402f40cf819e3882076c0631baa328c64f8cc3057a32ca067c02f0c56033c01781230436177c1e085af0cee03b480a85830be905067d28e2900bd03b6076879e81173a3475e402b8c1a186c7cf8fa10846089c0158c87194631e464f8cc3196e065c04540cf824600bc037c30b0612228431d40658e5a017a017c3371c420cdc0378337024640b40178c07061a19340898065070a076c1df80cf1fb23dac0508cd701a728f451989a31461019619b802f180e0c3417c8141078d00be01783570d0900be0228123205a053419b8385055e034c3978f191fb20c247618693005e29bc4898a78805f0cdc0a1836f204e3f64306861b02f900ae7fb829700ca00ac01740d38612042c0228337070a076c354821901a60e1c2d785fb0ad21aec2cf42af83ee3c5c1578fb106a209b42c5821d202a177c350828c829b0cdc22a814d0d5d115619b83c787020572167c4231f3d))) (q (q (ReplayFast.packedGroup 6 0x12f666d80c0856f3c74155859a833b0adc4fa898516ba2f1c0ce8bd2856f12f475a82b70e4d16ee66d81548b531444859459b8be610f22cbcb91144230ec8e38b4c86430bb419045698cde19c45ab454595ce005c571454180260efa29ec6490f8e14942e3843f09bd14de02f83db077914c62598edc8a4f2cc46048b77053a305a291c52123e5147e0bd8b31181e302460c8b770a0212ec284c2ed0e1a191a280cb31183a2b8c0e38b7687a72acc1e98af489d7274c5128efb1441064664585df03220a421a6d0c906991386338866d17250ee65e983b9179913268ea8afa897b26c4884893a892f25e44dd896312da261467689b881831a5c29280c11f1d12564fa898516ba2f045d891f9178d0ade83982b71d6911665ca89bb17a62d4c618829d18910ade15b896288ab0bd48128189198910f67dc867a885f0e5c34d442d807e047220fc6a30cc11046202814c881b15c4843423f825e08fc01441a5834a067a091c6650f5a1e8c337867102462d5c3658ab687df46bc62543ed8eb219bc33883eb0dbe2e020afd00b02be396a1f5c6710cde048c55b8b5713c60de45bf41af8a5e03d40d78f8e87cb198483a865116090f5e25485090232256a0adc4a7060e043c08d815a87ab19bc31e84bf16d90f4e55d8963053a2b9a0afc24902be37920f9c1f3078e070450d41a7892a143c0d343bfa27e0efc7a14003990e36046cc8d771b1e362c63983e700050f1e4c281f313e90efe05f82671bfd0ee65e88efb158d0ece0b18c3887231d8433987130e1a090a15bc1bb13a5040e1e8810284ef159c8308e750b3107c60f889ba827f04fc3e78277056d0e166c58d9307d6321a1c0c4970ab1069e0d381e30ab10d661ce8eaf23590d56056817886a7307c00b8c30869b475462642d9983a190c5bb42c38222337214fc56d047f35cc03742158ad2166a0fec8ef121d02862ec8fcb014217320fbc4890bb23a6a0f9c1bd03762f1a0f8cb53025230c20f0d0c7209a31320e2d12d1e65069620f85c882f719bc3388b8682e7192c0378402824719bc3388b8481bf440c62840d5983e2d4c5138c4121c22e52038c73d0d7212fc474406f88363f2a021c56720c1010632586030cf6119c2ea401580de0052015c39d09c100561ad8015008600ac03880410d520f92038c04100560ab400a804307c901060218122802b00547368071180e010c17980150082035461e832a81ab00ac4178c0705e64614046c637094e3e62020c38100e20054021802b06b2023471282f3230a301c37685f50c6e0074195909f0b52010429182d0811b143c8f38a8d0ced01c600a8043005601c404680d5070a078405e408d811a01c600a8e6d0086005406f882f00e200ac18483250c7501c600a8e6d00860c3417b864d1d620054015866b055a037c1c283bf0d0a3b447928f19113213840bd91e70b6632b4139807081bf0ab400a802b22a6184200ac0430cd6005206cc971037a2782067ca45137e291c521893f23f228fa052c843035900561ad801480830bcc7bc8cdf0c75005600a804101aa00ac052817300860e140679037017a124c06f82d6819f00ac00a8041019e03564ae899f104d033e0e28d4c8083023400ac01500820214040895d104e08541a64041814a0b640218041008a3c6c14f81a48083010c14f80d4802b0b6405286c703e2033c81b80150082011406c41f1801e020404380d99e360b5a00ad037008600ac186864d05ee05ec00a8113085a0f4c20882d701c21122067c0a505b2010c01583d70822035402080450612033c10c81ad1f4a44ca067c309008a01041eb8411002218ec397847b08f20b5c25784d91d7605742ec80ce81ab010c186817b0349029616c80430056029406a80d9070a07cc0e2c679015614da06cc2d9014a035411f802a81ab0b6406c8309014a03542d891a30299036616c80a501aa010c015830d0c9a0b0c26e8385226a0712052c00f004202a405b895d104e1d2c0f885b30772029206ac02b05b2010c06a80d9061a011478b83530046004c0fe817d0b3618742fd84ea81b300ac32682f9165603640ed80bc81b3036432583850c3a0e8206ac02b00860d54022835303fa07dc06a4355861a16cc06c4353861212b423c810b159d0b66021802b0a2a3ed416c834d06a640dc1c8802b06a640dc28a8fb5022a046c087835507b61e1c10c823c86ab14541d985e707a60d547f6809903e10e4628a834d00560c3408d817b0c320f4c3208355887a0b5c2f086451e8d0d4e1ea8352869b25741a6882686a71b9430c8d42869b1784858431785e617d431b8316838b16c42dd40159f5a00547b383db038a137a196c95d0a990b66087802b022a1b62161cf2509c109a625391d683e73c94271417d88f6167a0bdc04718ad023616e802b05b20ab405e404380860234735800b005605f40ec85190ab2154c21b849108fe147c35b8cf3081a05e2046c0430a323ed419c85b3011a3a0c02f91530822073408c81170e2e0ee2046c08d0086046418391a2811b0ce402185191f6a16cc196836f1c1e0c2c2d98cc102f636f40f9805f1bea07341de81ff08be377424e808d012e33ba11fc2dd0179010e1be8042844f3acc56741ad8ace06b2021c30b008506b682785450051060e2b38d4280e328d451889bd1452060c515404380e20ce411385b31cd6) (ReplayFast.packedGroup 6 0x1b82073d1eb0015033630f90bc814319bc3ac404186ba0d7c242901480770cf4710400b8016193417582f90076005441380cd0142039c11e8041053e0bdc1548ae315de2acc55d89d315ce041c57a42f785ee2cec32b8b4c85ef196432d8c2a85e32d1c32c8c428553367435184a10abe1e1434087530eca434c2668b9082ef459c0bb8c42853f2a7452786590d9508f600a850b02423bc415485ab02ff10ac213842507fd05de79090d2820f147487040e7822a44f430c83070b3a13f405780ad01cd028617b864b05e202847a085ab0845010602086da81cf08f448040418076002c17b8ed100820bc42d588270c9a245c342834d08920c2465680e72215033601d8827002a002c326891705ee041c1d886a719b6225413585ab019a1aa425d82f902ee04f42d581f105ee09ac00a817f0abe141c34b817595662bdc32c869c819b336c00581070d1d00ee005864d053e04c40ba80cd0a1613f479c86190075033614f8175060644f4066430382620ee436886b882eb225400582f9020e05dc14f813105ee09ac326891705c216ac19086a90d7e05d428f850909d60b0432081631aa905d60058107053e04c419085ab05c20bdc135864d122e0d34184811522163d142838174853f002c17b864b05e20a7c0508087083a186476890610bc6336c1f6817b064214248be86be80771ae401d8302834b0bdc0d2434d860e002e005830d008a0d3489e81210022472a250cc2f16a2311c60e8a25189a2e4c61f84a10d9d1b2e54c8a9d149e297c5458a85139a2a84549856509420dc2211c429084e108c1ff46158f8a1de22cec23d08910c0e5368b5d176219c418145178ce2005a280c1e7138e0bfc67f438382622d443658a24869b002c125c5ab1c41012e2ce8a0a80170c2c005804b233a092c090804b002a44f42ee848b069a1a8c3478614819303244aa434d8be60df4316424b8016012c185919d10b63d642d58d3103ca145c17f41e59bba36f4891823b1f82383a064c0c91531057e1c181e50472085a025c33d022a012c2ee86770a160336314824a80970b842d580cd0dbe14040af804b0ce22d72066c131011e0fb2005c30b069a467400a800b019a336c2dd840c8d3b2acc57b8abb0dba1dcc75c469789761a8c108869d0d2d141e17f8a3d14be093468a40cd8a42141c5d980cc87031f141c08f2a8a2f187c6378660869b0cf40ab8517022a336c20a834d00bd074615f85e50c261e3c3c8877d0eea458475c8b0a807704c427081d100761b8a125c13104950c0e1818ac68d631ac4551430396322f345dc8b5d05da19642ae830321a500ee15d803b037e25fc8938b9080772e3401d8c468dc7274c563910915e907464e982bb03a11b865a38c430e062e3235cc1310d261ae451e415f8dc23ad40af8f5f04220b1c55d89d312fe2bd2370c67118d20b1c15d8ab88dbf2a6453689cd14be48144bf46d982622c645e68bd31d722f42368c13109c23ad48a78f5e869b04c416c8131075213841a6424b8bee44b41258bc113ea2c645e68bb916ba2f1c32c86cf8aba0dc2125c1310d7e1b3c15d82110d6e440c125403b8076310a172ca93153227341728a8a8c5317742f986290b5e122c31681a91c1214ec33d46298be602e431480ef20cd07464f489dd03a22892125c24b17251b3e5498a9915161474363424b84962d42365c24b17251b1e5498a85139a293c8708a5e849730fc1258c4c8d7f1acc51e46b99542293c52f824d21350c860bd8bc114da2b1c58c8bcd17722d7425282110641035662080d522b2312235bc4f513d11ace5598af71576274c1258aee8d632a8454e8a3d14be4814377429582f62f044fa8bb916ba2f1c09d82948d5f31045518c4f172a2d4c1258a268b3b303c5988c19150a092c5bb4241a116311a0b8c01104810336290835f02e203342ce46a995262d0461d8b8715de30fc111824d1b8107c65ca8c41144e07c40b18cfa8d3b34dc3a0869b8ed6078234bcb77166230641908c088d1f1a8c34740c995262a2c52789cd0192297a345c6590d130bb466746858d1e19bc3388a568b1f1f1c292858e8c8b1af45e8419d833a017a282c50d0a0906ae44c81ab0f9106760bd819c8c8702cc385439b8ace18047d1859f073612e2320c4e10f821d0c5be8abb200e0b0402f86411f0905d65c98175137228943628c3e8c8312240da8e7c895312a463d9143033d18f65c989b917a230bc5a8829d188d18c61f782ca8c4b097428146158f8207143a68b31133a302460b9179181d148e28c85210a46154a16ccb7716622ec45718c1f05b2318a308c17b0389149e5d88527133910363438013081917de2708b7716620b6484d450182f61e8c2fb87c0899b28846158c3b0afa310a0afc7a50ed624243d2876b02be13348268c4e899b41345108af718860b044bf415fa09a2e42025c7a50f4619cc344873f0e361c342fd804b1772412c5d8404b8baa14048cf804b037e412c2668ae68097310c57a8b470096057c62345019662057c28045f78e7e1d5c2ea85f70bf7282c8258a108bef17c4689904b184517c66048c0f0afa305a2eacb7720962df2284c17b189e30c45ca8c1f16a6175425085088bab289c5ca8b53238e31020fbc36b018907d628883b502aa07d40fb43d387a62b1a2e6c5e522f917265e88a25172630fc60e84871371)) (q (ReplayFast.packedGroup 6 0x2c0608f69033905ce2d585db022a129c28a8fa9067a245c67a90b11b6e32b410d821904fa067c0b98326833b15a43d187ad1cbe3c1458940c180b604c400582c71ed216ac3ac866f0ce231a45818e3b0cde19c463082231701016e098800b1ed2016c33881a48083002c02080c10605010602081c3033a313c5a98b9515462f4c7af8f36833b070c0058f6903d22d745e0819d1a262ec20cec00b1ed2070c02081151f5206720f4c04103861b7c0058f690d660afc35b810702f644220e1c00b035e01041f641b18cc218d432890ff04222aba0d2c7a30f5a41d47828a4880b7295c33783e48083002c0d580410d5e002c0d5817b0afe1f1c7a785e305c2016c35982bf05d645f45ae8b1913ea2f0411181631a89016e0bd8a3d008741cc536404180160104338804308e60cfc02086710f8e178c86d40438a4a47cc2ab404180822e3c55c8a5d16b607a4782404183561f1c2f180410cde15a45c08a5701262c0a020c7a30f5a010472f8aa515fe0aec3c94041945645f4528400b8016010c02d8d4d0bf2322c0d9815506da1d2c02041558bbe0b4c155828d086a18b202dc05b20f2010a06aca99229e2f1a066c15512a9017652f89e9171a2e545ae81bf23c9016e0058043019a01740e182f91b3a03540d881a50abe016c6208b53144e30c4624865b06e1016e6ce81b1034a157c0bd85e103e219cc3d2870d049e178c33d851b0de6016c4ee85b91cb507c66118b4105da46da0d2ca25185e30fc0d28c468363176c8fa8c4b08ce0d7c29d40d5819a01740e182f91b3a05ec06a8295229e06c20b0ca4f02c227320efd14f1541070e8f5804282c3471c54940cd808641e436d805d0086002c2b385db0c02173c0ff82250b3e0f3c044867a80bb39b4021c00b00860054413805d1a9a17e42d181b30b09017602e80cd02c2010c0e184e106de052c0f98544838713845508a4f14be2a2c542855f05da21920d8ca99151627340d28a9282c3017406684fe819f0ee406740cd8086005402e800b0ace180462581b3019a05846df853a82c318042b383b0819b18046258567002a148401180270796417c2cf404380ba002c02185f9056e2cfc09885f7134a04c4270834500bd010e02e800b008603340b086b905b21b445ae85171771069e1268de2834b1474379416180ba002c2b3860107de18c42cf85b3079636fc011c56722be3b44130906d004612e2066c2e10262159c30083ef0c62167c06685b307e61d6433881a516b6058455c41a598ce31b43078c70819b1d64066867114b903363ac84450ce21c6c5158a5114b20de44e040c98eb2111438d83ea8087002c09282e1008604c478e857f01430c4406684e10192138415f90730141033657e8b95144e31445e98c41049a058c15d8d488193453c56340a193ea2d745e881a517810176005805d1a9a17e44ba81b3014200541ae85a303bd0286066805d001635340d991af06da030c15280a10a76476408a833d0362140488588fd0b4633d2050c11500ba002c6a685210afe06cc1b682a5018602bc8d789750bf2033419e8f45034e070c03a80a111fa179c00884d08143297c4e68a9305fe058c67b405d819a0174270800b014207c41b78827022a0f5c0648265029607ce2af821121fd07c6050805d019a0454170833d03ce11641e9849702aa0afc0f98d7c82ab2a645278a5f15160a7453640a18016143c050805d019a045478e86cd0afe0c44170833d1e8a05542d981f11bfa0d3415f8aba869b07c46fe82c7158e2f4415f8d9e86230b8451e8aa114be27349028a93034b09340b18d4880bb002c02e81a5069a002c02e81a50c02159c066831101cd069630087290ace0692188c6010ace0fbc31882e10b3e16cc1fb915f1da207e408a831081cf2a6452f8a8b139a19c43dd874f0afa36fc54940cd8016039c0988015104e03342fc85a306be0d740efc4850c5e0df416a86e5079e0e82066c00b019a039c0988827022a0f5c0ef85e30cf6146c20c841f0ca62ccc4b38ec713ad077e20c81df217a194c5558b37049a1af20efcb0903be2c1a20cc655083d0f5e1eb811b0832100c25443b98d2641d2073c00b019a159c300872901ce069600a867b06be069429d83b1879e119c82e859e834b06942df40e78016039c1a6c2b7167d039e00586010ace0fbc2cf8631019a0b842d983f722be3b440fc811501ce0c4619e88fc81cf045419e871c819b143c02e813101430054413862280bb010c30087290a1e46ec2ba80148087312c295860106da0aac021400b8016039c050834d0bc23bc402e40a181ce002c066861f20f20282121c13109c22a8454e8a4f14be2734549856505da058c18841e18ec21eec38987730dce090c36c41878ec21e8c37e87130ee61da436c818703c10d36736800a864308dc7158c9486330d842ac42f7a2122ec2020c0410029017617c8d9d05ee05ec02e8a210d12277202ec17b06421bf43b9831916762d0402e8b4686330bdc0bd82ed069a0c641d88ccf18550ec60bd82f705da01741a6431985da2a646218c27044615742c08319099e35421a6cccf18750c8617b8751099a157436e8b3b168215f45a342f98c222dda050c65f0f561cf405084bf09462de2050c0a116d90bae7cd8596820f041c5c642a99e7a45e214fc1bf0d0508f60df83c6820f30dc54c8a1b02c6) (ReplayFast.packedGroup 6 0x2bd4577896315ce0bb405e40d58646112476a810d1bb5033e5278da3147902ae8568c3e80d7297c5bb8b8715762e4c806821f0ed9012e1ae81d900d646ec295804a80eb01a40058e830a323d047d7817b023201d406680cf0abe03540818afd18822d4c62780ab2019040e2af817b03e62bbc251817481ab28f45518efb1539033e6268b5102fa30fa066ca8515c607cc60e407594be01d455d40bd8cb60aa2055c65905da128c7904075972a2e440e88b9280d7103c2418e9880d3002c02dc5191e821b6a025cae5071100ee08c800a8047002c088800b1f5e008c351800b09a60cf401d8119009607f4034806b0e32026c258805a80d7125c03581b917a229b40f98ac680d7311c57a81f3153101a626981fd067a149c31e8d9d00821c6487483a510460e7c296805b86121352025c00b00460464736804b09a60b6435181c48047002c7d7802300b600ea025c6430f91008e0058faf0016046419e803b0ace18041f782cb0e52167c2d983cb0e32008a020c0cd08b20cf4170872507a500ee2d5803a8017002c020806900d606bc025406b8da61d2c05e8337015a17f2025c0690082002c03586a30262012c6a685f90a720db408a89a500be01d41a285f680eb055474b407182620bda025c041001601a40e7806b02621a8c0838115009601c41c18075142a27a451089dd094607aa03ac57f020601d458c8b41037e128c0b18f710a3647cc69d40758faa1eec37e86e7238e455461d407182622a745278a930cb2128c121406b8082166c0af82ab167d01a602081210016010436980691a9a17e429c811f00d6005405e82d50b46264a035c00b008201a46a685390a3617e4035833d06da46bc05782a505562cfc09886c7134a01d47ec4069808201a43a58069002a01ac020800b017a035416e849902e61a8c0b290570156178c067807102c215740f4814702ee063c86987650ee2476c0c3418f92c62b8c8fc8aee82ef2d1c1788af505da05da038cabb1722297c585807123b5033e35180cf083206c20b9c5d7215101a6035804100160cf40af86a30262012c24781e7020e01a40b0832102e628544ee817d89461a2a0b9c1e7067a051c11e870f02e501a619e8069002608da0b2c013203d057e02085d70b3617cc15280b90c5a122c2d7411f816602d43a5836c82072d744f49109171903e62b286590446084c8694071a092434a035d13d008101a65ae8b9114be2c2c4f481bf0e1d0176102901e8083002c02080151f5201741e8835d1b5a01a400f80850102021c40482ad02ca08cc0ef8f771936178424f8579051e0a342f1820b056a01ac4758d13121501ae30980710f1d01a60058041002a01741e880691b5a0cdc1918449091a01ac0ed8201080203e41d283b7075e05f42018601233a1a8c75640698016010400a8fa900d20366007801d023901a60058041002a01741e881ab1f5213e41ae832306de047c33881ed0206070c0af85390786052c06c818f028e07cc4b18ae315de21ac034418f939a07cc4e9414783c22a1208fc00b0082005402e83d103563ea427c81ed12f227a45c68b77170e06f469b87450d82051c08f818e83db002c020801500ba13e436d815f87a218048c340d98bc20b4482b80990d6a407a02ec04100ba0cdc125405d801603647b4805c81b316ac0058041002a3ea42e980d510b615fc06c817b03da05842ae81f102be28544ee84a305da196473d415f83c205cc2ae82231a8e373c0b18c37135606f487f8d790416057a0f8ca0b16622a146668c0e83db2e4452f8b0b13d22e344bc8223037a373c6bc830b02bf1f140af40d9801601042e980d5002a3ea42d5880510b6036433281f10f5607b44f141f18cca1eac3d8873d0eee07c469b8b0283e31cf432a81f11a6e25cc5bf8b811d8e15748cb847683e33d2c52b40d994aa2dc45b780d9160221c4111837f1af107a650a89cd13ba282c25182ed0cb2088c3cd417382e62d1a0f0ca9912aa47e454941df8ace180482e857883874364271835f209e04e20d5c52501aa20242714187968e2cc40b9cb4123f225b20b0cc3b136a306451091f91885035600a87c70a4a0acc1af83610aae3c94219405d895e14bc3f782b30c160c6c23484f28083002c020805d00b604c42708a2717a644242d48c4880bb0104005817300b6138402e8b5d163227d45368bd105da16a40f986730f761e94563870d0e9e178412780d5176205840d78bc082c3058c1a385b92011035608a8fa9067a079c1e384ee80bb05cc005804100b613840c3805d0ec219cc389870d02c20b1c35b80d5037e0dda0b0ca4f02c2091c805419d857e2b1a0c3c5a9001505ce020800b0262016e2b3860107de15e2020c00b00b601046278b53172a289c5518bd30446196438182ed02c631040d58f5f1de9010602d8041001612f40ce8b5d179a2c6453686710aba19641768e7b030e3da40b98bc109462ec20cec00b00b6010425e85e1033a138402e81a503be1e9412791030bca082c0f08b4c834b2a7455085e5049e1e920cec00b097a016c7b4810702f619cc02e870d02c20b1c4bf86b6818305ec742405b8082002c09880c100b612f47b48173033a2f2c58b8b5b177e2ebc3288f050aba0a620cec19d13b60c545a2419d8caa197c3d587a90e0a1bec0ce915520160ecc50f419d97160a144f340c18262)))) (q (q (q (ReplayFast.packedGroup 6 0xbd403883570c720d3c0c5833d23ae192405d80052072457c12540bb801601c44ae8009004e0bd41a7818b017501c608f802700162574004811704b212b417a8055073a0434595404189ae1002013c00900160bd44ae802700e212bc297835700820d3c0b780cd0b8a13741ce854c819b0bd44ae833d02023ac4272839d09a101c600582f50a060106013800900160bd44ae81ff04ba096412a807106ae044c08584cb026212b423c85eb073a0e5c26e83c3019a3ac4105828304fa0b5c24989150b5636dc02040cd82a200aa038c00b004e095412c825d00120bd44ae8f8900e20d9c36985df071e03141ab8095067a12b475880cd044e317a066c02b017901c60058f89004e096412e80df00120d5c19e81311d62082c13e8071019a18cc561407183ce16ac6fe804101a23622013c009001604f401384af0b8a475c758402780160bd4281813d0012002c0ff810302860d940b0826700e217140134071840e35342fc86a50b3d009e005800902860d9c1b28161202204f41ab813122a2037c1338205093e040c0ac815102ae009c30b81ff0492257406a86a500e203e42428401074a43a48648c4c81f3002c17a805f0b5e468c1de40d5826219ec27187550776121406a815f0a7e2bd46238b4701f2310a0afc5e30c3a31fc32286bd0481050e0058365027a0d5c06f8009020607fc0af867902c204c47608267040e1a9406a81590b3e050a0b0c13d0012002c17a895d04c60c9c26541558b6205520afc00b027a0d5c06f82e1020607fc0af81311d8203540ac813282bf002c17a8009064e098c09e895d02be1924089844e82ab017c0aa83bc82bf002c004813d1e06040a0aacfdd055d04f600582f5023e0d5c1a7833d1d62011428191d90a85047e005810306ae0cf2081c7311d61037e004800b12ba005e28880ba8013002c1ab800b05ea257400480170c7205b40fd8045048a17fc88d4017801241e400b4041954219b406f401987c20a3c04c82e6802f040c09880090016005c10580190082035200cc50b06ce2574290836507f2154200bc00b0012142c7da82f5027a047c08181311d62055c00c80170046084402041478cda453a0a1c2e1030904f6005800923b2185a020d103214a2f443898040823f0cf431d41078c3603c42094103811e002205cc5f3017218b424285ae81ab2a844e68a6d153219b488440cf95f62b9c34f8ae28197032c5e9807581960672011cafb158e19b40114017954219b400b40518ace18041658eb30b3d0026005800900a1010e51e80431545014600582f512ba140c02888950bba44f403a8255019e35342fc836723ee468c240853b0c5a119c13f82d6819f002c028913d05ea140c067813122a2005c03a830112ba03541858ef902060e1c17a810709160ebc29682d6820f16bc710410385ea103206ac1ff12ba3ac419e81590216044c014813304fe035424583af2266100206ac5af224501d60058051227a0bd428180cf026245442ee81ff049201d42a0802704be07e47588159002e04cc15a81a905be03bc0708447074a13241088e6e802f2a1400b8a8a819f002c4ae85f304c613a446f84cb067902ae8558a8480a3002c17a850303fe257402880ab01b6178418082550262454473580cf04160c2c77c827d02060354085838708ae0e74296821505ae16cc1b383f481ab04c40f38dfb1b0e034606a83c6819f002c02880ab0602033417a850303fe2574758833d02b2042c089847b0052193c217839d066a167c2d98607080212341cc40ab8156014600585ab00a23c9c17a850304ba04c42f085ab03fe3ac419e81592246033a028c5ab00160bd428181ff05c20144098915100ea07e475886170026056410b8aa1153a28f455185cd14d9014617085ab03fe002c4ae826309d20cf4185815102ae05640a1810b0226014401488df083636f46cb8e0f1982377472580d108da19e414b869103323952081c2e514d901c60988a0b00e2305a06fd1011541035616380de819f45440d28aa2819b0bd44ae811b021e0d02055c00b05ea140c398800b05ea140c0ff895d1d62185c19e810b022611ec3278ea3004e0e7417483be80eb0bd41df4041a2d20dd44e981bf15e9008e0658e848017002c088802280770b846db86b08047008c005803b0a5e141201dc00b0222008c83c80ab0016008c03a8041002a209c1ae803b07463c740678011027a045c185861509a23de4066835f0dae19e41fa8ed503aa249c846806722ca15ec2c48dcd1a36379c6558e1b1b0e385c70a829b032e19f2067c00b004602ac0208827002a01d478e83a307c60d74331847100aa0c1c3278209019a181c8de859501aa112406784fb1da9035629a84f71daa0312067c2c909ce34c47228e4b07563952066c67b0a6613dc76a83a68157008c83c800b0222002c7d785ab1e4e02aa05ecea91fc502ae00580231f5e010400a85ab0a1a19dc0bf80ab060e3882055c00b061a3ebc01180410b5601d408b88271e3a37d40558649048a216c10440ab9b7a04648008917031207946778275036d010603a800b1f5e008c0988523008101d6047802280d70b845508a3d14be48140d340698c0a180c062404b8bb624a201dc4830935008e005811100d2008c00a800b0a323a0c7a0882700ea012c01d80d51b3a05ec03580cd0156157c06781f31566) (ReplayFast.packedGroup 6 0x104003800905e6009c18586370655009e0058019000e009c10c800905e6026c0cf8085010202a405a835b05ce17841464027800e002c134862a800f0064005800900a2001c009804306d60da43698d4d0bf202842b3904507c2009c4d440438012001c7eb8c0700a2004c00c800b012a010c02b901f01160f8405d800b07a215e439c8609213a100205dc6491eba3dda02bc1e719ea16cc6cb9123138d010e60380e71fae004c179836902ca3d742c784ad007e0a3c144867500ae4274145400780a2006400580430bf21e5c004800b1a9a17e40508649180e2bac0f3836905e60c3c02f8cf5059e02ec7ae8c9b1d66073488680068177136c115404380160024179804321da14bc7eb8f5d1d3d010e05d86490016006404a857f00a2004c1358009180e030435187a50ed603241888043201a1722060c009180e006400582f30b1e10fc7eb40bb801201442fa803f0072006400580950d46004c1358c0705c202ea050c77f1e6902562b386010af101460048c070032002c1798d43030615ac028811b021e0d0404089a901cd01460048c07001600641798d430ad6129c0c1809b050e046c0cf80a921f23cac011913d00a1023666b882a80a33ea42d94023810204c200cc0230032004c7d840238032002c00482f31a86080c7d8401980120bcc011801900830c2c195913d0c6d009e040838e803301440098687004e0024603802300160bcc2f48571001e00e4023803f1e6a43b425a86d303ce006429b85c3081100661b585af0032170c020867a8007271c0014051a27a008a013c009180e002c011836906d60bcc193881f0bae17cc8bd87c7004e02e415a80512186050a013c2f31a8615bc0cf402380120bcc011802706160cac8f58636804f008c013808d002617a401f85e10e4102360048fd700160bcc6a184a71f5201647ae8d0e804f0024603802301ce3f5c013800b02b6176c004836b0f8e149429e80690bea369404a4023801600241798023008a0c2c046832a80eb3e0c81d82d6804700241ad800b0046009c7eb402386b6008a021c043158d014e6dd814c80a3030424a404395de2aec571804312c5008e1b585250a222dea005c00906c60024179800b00460114185913d023a17d431b801d01fe0cac7cc88590b0e0b12011c00905e63cbc01180130012002c1b482f300a2014c6a685f9023e159c822836b00ea322c4d48f83086a10e44d2805f05f638a203ac00905e60dac8ee832b1a9a301c1b48075024201c203ac2df1f2a03e2029c02300a20024603800b06d20bcc02985df20f2103440f85f306d619ec05c851b056a01d405087130eb60dcc4fa90fb178d02866ce873d0ea217ec2ea84bf0be101d686184410276197c3d587b30e7a1d7c25f897d13da3c245d5405380a2008c0098009180e002c1798ed10bba014c24580e30bd21034023803f2255014e2ee8009180e079c1b482f319ea377c07c8e0921f2450416f80ef1f6a142c066867b00320724891833280a322540054043890e274a011d13d0015006630e810680170024179800b0d0e037c00c8045061604742fa83170c6e0074195836b06d200cc2c3802301da0352011c3f5080d006606f800b00120bcc60380230462010c7c580510bc20062028c0090016037c01182f300863e2c60382e109fe01ac27080cf06a6084403a8db080871a1c2b386f1210d008e0048c0701be002c00982f300a2407c01185e107c20a3c04c836905cd008e00482f30016004c06f8051203e301c170804301f23e0c66b80d309fe008a021c0df00120bcc1b5903f0a220da4005801300a2407c60380a1041e14842aa800905e6002c06f8051180e0dac009901f207e02848e985110a420ae420581b50206138402180230422014a050c2e102460282028c6870de23a8c0284105863e3f5a06fc00b00120bcc06f80450616047431b80ff10b1037e00580130012301c06f85e11fae08d4735802783ce16ac0f2802681bf002c0098fb10012301c00580131da2037a005d1eb0015039e0428081015202d47f7408b9f063f04144400b82360024179813d0016022c32480e706160412073c00905e6002c1d6813d0952039c78e86a3011619241ad82e1023647840cf808101523cac7eb831f0175039e004813d0016022c324915f1cea0bcc2ec83ad0c0209dc11485b307ee046c0b884a90afe0d6c0f382e10266271c0738d3b072617ba045c11b021e0024179870122863c4c01e808b00be16cc35d84310391002e004835b027a079c170811b0b56002c7cc87011e2600f41068e0f198232344e3400b8b56046c00482f3095613140058cf502a9002e0058d3e827b00241ad811b05e60dac2878b7b0a5204f40fa91b300be16cc1de85490391050e2b48758827b0e0467a413184e6085c4154021803a008425c411f8bf235342cc859f0b460682029c5f90bc6040c27080430046014c628807f0295040e1c982a30eb10406245840081f3079c09989c701a635bc6bd82711b01038e071862881bf16ac1708dbd1bea383c6ee82710476034a06ac05f0b660522068c6c300bd0336038853b05be02dc22940bb99ae04cc0c0406580e60192038c0ad22b5002e79580b101d2002a013c9c71b2d002e8d683fe8013009c08880090016009c17a895d022e3e241ab8639067a01c410c8719095a00aa038c00b004e)) (q (ReplayFast.packedGroup 6 0xbe05891448037321c6cc8d7719a6006c6c740198bb20974662809d0132006404083c91bfe0e6403484170ba100b63388390804706f44f640219dfe001a00cc56d00dd00462558058801f40bc003400d8ce24322005c0e108a1002632e800780120d8c0058009000e044428c800d06b63372006c0070a323ebc006800905e60d6c007809f021a045c23c8019005a059c13d801103260a8417386d506a9006608682f30432015422b81091045004604f8519005a059c13d819305424274748844309f60e52007c0071f5e00241ad8519001a0bcc170800f0136004408c811708e2015436a8479045e127c00c820b061615e404a832b0c0e18241b58ddb1fa213642c88e81012e16cc67983f50f8a10041d286a31fb2365405540198012003411780071f5e1c7c1108578801f0034004800702220bcc007810d022e11c422e8479045e403c185871f044236fc78e400f800e002400682f3021a046408b847901ee0874004800d000e0464179810d022e11e4751810908e210bc088830d001e3e0c7ca80e905ad003e0038faf021a045c08c800d00120bcc23c80f7047e11c43518ea3073a10bc1ad84110b6610042398033001e40cc1a94011821a001a005c00906c639b400691bb00120da41b580070016004400c808302f20fe424d4019808a3b6410e801f0189002e00480071ede00342ec8f1d06b6247c7d791bb06d20dac28982f3061a043408b800b1bb6006476c8f95018a0c7c01185b309123f82005c20f08f6002a00cc009000e0dac179810d061a04647b7800d0bb23c741ad891f23760da46ed8ed91f2a031404080210c9e0064139886f10be268c37a40198b0e0072006c00906c6001c741802f001a0c2c0038117021a1464004811105e60d6c7bc8f99201e0dac257817900323e0c2328192803300240068007022e0c2c7bc8faf06b6006408c85ab041613fc01d402f801a0c2c0038117021a14647d78019001204441798e6d0e120ac200ccfc5000d00360048363000e002408c800d003200bc1b48191186a322c2ef827905b6143480f805d01ee1b4c0fb402f803200340048c07000e00bc286802d02ce135413d809f0542064c84e84fb088500be00c800d000e0024603816704f60a84173909d21c6110a00cc0071f5e001c006804b000e0024179810d022e003460380e7025e16ac00c807704b609ea006c0071f5e003400380090232301c17085ab09fe383c007c0cb240900360038faf011e002460382e1000e045c08885ab001e001c00482f30232045c086812f0c9e127c020817b001a00ba020c05b000d00ce33287ab0e7a1d6433883d4805f3ccc542400f8166003a00cc009000e04441798119022e0434186864f085e12e4032839d080a0ffc0748f94801f021405480b5016e35ac79580228017474c25b8e790bd9001e00483630012001c197835b05e600640058cdf026a003c575809b005e1584186919100660572017ccdf187a338a007c00700120b8c005400d9e661e9460c8c2d15c5002e004801905e6001c197802f1a9a002c645810b02260c341058219001a13c422e864f01ba156c87f400d80120bcc003832f06d60064017800b022a044c736830d0bf23534038853b134a0bec7ba84610281002e00c802f0bf2001c004800b0bce003c8f1800d0b460f6417e85b6801b17e400685b6801f00bc003800b0bce00241798011022a12e48a1800f1f3100be004801906d20bcc003832f06d601042ef810b02260c3410c8359005e41e4003800905e60cbc1b490950656053c0218411020216ba021c395072e02f2017c81f0be602e4841802e8083002c020820b1b2a010a020c00906b60064020812501c5010e270869b0f49010600c8009000e0d6c179800b0022179c0208043097218a405e4043822a001a020c45b0011009e1de861b1c5100760408133011900660048007065e0d6c1798019003a337c09a809b0082009c2b0830d232200cc71240418f8e14942da401d80320024003835b0016007401382190436042c22e8085016a0142007c00f0995009e00480070032002c08a835b065e0bcc0898f791aae0cac013814f05c213fc7ec806a804f159c8af401d80160064004800706b60bcc01382190436045408584ed003a0104118803320ba09b4021841100a23e32021c5bd0d750106004810b043608641ad82f305960da480f85e1219a11ec2b184ca803b001c0048027022a002c00c821909da0bcc020803320ba161c327849f003a1a8c79986db0f76282c5bb874f0be100762c58009065e0d6c00e867b0a960ca40ae4041800e0024013810b022a002c10d821900320cbc1ad82f306560da41cd901f008601440204043800e002408a82f3065e042c00c832b029e0da42d9836b0b0643742c4842f00420fd42004041821611ec265839d0b3d009e0058007022a044c7cc8ea30bce002a00ec00905e6161c2d9864f0042049a00cc0070b5600241978e20801700246718007800e0d8c0044007801600241798019000e0d6c0138329063e010c64585df061a086c02085f5023a161c00e8c5e8083350c25384c70b26161c7bb8052804f001c00482f30016006411780430082086c0138f8b0616015c2fa811d062e04da02bc22f04620bcc04d819f00a317848664043800e30f4020c009020a001a013c5db0149001e00482f3000e) (ReplayFast.packedGroup 6 0x1e2024c0490a5a0e7437c8f3b00f902060168add043608645eb8a7f000e238419d83050096265c0d680630f06304a03fc667000d01e64cb8a7f000e37f42d28bd71b761caa03bc045004201ce003805506762eac5948a7f1c56425c608802d15ba086c0398077182a0b1c0b5904c80ef3b8c003407394fe265c5eb807300c63262016c02d17560d6c0168bab00ee1e8c338835716dd01de0168bab16521eb472f83c1182d01c67718014805b001c0388c150cce29fc15d802d165209bc2d08c11212e084441e913880e341cc306836f04de0b841608c6514fe19bc605863f005a2ca403887ef180a3d2438a86ff06761fec4cb40718cda304c2f1860101263042037c1bb140d00b6016806f182a19c4839406f8ce2001c53f86691d563042016c36316dd006653f801916de19c43dd86fb22aa00845944019805a0084594800708aa304c53f8bab003230542f282c7014500b62bd8a071d622eac003836523a20cec11c8b29132e079c84b81bb1aed00665d591d11652015419d89970bbe00640168b6e80330064609866d1d6a3a140dd82b50322281a036c45f07e61eda035c997037e24ca022c3c1000d00960228938803b155c77f800f0cce19ac000801d09ba138c2598f7e803b0074649866b004a12c426f815303460c7409c40699b1e321c1f48d9280b7015402bc33100950156335800680970cec000403d87f600f2022c6f7037a1c9c5e24043929625040228163125d009e26b87b6803f475488187a5074a082c3c085c0803b1624842401b808600744ab400d80021694183800319c200347ca83fd07f602bc00d812b2235007616382bb12c1006e01c86870026150c2fa834f0ae2172c03a400d860e000c670830b0002169c2d2833910b60d941b3803f003a007c88d803f003a079c009868707c604cc4e383f508021ce400684390ae203c4034801a803f0d9c1b282e100b2006483c8900803b0d8409584010a22003600986870e723d042b840038672007c001830b060e000419c800d004e00744a089470a2e252200ec5a50b4e007442d813280870afc15d8982804f16942d3801d007e216c09985191d063a047a080271e3a335c21b843b080100fe1ce8252801b00042d283070006144c01f830b0672012c006818d082900367b7810d00aa10041d28e830086247c66b8a39001a28aa025c0010b4a000c19c830b1ede216c48f8132807f0fc41ce9111005f10042a8846b2359000e19c8003003f3e540369192800700042d2868704a6004c11b8f590616169c19c83e3003e000c20084731fe600bc099804a805f079c3438253002608dc09989c700ae15c480f85f5007e0a2401740578266015c02d801a80af1814356813300ae016e21a8f4080af424c017c13f004d000e0f38687002608dc39c85710de23d042ec84390852014c8498ed1000617442f18133005d014e83482a5015a0b9a017c9c700a5007e00085a50d0e004c18381251d46193c66d8570800704cc09f89bd146a28b451586c51451000600a833d0cce005419e80031dca000408c8cf506160c1c8d1801f00be00bc2c68e2900ae480c88d919480af33d408c91a31c52043400a80571edd00be02f81192346045c0868cf5002a00bc09985191d063a0488d8f4119ba11c407d8e290b3e10dc73b8cd7004e24f2017c1192346043467a80151ede144c017805788fe124421b839900ab05a467981cb06923e3a021c5131e82021478e812d03660d94189402f8a8e38a200fc001002a0cf40018ee5003b3a0c170400199ea0c2c0018015067a000400f80b5046602a40428ee505ce0072000c015067a199c00a833d00063b9467a830b060e015c087811b08f6193c2df86c9098a12ac8e6805f0002079c02d80430a060c040ff802f1f4204cc4e3803a805f38a475383d9005e0b5a021c0151dca043c08d847b0b7e0154087811b08f633d432784c5095638a42c6858907b2010c33d405ba1ca0a04714858d0e3d000600183070616015c02f810f023611ec32784ab098613143648cf5002a016c2a985591f42124429583f9045a000202dc3c507b201447144057802a0cf40018ee519ea0c2c18380130d0e468c02b81e700be016c7d0803b138e439482f813280af005419e8003060e0c2c7ac805723461a1c67a836506ce46ec062849101a1015e8d1868700263b9467a801500ae079c02f805b1f42480c01d89c71f1e44d474a90550265016e0f38e29070a16341ec89c7026601660618f6080af468c3438ee519ea005402f85111e823a5c33b82e100b211cc21b8051024a3a8c327858700ae04cc09f835080b338a402c8ea705ad000e18580028077362c6c783e7190d009e51b8a33145228b414e8a2a8007000c89e806a800701ac7d7805f00d600541838cf5059e1a1c00983dd046e01bc03881e7077a016c013803b1f3e10d4099800280e301ac02f82cf0d0e0f7467a8307077a016c01386211d1619ea037c68707ba33d418385df077a016c35086270521019656880bf00c901ae2d680150cce0cf2032c0eb05cd017662990d480b7377c71440599e3239f202bc133127a250c34c895280ab480c7c780711d29014e49e894300fe254a028c3490a9e04b2025c9c7129a01e44a14045927e250c4a0892f053e2532021c46f1ee501064a9893d0582250a01dc1a90c4e0f7a019d0130cf5))) (q (q (ReplayFast.packedGroup 6 0xad40058c5d0ec21e8c42a87130e7e146c3558e9f0e0d002e03283e101fa14c412e82570b8e10f2002c0070cd60ce400180151dfe199c00085a510b6001418583071f6e036400683cd0266002633b850b003a0b84004862500a5002600e82e1054e434422682d70016014a002c0070cd60ce448f8eff0cce00042d2885b061604ca001c0071d0619ac19c8fc522363c7428c82c3003a3a0448f801502323bfc33380010b4a216c1f1830b060e043408b80030056012407a83cd0052434401981ef04121c7c01e85390ab6326c036800505ae0a4c0c68019003604cc004401b8266225c8408c7d01ae006c2b9876d0e8637ac1388058803700d40ca807b003634ac63c8d270896013200dc19500f6013c0a280f3197232dc1c58b10803331fc0048d8b0f9e364c6808c871b2237c469d80350896066c0264015800e3bfc33380010b4a216c335833907e20c2c1838f5d008e0ed40068acf193a326c08e8e830a32446c7e282c31e3a082425640059d063f140024001805e001c333805f1dfe19ac0008323067200541778cf5003a0c1c7ae810d005a006471484e300ba1274740911b012e45c4679401981360c8c2c48026800b001c33583391dfe00141b64015800e199c00e85ad0062001c335833903ce3bfc0008667003a0c8c02f801900ce0c2c1838cf5005a089c07f80150026008c0128043003e0ad4032801a80470e14872849d20aa31fa00cc0070cce017c018866b00c60ce40f38eff00020c1c67a802d044e00546438caf0752008c00c4031800e19ac19c81e71dfe000433389c700be00bc1838cf5005a089c01d84d720c500be0038c55003b001c306807100aa0cec19880451f5e01fc2d385a10002017c42d86d3003a079c01789c7009601046b78d811aee0a5c02880370062334a028c0691fa60e12020c00700aa0cec0388faf00fe0cc42d38001003a079c01789c70096002402f80450c1a40ec30d8041087a0aac89e83e1190e35bc6c08d7b00c20b3413882bc8083001c02a8331067601fc2d380010c361a541b2895d090100762d385250f8e186c00e402f800e01fc2d3805f00aa0cc419d800100e2014402d8627005e0bd4020802d1c51016e0038055066201fc2d0885b008a04cc028c00700aa0cec03f85a719e9012e003807f0b4e017c02a8331067601c4313802f1bc201a417a804080930bbc6ed404586160152011c1c10045010e035897c8083001c02a833106760004369839d1dca0f6a017c61d054a10f2016c30706620cec8d1913d002a089c2d6401f88ea24744524015894e016a004c0150012255401791d1127e00b402089510cda157c00f8673127a001438681c7128101067e28014805f005410591031f8d00b60178faf002b010400a8ee5000d0056003894f008a017c00a89430082010c4a3892f0fb600b44a68017014e2522016c3a923aa029c4a8894922f617cc4a5867b0946146c01640459dc6010600383c1005e271c0f3894318ba3ad2017c007005e0084092894b0cde0dbc736851100820122021c00912aa19ac022805704a2011402b84a70662005433383250b5a29f402182f5044d011600489551dc60084786894f0a2a3c4c74b91cd127a176477d8950805f0f044a14021809629ac022805100de01cc4e5884b00ea043c08d802105ea3e2403b8a91005e2a242538d4308f200ac687407780420bd403a811b021e0024551806f109616fc23d8c548043012c5358045149a01444a98021152e01cc4e58a5d053a1b1454481dd152101d6541806f00be008454b8051009629ac03981e7139606fc16783a90982316c818407380e604444a9407380422a5c0258a6b038201cc88d8a5c80e719c475a406f80e600245518fa9150619ac0379189152101ce010804b00a229ac54b8953038201145268f45151204a414e8a5d1a02446c0f34051801240bc551404b80120f04551404580123bfc551402f80420d2c54b4021800e003c010884b002e0144288884b008a0084526800f12a6005c544804b0cd62d3c78684150912146c29581e31dbe03945418307076a00ba028c0010cd500f601e8074805712c4015404b80aa01144258073149a0494548866f000e1c2c54484a500f2074c02580771e1a1a340288a9b0c8e04ac176808080f301e40398a4d1096001c3858a890cb6049454884a500fa3c342bb8a9b0aba1b74040c36514b901f6039800710961c2c02540798dfa01de4258073000e1c2c5448a4d0a260cec0258953025a477c295852914ba0d941c6831880e70cc4003406f8a5e3d748ff404180360102032c5e102ce10b41484059946a34dc51840498ce640cc38d847306860dea016c0c7225100660038eff008a23840168add009230542ef800708c630440168add0032082c0394049805a2b745d58a7f058e13d45b78049041601cc06d807680932eac53f82c709ea2dbc17a860d009201640168add000e0c3403c833b1f82265c032806f00fa10241d2800b198a4754609407d854a4272037c60d175629fc0168add17ae468c87280631d2201bc644407980b200b456e800705ea0c3400c833b18223f0400685a5044e12c45eb91a321ca38a46498027804e19ea024c02d15ba2eac53f82c709ea2dbc024809100ef051c6094049805a2b745d58a7f058e13d45b78007041601dc03f85a517ae0bd40408049065a) (ReplayFast.packedGroup 2 0x2644380110a2a3d042104005800e19ac00a86670002169400e8307000a221c7d48cbb007e100423e808900650016003866b0672000c0f38005060e0c2c4e3801d0042005433380010b4a3bfc06c800d079a00240058d81003245cc51b4009923e002200cc0070cd60ce400e80210cce3bfc00683070616)) (q (ReplayFast.packedGroup 1 0x75c06c8016800701540038331001e0032000c007205e001c3358f5d000e19ac00286671dfe000c00083f7007a021c00a911d001200e4009867f0019) (ReplayFast.packedGroup 0 0x1c000805500060c942dd80568007001c333800700aa0cc4000800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28819 : (runProg 6 (evenMask 217) (s28819,get4 s28819 0) p28819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h52 h54 h64 h74 h84 h90 h94 h95 h102 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28819 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4998,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1866 u108 108),Z5703,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2862 127),(R Z7710 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5153 u84 84),Z1106,Z1106⟩,⟨(R u102 Z2059 102),Z6780,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z4616,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u125 125),(R (R Z7198 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3579⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4834,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1640 95),Z5561,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2637 u52 52),(R (R Z7440 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,Z5049,Z922,Z922⟩,⟨Z1923,Z5793,Z1923,Z1923⟩,⟨Z2916,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z294,Z4412,Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5188 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z6829 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z496,Z4700,Z496,Z496⟩,⟨(R u95 Z1373 95),Z5449,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u127 Z2430 127),(R Z7270 u52 52),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3642⟩,⟨⟨(R u71 Z733 71),Z4872,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5594,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,(R (R Z7497 u44 44) u108 108),Z2697,Z2697⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4170 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5090 u84 84),Z982,Z982⟩,⟨(R u102 Z1973 102),Z5835,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2945 57),(R Z7825 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4476,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5239,Z1197,Z1197⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,Z3439⟩,⟨⟨Z545,(R Z4754 u84 84),Z545,Z545⟩,⟨(R (R Z1469 u30 30) u31 31),Z5486,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7309,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3712⟩,⟨⟨Z777,(R Z4907 u84 84),Z777,Z777⟩,⟨Z1779,Z5630,Z1779,Z1779⟩,⟨(R Z2744 u54 54),(R Z7576 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3876⟩⟩,⟨⟨⟨Z159,Z4218,Z159,Z159⟩,⟨Z1062,(R Z5115 u84 84),Z1062,Z1062⟩,⟨(R u71 Z2012 71),(R Z6443 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4564,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),Z5274,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2239 u108 108) u123 123),(R (R Z6988 u44 44) u108 108),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3509⟩,⟨⟨Z605,Z4781,Z605,Z605⟩,⟨(R u95 Z1591 95),Z5523,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 (R u50 Z2515 50) 57),(R (R Z7388 u44 44) u108 108),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3763⟩,⟨⟨Z804,Z4969,Z804,Z804⟩,⟨Z1817,Z5672,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7633 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5017,Z859,Z859⟩,⟨(R Z1870 u108 108),Z5759,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u127 Z2869 127),(R (R Z7719 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5162 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2067 102),(R Z6791 u52 52),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3335⟩,⟨⟨(R u65 Z431 65),Z4638,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5428,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u126 Z2380 126),Z7204,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3594⟩,⟨⟨(R u74 Z683 74),Z4841,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u1 Z1663 1),Z5568,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,(R (R Z7451 u28 28) u52 52),Z2645,Z2645⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R Z5058 u84 84),Z940,Z940⟩,⟨(R u102 Z1955 102),Z5808,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2925 u128 128),(R (R Z7799 u44 44) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4424,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨Z503,Z4712,Z503,Z503⟩,⟨(R u95 Z1384 95),Z5466,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u127 Z2435 127),(R Z7281 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),Z4880,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u50 Z1726 50),Z5609,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2713 u114 114),(R (R Z7508 u44 44) u108 108),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4178 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5097 u84 84),Z1023,Z1023⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R (R Z7833 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4483,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1201,Z5248,Z1201,Z1201⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6913 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3454⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4759 u84 84),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1484 95),Z5499,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2482,Z7332,Z2482,Z2482⟩,Z3718⟩,⟨⟨Z783,(R Z4917 u84 84),Z783,Z783⟩,⟨Z1790,Z5643,Z1790,Z1790⟩,⟨Z2761,(R Z7586 u52 52),Z2761,Z2761⟩,Z3881⟩⟩,⟨⟨⟨Z164,Z4244,Z164,Z164⟩,⟨Z1073,(R Z5123 u84 84),Z1073,Z1073⟩,⟨(R u71 Z2019 71),(R Z6527 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z367 71),Z4576,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1234 u84 84),Z5285,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2316 u46 46),Z7017,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3521⟩,⟨⟨Z629,Z4806,Z629,Z629⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5529,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2547 121),Z7398,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3778⟩,⟨⟨Z808,Z4977,Z808,Z808⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,⟨Z2838,(R (R Z7650 u28 28) u52 52),Z2838,Z2838⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z877 50),Z5027,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R Z1893 u38 38),Z5769,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7729 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4370,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u94 94),(R Z5169 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z2071 102),(R Z6804 u52 52),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3351⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4654,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨Z1355,Z5436,Z1355,Z1355⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z7228 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3614⟩,⟨⟨(R u74 Z696 74),Z4847,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,(R (R Z7475 u44 44) u108 108),Z2652,Z2652⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4136 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R Z5063 u84 84),Z961,Z961⟩,⟨(R u102 Z1962 102),Z5814,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2930 u128 128),(R Z7810 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4442,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z5218,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),(R Z6861 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425⟩,⟨⟨Z515,Z4739,Z515,Z515⟩,⟨(R u90 Z1424 90),Z5471,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2440,(R (R (R Z7288 u44 44) u52 52) u108 108),Z2440,Z2440⟩,Z3665⟩,⟨⟨(R u71 Z749 71),Z4887,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R Z2717 u84 84),(R (R Z7518 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4194,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5102 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5869,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7844 u44 44) u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4498,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5253,Z1210,Z1210⟩,⟨Z2209,Z6933,Z2209,Z2209⟩,Z3472⟩,⟨⟨(R u74 Z575 74),(R Z4764 u84 84),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u95 Z1580 95),Z5504,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7342,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3735⟩,⟨⟨Z796,Z4933,Z796,Z796⟩,⟨Z1799,Z5648,Z1799,Z1799⟩,⟨(R Z2769 u125 125),(R (R Z7608 u44 44) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3939⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4316,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1077,(R Z5129 u84 84),Z1077,Z1077⟩,⟨Z2024,(R (R Z6699 u44 44) u108 108),Z2024,Z2024⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z386,Z4590,Z386,Z386⟩,⟨(R u57 Z1251 57),Z5294,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2322,(R (R Z7033 u44 44) u108 108),Z2322,Z2322⟩,Z3528⟩,⟨⟨Z646,Z4816,Z646,Z646⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5546,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R Z2556 u114 114),(R Z7409 u52 52),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3784⟩,⟨⟨(R u1 Z814 1),Z4987,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1847,Z5685,Z1847,Z1847⟩,⟨Z2852,(R (R Z7674 u44 44) u108 108),Z2852,Z2852⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),Z5039,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1902 102),Z5781,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2905,(R (R Z7757 u28 28) u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u102 Z289 102),Z4403,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,(R (R Z6814 u44 44) u108 108),Z2075,Z2075⟩,Z3357⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4666,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1365 u28 28),Z5441,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7246 u52 52),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3618⟩,⟨⟨(R u7 Z714 7),Z4864,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5589,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u123 123),(R (R Z7485 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3832⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4154 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z968 u84 84),(R Z5068 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1968 102),Z5829,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2941 57),Z7818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4456,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,Z5232,Z1189,Z1189⟩,⟨Z2131,(R (R Z6874 u44 44) u108 108),Z2131,Z2131⟩,Z3432⟩,⟨⟨Z540,Z4748,Z540,Z540⟩,⟨(R u90 Z1433 90),Z5478,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u127 Z2446 127),Z7300,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3691⟩,⟨⟨Z769,Z4899,Z769,Z769⟩,⟨(R Z1762 u114 114),Z5623,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2735,(R (R Z7557 u44 44) u108 108),Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4206,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z5108 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R Z6255 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),Z4506,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5268,Z1223,Z1223⟩,⟨Z2230,(R Z6957 u52 52),Z2230,Z2230⟩,Z3500⟩,⟨⟨(R u74 Z586 74),Z4772,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u95 Z1585 95),Z5517,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7370,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3756⟩,⟨⟨Z800,Z4962,Z800,Z800⟩,⟨Z1813,Z5667,Z1813,Z1813⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7625 u52 52),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4330,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5136 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),(R (R Z6760 u44 44) u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4606,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5307,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,(R (R Z7184 u44 44) u108 108),Z2336,Z2336⟩,Z3547⟩,⟨⟨Z651,Z4824,Z651,Z651⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5551,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z7421 u52 52),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3792⟩,⟨⟨(R u65 Z843 65),Z4993,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,Z5691,Z1856,Z1856⟩,⟨(R u127 Z2856 127),(R Z7690 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4062,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4999,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1867,Z5705,Z1867,Z1867⟩,⟨(R u127 Z2865 127),Z7713,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4352,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5154 u84 84),Z1108,Z1108⟩,⟨Z2061,Z6782,Z2061,Z2061⟩,Z3326⟩,⟨⟨(R u65 Z427 65),Z4631,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u125 125),Z7199,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4835,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1649,Z5562,Z1649,Z1649⟩,⟨Z2640,(R Z7442 u52 52),Z2640,Z2640⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z5051,Z926,Z926⟩,⟨(R u102 Z1952 102),Z5794,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2917,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z305 7),Z4414,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5190 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z6835 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z497,Z4702,Z497,Z497⟩,⟨(R u95 Z1378 95),Z5450,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2432,(R (R Z7274 u44 44) u108 108),Z2432,Z2432⟩,Z3644⟩,⟨⟨(R u71 Z736 71),Z4874,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5595,Z1706,Z1706⟩,⟨Z2698,(R Z7499 u52 52),Z2698,Z2698⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5092 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u102 Z1974 102),Z5845,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u57 Z2946 57),(R (R Z7827 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4478,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,Z5240,Z1198,Z1198⟩,⟨(R u74 Z2169 74),(R (R Z6880 u44 44) u108 108),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3446⟩,⟨⟨Z546,(R Z4755 u84 84),Z546,Z546⟩,⟨(R (R Z1470 u30 30) u31 31),Z5490,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7320,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩,⟨⟨Z778,(R Z4908 u84 84),Z778,Z778⟩,⟨Z1782,Z5634,Z1782,Z1782⟩,⟨Z2748,(R Z7578 u28 28),Z2748,Z2748⟩,Z3877⟩⟩,⟨⟨⟨Z161,Z4220,Z161,Z161⟩,⟨Z1067,(R Z5117 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R Z6455 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),Z5275,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6990 u52 52),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3512⟩,⟨⟨Z609,Z4782,Z609,Z609⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5524,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u57 (R u50 Z2516 50) 57),(R (R Z7392 u44 44) u108 108),(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3764⟩,⟨⟨Z805,Z4971,Z805,Z805⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨Z2825,(R (R Z7639 u44 44) u108 108),Z2825,Z2825⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4073,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨Z1871,Z5761,Z1871,Z1871⟩,⟨Z2874,(R (R Z7723 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨Z261,Z4360,Z261,Z261⟩,⟨(R Z1124 u94 94),(R Z5163 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z2068 102),Z6794,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3337⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4640,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5429,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z7211 u44 44) u108 108),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3595⟩,⟨⟨(R u74 Z685 74),Z4842,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u1 Z1666 1),Z5569,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R (R Z7464 u44 44) u108 108),Z2646,Z2646⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5059 u84 84),Z941,Z941⟩,⟨(R u102 Z1956 102),Z5809,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2926 u128 128),(R Z7801 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4430,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5213,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2117 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z509,Z4716,Z509,Z509⟩,⟨(R Z1391 u123 123),Z5468,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 Z2437 127),(R (R Z7283 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4881,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u50 Z1732 50),Z5610,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z7510 u52 52),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3859⟩⟩,⟨⟨⟨Z88,(R Z4180 u84 84),Z88,Z88⟩,⟨Z1028,(R Z5098 u84 84),Z1028,Z1028⟩,⟨(R u7 Z1981 7),Z5863,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4484,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1203,Z5249,Z1203,Z1203⟩,⟨Z2189,(R Z6915 u52 52),Z2189,Z2189⟩,Z3456⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4760 u84 84),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u95 Z1485 95),Z5500,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2484,Z7336,Z2484,Z2484⟩,Z3719⟩,⟨⟨Z788,(R Z4918 u84 84),Z788,Z788⟩,⟨Z1794,Z5644,Z1794,Z1794⟩,⟨Z2764,Z7587,Z2764,Z2764⟩,Z3895⟩⟩,⟨⟨⟨Z185,Z4245,Z185,Z185⟩,⟨Z1074,(R Z5124 u84 84),Z1074,Z1074⟩,⟨(R u71 Z2021 71),(R (R (R Z6555 u28 28) u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4580,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R (R Z7018 u44 44) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3522⟩,⟨⟨Z631,Z4809,Z631,Z631⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5530,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2548 121),Z7399,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3780⟩,⟨⟨Z809,Z4979,Z809,Z809⟩,⟨Z1831,Z5682,Z1831,Z1831⟩,⟨Z2848,(R (R Z7663 u44 44) u108 108),Z2848,Z2848⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z880 50),Z5032,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R Z1894 u38 38),Z5770,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z271 u38 38),Z4386,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1129,(R Z5170 u84 84),Z1129,Z1129⟩,⟨(R u102 Z2072 102),Z6806,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3352⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4655,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5438,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u126 Z2390 126),(R (R Z7234 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3615⟩,⟨⟨(R Z702 u94 94),Z4859,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1692 65),Z5582,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R (R Z7479 u44 44) u108 108),Z2655,Z2655⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4138 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5064 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1963 102),Z5819,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2938 57),(R (R Z7812 u44 44) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4450,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5220,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2125 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3427⟩,⟨⟨Z518,Z4741,Z518,Z518⟩,⟨Z1427,Z5474,Z1427,Z1427⟩,⟨(R u127 Z2441 127),(R (R Z7289 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3670⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4894,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1743 102),Z5617,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2718 u84 84) u114 114),(R Z7520 u52 52),(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z5103 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z6015 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z7845 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4500,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5254,Z1212,Z1212⟩,⟨(R Z2210 u44 44),(R (R Z6942 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3489⟩,⟨⟨Z578,(R Z4765 u84 84),Z578,Z578⟩,⟨(R u95 Z1581 95),Z5506,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z7349 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3737⟩,⟨⟨Z797,Z4935,Z797,Z797⟩,⟨Z1802,Z5650,Z1802,Z1802⟩,⟨(R Z2770 u125 125),(R (R Z7614 u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3947⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4318,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1079,(R Z5130 u84 84),Z1079,Z1079⟩,⟨Z2030,Z6716,Z2030,Z2030⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4594,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5295,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2323,Z7174,Z2323,Z2323⟩,Z3531⟩,⟨⟨Z647,Z4818,Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5547,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7412,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u1 Z817 1),Z4988,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z5688,Z1850,Z1850⟩,⟨(R u127 Z2853 127),(R (R Z7678 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z907 90),Z5040,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1903 102),Z5783,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2910,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u102 Z291 102),Z4406,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),(R Z5184 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R Z6816 u52 52),Z2076,Z2076⟩,Z3372⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4695,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5444,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2401,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2401,Z2401⟩,Z3619⟩,⟨⟨(R u7 Z716 7),Z4865,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5590,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),Z7489,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4158 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,(R Z5069 u84 84),Z971,Z971⟩,⟨(R u102 Z1969 102),Z5830,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2942 57),(R (R Z7819 u44 44) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4458,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨Z2136,Z6875,Z2136,Z2136⟩,Z3433⟩,⟨⟨Z541,Z4749,Z541,Z541⟩,⟨(R u90 Z1436 90),Z5479,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2449,(R (R Z7303 u44 44) u108 108),Z2449,Z2449⟩,Z3707⟩,⟨⟨Z770,Z4901,Z770,Z770⟩,⟨Z1765,Z5625,Z1765,Z1765⟩,⟨(R Z2740 u54 54),(R Z7559 u52 52),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4208,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z5111 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6319,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),Z4508,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5269,Z1224,Z1224⟩,⟨Z2233,Z6976,Z2233,Z2233⟩,Z3501⟩,⟨⟨Z589,Z4774,Z589,Z589⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5518,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2507,Z7377,Z2507,Z2507⟩,Z3759⟩,⟨⟨Z801,Z4963,Z801,Z801⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨(R u126 Z2807 126),(R (R Z7627 u44 44) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4332,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5148 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,Z6765,Z2055,Z2055⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4610,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1274 121),Z5308,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,(R Z7186 u52 52),Z2339,Z2339⟩,Z3572⟩,⟨⟨Z652,Z4826,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5556,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z7430 u44 44) u108 108),Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,Z5698,Z1860,Z1860⟩,⟨Z2857,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2857,Z2857⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u108 108),Z5754,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2866 127),(R (R Z7714 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4354,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5155 u84 84),Z1109,Z1109⟩,⟨Z2062,(R Z6783 u28 28),Z2062,Z2062⟩,Z3328⟩,⟨⟨(R u65 Z428 65),Z4634,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1316 90),Z5426,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2347 u125 125),(R Z7200 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3591⟩,⟨⟨(R u74 Z679 74),Z4836,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5563,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2642,(R Z7446 u28 28),Z2642,Z2642⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,Z5052,Z932,Z932⟩,⟨(R u102 Z1953 102),Z5798,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2920,(R (R Z7768 u28 28) u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5208,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2095 57),Z6836,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨Z499,Z4704,Z499,Z499⟩,⟨(R u95 Z1379 95),Z5451,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u127 Z2433 127),(R Z7276 u52 52),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3645⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4876,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2700,Z7501,Z2700,Z2700⟩,Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4174 u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5094 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u102 Z1975 102),Z5847,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z2947 57),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4481,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1199,Z5243,Z1199,Z1199⟩,⟨(R u74 Z2171 74),(R Z6881 u52 52),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3451⟩,⟨⟨Z551,(R Z4756 u84 84),Z551,Z551⟩,⟨(R (R Z1471 u30 30) u31 31),Z5491,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7321,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3715⟩,⟨⟨Z779,(R Z4909 u84 84),Z779,Z779⟩,⟨Z1787,Z5635,Z1787,Z1787⟩,⟨Z2749,Z7581,Z2749,Z2749⟩,Z3878⟩⟩,⟨⟨⟨Z162,Z4222,Z162,Z162⟩,⟨Z1070,(R Z5119 u84 84),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R Z6495 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5282,Z1232,Z1232⟩,⟨(R Z2241 u123 123),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3515⟩,⟨⟨Z625,Z4801,Z625,Z625⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5525,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u57 Z2518 57),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨Z806,Z4975,Z806,Z806⟩,⟨Z1819,Z5677,Z1819,Z1819⟩,⟨Z2826,(R Z7641 u52 52),Z2826,Z2826⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u50 Z868 50),Z5025,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨Z2878,(R (R Z7727 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z268,Z4362,Z268,Z268⟩,⟨(R Z1126 u94 94),(R Z5165 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z2069 102),(R Z6796 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3339⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4642,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5431,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),(R (R Z7223 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3596⟩,⟨⟨(R u74 Z689 74),Z4845,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1668 1),Z5570,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,Z7469,Z2649,Z2649⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4130 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z956,(R Z5060 u84 84),Z956,Z956⟩,⟨(R u102 Z1959 102),Z5811,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2928 u128 128),(R (R Z7804 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4434,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z5215,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨Z512,Z4722,Z512,Z512⟩,⟨(R u90 Z1421 90),Z5469,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2438,(R Z7285 u52 52),Z2438,Z2438⟩,Z3653⟩,⟨⟨(R u71 Z746 71),Z4885,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u38 38),Z5613,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2715 u84 84) u114 114),Z7511,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5099 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1984 7),Z5864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R (R Z7839 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4486,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,Z5250,Z1205,Z1205⟩,⟨Z2204,Z6918,Z2204,Z2204⟩,Z3458⟩,⟨⟨(R u74 Z573 74),(R Z4761 u84 84),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u95 Z1487 95),Z5501,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2489,Z7337,Z2489,Z2489⟩,Z3722⟩,⟨⟨Z790,(R Z4919 u84 84),Z790,Z790⟩,⟨Z1796,Z5645,Z1796,Z1796⟩,⟨(R Z2766 u125 125),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3902 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4246,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1075,(R Z5125 u84 84),Z1075,Z1075⟩,⟨(R u71 Z2022 71),(R (R Z6675 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z369 71),Z4582,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u46 46),(R (R Z7027 u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3525⟩,⟨⟨Z635,Z4811,Z635,Z635⟩,⟨(R u95 Z1600 95),Z5543,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2550 121),Z7400,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3782⟩,⟨⟨Z810,Z4981,Z810,Z810⟩,⟨(R (R Z1844 u44 44) u52 52),Z5683,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2850 u63 63),Z7668,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z883 50),Z5034,(R u50 Z883 50),(R u50 Z883 50)⟩,⟨(R u102 Z1899 102),Z5771,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z285,Z4392,Z285,Z285⟩,⟨(R u7 Z1132 7),(R Z5174 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2073,(R Z6808 u28 28),Z2073,Z2073⟩,Z3353⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4658,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5439,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7236 u52 52),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3616⟩,⟨⟨(R u7 Z707 7),Z4860,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5584,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R (R Z7483 u44 44) u108 108),Z2658,Z2658⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1965 102),Z5820,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2939 57),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4451,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5223,Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R Z6867 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428⟩,⟨⟨Z529,Z4744,Z529,Z529⟩,⟨Z1430,Z5476,Z1430,Z1430⟩,⟨(R u127 Z2443 127),(R Z7292 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3689⟩,⟨⟨Z758,Z4896,Z758,Z758⟩,⟨(R u102 Z1749 102),Z5620,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2719,(R (R Z7529 u28 28) u52 52),Z2719,Z2719⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4200,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5105 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6191,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4502,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,Z5255,Z1217,Z1217⟩,⟨(R Z2212 u44 44),Z6947,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3491⟩,⟨⟨(R u74 Z583 74),(R Z4766 u84 84),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u95 Z1582 95),Z5509,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2504 u128 128),(R Z7351 u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3738⟩,⟨⟨Z798,Z4954,Z798,Z798⟩,⟨Z1805,Z5664,Z1805,Z1805⟩,⟨(R Z2771 u125 125),(R (R Z7619 u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3955⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4321,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,(R Z5134 u84 84),Z1082,Z1082⟩,⟨Z2047,(R (R Z6727 u44 44) u108 108),Z2047,Z2047⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z402 1),Z4602,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5296,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2332,Z7176,Z2332,Z2332⟩,Z3534⟩,⟨⟨Z649,Z4819,Z649,Z649⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5548,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R Z7413 u28 28),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,Z5689,Z1851,Z1851⟩,⟨Z2854,(R (R (R Z7683 u44 44) u52 52) u108 108),Z2854,Z2854⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5047,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u102 Z1905 102),Z5784,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2911,(R Z7762 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u102 Z292 102),Z4408,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1145 7),(R Z5185 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2081,Z6818,Z2081,Z2081⟩,Z3373⟩,⟨⟨(R u74 Z488 74),Z4696,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1370,Z5446,Z1370,Z1370⟩,⟨Z2402,(R Z7256 u28 28),Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5591,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u123 123),(R Z7491 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨(R u102 Z1971 102),Z5832,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u57 Z2943 57),Z7822,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4462,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1194,Z5235,Z1194,Z1194⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6876 u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3434⟩,⟨⟨Z543,(R Z4751 u84 84),Z543,Z543⟩,⟨(R Z1445 u84 84),Z5481,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2454,Z7306,Z2454,Z2454⟩,Z3708⟩,⟨⟨Z771,(R Z4904 u84 84),Z771,Z771⟩,⟨Z1771,Z5628,Z1771,Z1771⟩,⟨(R Z2741 u54 54),(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4214,Z141,Z141⟩,⟨Z1058,(R Z5112 u84 84),Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R (R Z6335 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3071⟩,⟨⟨(R u71 Z361 71),Z4554,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5270,Z1228,Z1228⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z6978 u44 44) u108 108),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3505⟩,⟨⟨(R Z597 u108 108),Z4777,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5519,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R (R Z7379 u44 44) u108 108),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3760⟩,⟨⟨Z802,Z4964,Z802,Z802⟩,⟨Z1815,Z5669,Z1815,Z1815⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z7628 u44 44) u52 52) u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4334,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5149 u84 84),Z1103,Z1103⟩,⟨(R u102 Z2057 102),(R (R Z6775 u44 44) u108 108),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3318⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4612,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z7187,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3574⟩,⟨⟨Z654,Z4828,Z654,Z654⟩,⟨(R u95 Z1637 95),Z5557,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2632,(R Z7434 u28 28),Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z5699,Z1863,Z1863⟩,⟨(R u127 Z2859 127),(R (R Z7695 u28 28) u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4066,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1869 u108 108),Z5757,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2868 127),(R Z7716 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4356,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5161 u84 84),Z1114,Z1114⟩,⟨Z2064,(R (R Z6789 u44 44) u108 108),Z2064,Z2064⟩,Z3333⟩,⟨⟨(R u65 Z430 65),Z4636,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5427,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u126 Z2377 126),Z7201,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593⟩,⟨⟨Z680,Z4839,Z680,Z680⟩,⟨Z1659,Z5564,Z1659,Z1659⟩,⟨Z2643,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2643,Z2643⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z5054,Z938,Z938⟩,⟨(R u102 Z1954 102),Z5800,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2923,Z7798,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z6837 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386⟩,⟨⟨Z500,Z4710,Z500,Z500⟩,⟨Z1381,Z5452,Z1381,Z1381⟩,⟨Z2434,(R (R Z7279 u44 44) u108 108),Z2434,Z2434⟩,Z3647⟩,⟨⟨(R u71 Z740 71),Z4879,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u50 Z1720 50),Z5608,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨Z2709,Z7506,Z2709,Z2709⟩,Z3854⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4176 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5095 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u102 Z1976 102),Z5848,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7829 u44 44) u108 108),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z334,Z4482,Z334,Z334⟩,⟨Z1200,Z5245,Z1200,Z1200⟩,⟨(R u74 Z2180 74),(R Z6907 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3452⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4758 u84 84),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R Z1472 u30 30),Z5492,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7330 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨Z780,(R Z4914 u84 84),Z780,Z780⟩,⟨Z1788,Z5636,Z1788,Z1788⟩,⟨Z2758,(R (R Z7584 u44 44) u108 108),Z2758,Z2758⟩,Z3879⟩⟩,⟨⟨⟨Z163,Z4226,Z163,Z163⟩,⟨Z1072,(R Z5120 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R Z6519 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z366 71),Z4574,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),Z5283,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2295,(R (R Z7012 u44 44) u108 108),Z2295,Z2295⟩,Z3519⟩,⟨⟨Z628,Z4804,Z628,Z628⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5528,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2544 121),(R (R Z7394 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3776⟩,⟨⟨Z807,Z4976,Z807,Z807⟩,⟨Z1822,Z5678,Z1822,Z1822⟩,⟨Z2829,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2829,Z2829⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4075,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u50 Z871 50),Z5026,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨Z1888,Z5766,Z1888,Z1888⟩,⟨Z2888,(R (R (R Z7728 u44 44) u52 52) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z269 u38 38),Z4364,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u94 94),(R Z5168 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z2070 102),(R (R Z6802 u44 44) u108 108),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3341⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4644,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z7225 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨(R u74 Z691 74),Z4846,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u1 Z1672 1),Z5578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R (R Z7470 u44 44) u108 108),Z2651,Z2651⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4132 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z5061 u84 84),Z958,Z958⟩,⟨(R u102 Z1961 102),Z5812,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2929 u128 128),(R (R Z7808 u44 44) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4438,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5217,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2121 121),(R (R Z6859 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3424⟩,⟨⟨Z514,(R Z4733 u84 84),Z514,Z514⟩,⟨(R u90 Z1423 90),Z5470,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 Z2439 127),(R (R Z7287 u44 44) u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3663⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4886,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u102 Z1739 102),Z5614,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7512 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5100 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1986 7),Z5866,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z7843 u44 44) u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4494,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1207,Z5251,Z1207,Z1207⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,Z3471⟩,⟨⟨(R u74 Z574 74),(R Z4763 u84 84),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5503,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2495,(R (R Z7339 u44 44) u108 108),Z2495,Z2495⟩,Z3733⟩,⟨⟨Z791,Z4925,Z791,Z791⟩,⟨Z1797,Z5647,Z1797,Z1797⟩,⟨(R Z2767 u125 125),(R (R Z7595 u28 28) u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z189,Z4248,Z189,Z189⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R (R Z6695 u44 44) u52 52) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4584,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),Z5290,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2320 u46 46),(R (R (R Z7032 u44 44) u52 52) u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3527⟩,⟨⟨Z644,Z4814,Z644,Z644⟩,⟨Z1606,Z5544,Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R (R Z7407 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨Z811,Z4982,Z811,Z811⟩,⟨Z1845,Z5684,Z1845,Z1845⟩,⟨(R Z2851 u63 63),(R (R Z7669 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),Z5038,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1900 102),Z5772,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z288 102),Z4394,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1135 7),(R Z5175 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6811,Z2074,Z2074⟩,Z3355⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4662,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5440,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2393 126),(R (R Z7244 u44 44) u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3617⟩,⟨⟨(R u7 Z710 7),Z4861,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u123 123),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4150 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5066 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1966 102),Z5821,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2940 57),(R (R Z7814 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4454,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1187,Z5227,Z1187,Z1187⟩,⟨(R u121 Z2128 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3430⟩,⟨⟨Z535,Z4747,Z535,Z535⟩,⟨(R u90 Z1432 90),Z5477,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 Z2444 127),Z7296,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3690⟩,⟨⟨Z759,Z4898,Z759,Z759⟩,⟨(R u102 Z1751 102),Z5621,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2731,(R (R Z7548 u44 44) u108 108),Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4202,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z5107 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1993 7),(R Z6195 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),(R (R Z7850 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4504,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5256,Z1222,Z1222⟩,⟨Z2226,(R (R Z6955 u44 44) u108 108),Z2226,Z2226⟩,Z3498⟩,⟨⟨(R u74 Z584 74),Z4771,(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5513,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3739⟩,⟨⟨Z799,Z4957,Z799,Z799⟩,⟨Z1808,Z5665,Z1808,Z1808⟩,⟨(R u126 Z2800 126),(R (R Z7623 u44 44) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3958⟩⟩,⟨⟨⟨Z194,Z4322,Z194,Z194⟩,⟨Z1088,(R Z5135 u84 84),Z1088,Z1088⟩,⟨(R Z2052 u38 38),Z6751,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z405 1),Z4603,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5305,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,(R Z7178 u28 28),Z2334,Z2334⟩,Z3546⟩,⟨⟨Z650,Z4822,Z650,Z650⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5549,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R Z7419 u44 44) u108 108),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1854,Z5690,Z1854,Z1854⟩,⟨Z2855,(R Z7689 u28 28),Z2855,Z2855⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z1914,Z5786,Z1914,Z1914⟩,⟨Z2914,(R (R (R Z7763 u28 28) u44 44) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u102 Z293 102),Z4410,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1148 7),(R Z5187 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z6825 u44 44) u108 108),Z2083,Z2083⟩,Z3375⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨(R u95 Z1372 95),Z5447,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2428,(R (R Z7268 u44 44) u108 108),Z2428,Z2428⟩,Z3635⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5593,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),Z7494,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3837⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4162 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z976,(R Z5088 u84 84),Z976,Z976⟩,⟨(R u102 Z1972 102),Z5833,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u57 Z2944 57),(R (R Z7823 u44 44) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4474,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,Z5237,Z1195,Z1195⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R Z6878 u44 44) u108 108),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨Z544,(R Z4753 u84 84),Z544,Z544⟩,⟨Z1447,Z5484,Z1447,Z1447⟩,⟨Z2463,Z7308,Z2463,Z2463⟩,Z3710⟩,⟨⟨Z774,(R Z4906 u84 84),Z774,Z774⟩,⟨Z1773,Z5629,Z1773,Z1773⟩,⟨(R Z2743 u54 54),(R Z7564 u52 52),(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3875⟩⟩,⟨⟨⟨Z158,Z4216,Z158,Z158⟩,⟨Z1060,(R Z5113 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R (R Z6387 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4562,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5273,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z6980 u52 52),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3506⟩,⟨⟨Z599,Z4780,Z599,Z599⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5522,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7382,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3762⟩,⟨⟨Z803,Z4967,Z803,Z803⟩,⟨Z1816,Z5670,Z1816,Z1816⟩,⟨(R u126 Z2813 126),(R Z7630 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4338,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5150 u84 84),Z1105,Z1105⟩,⟨(R u102 Z2058 102),Z6779,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3319⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4614,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1277 121),Z5418,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),(R Z7192 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3575⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4831,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R u95 Z1638 95),Z5559,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R Z2635 u52 52),Z7437,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3805⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u108 108),Z5702,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2860 127),(R (R Z7708 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4052 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28819 ok28819)
