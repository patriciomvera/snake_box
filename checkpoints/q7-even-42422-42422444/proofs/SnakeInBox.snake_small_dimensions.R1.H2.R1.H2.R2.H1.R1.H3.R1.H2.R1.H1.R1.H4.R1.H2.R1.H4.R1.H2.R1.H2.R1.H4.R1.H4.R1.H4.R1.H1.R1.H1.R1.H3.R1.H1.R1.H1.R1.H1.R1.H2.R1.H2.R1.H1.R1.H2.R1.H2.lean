import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28414 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940071326973963) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8486421107193269551156) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 134701986414640) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 8191264183819008819232) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 1116978477548142616) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 1116998268758081600) (lf 11611234467) (lf 11611234467)) (node (lf 1695943) (lf 7969687068957837836296) (lf 1695943) (lf 1695943)) (lf 2007229)) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1117004865827848268) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (lf 3244351)) (node (node (lf 18143888187405) (lf 8412526040109193527340) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1035951066711900256) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 7305703368091958116372) (lf 7181492323) (lf 7181492323)) (lf 1026906486007955484))) (node (node (node (lf 1204359) (lf 125353386082390) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 8265123228703135580212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 1103512765085892696) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 891806191687614506) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293049477) (lf 105557948629016) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 1117009263874179144) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429406412) (lf 828753600028393480) (lf 131956429406412) (lf 131956429406412)) (lf 3260681)) (node (node (lf 46732801187861) (lf 9150395794262824747036) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1008922871877861460) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354476007636) (lf 7969687071156861091852) (lf 136354476007636) (lf 136354476007636)) (lf 3162463)) (node (node (lf 846763051944411276) (lf 8486421102795223040044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 1103464381204840456) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497435301) (lf 999880488116797460) (lf 130307497435301) (lf 130307497435301)) (lf 1116987274648551468))) (node (node (node (lf 2483134469) (lf 1026943869403299936) (lf 2483134469) (lf 2483134469)) (node (lf 1324083581831888902) (lf 1080962874132480052) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291233317385788735498) (lf 5903624711100845686792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 999917876880851032) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 1117004865827602456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1035953265466703944) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8781442887394336833544) (lf 1744981) (lf 1744981)) (lf 3211543)) (node (node (lf 10256524826167014998022) (lf 9150503880653881835548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135252682408086) (lf 1026943867054456918) (lf 135252682408086) (lf 135252682408086)) (node (lf 122060489179290) (lf 909804097522712588) (lf 122060489179290) (lf 122060489179290)) (lf 94567060045848)) (node (node (lf 14966595743) (lf 981879283881033772) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1103478675124649996) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 972878684648833046) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035926879402246196))) (node (node (node (lf 188423) (lf 1117019159478976523) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 954868681233039424) (lf 12416589989) (lf 12416589989)) (node (lf 15906480331) (lf 6272568599774962565128) (lf 15906480331) (lf 15906480331)) (node (lf 974935) (lf 8781623065464292442182) (lf 974935) (lf 974935))) (node (node (lf 1187857) (lf 1117012562409111576) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 981896874993303628) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775720983) (lf 8191246156226359771144) (lf 52232775720983) (lf 52232775720983)) (lf 3162407)) (node (node (lf 1269787) (lf 8412724189696705167388) (lf 1269787) (lf 1269787)) (node (lf 12819194011) (lf 1008926170412744794) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 7969687075554907602964) (lf 122610177917086) (lf 122610177917086)) (lf 125353654517784)) (node (node (lf 87045020344130017658339344) (lf 8043645206227906461748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 1103490771094913056) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 972878684917268506) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 123154362794056)))) (node (node (node (node (lf 155659) (lf 116557292945492) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 8043735278220454035508) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 134704671424600) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584211023) (lf 8191246171619522560036) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269899) (lf 1008900880973791256) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 981896874993221704) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 6493974564656153624584) (lf 14966972619) (lf 14966972619)) (lf 7919747166)) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1026937269984608340) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972287513) (lf 7305577262904345001996) (lf 48933972287513) (lf 48933972287513)) (lf 3211591)) (node (node (lf 17594132365324) (lf 7822284272944942678060) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581247) (lf 1117015860944126048) (lf 1581247) (lf 1581247)) (node (lf 15369789635) (lf 7305766418486741418004) (lf 15369789635) (lf 15369789635)) (lf 1035913685531148316))) (node (node (node (lf 1335435) (lf 131950724382806) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 9150566944242804670516) (lf 15369281699) (lf 15369281699)) (node (lf 57729259986953) (lf 5534653800828964536328) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584153648) (lf 7969885249331675054128) (lf 7584153648) (lf 7584153648))) (node (node (lf 6346382602072256233604) (lf 1116998268757737496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 126450683002952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131956429406352) (lf 747672311913824264) (lf 131956429406352) (lf 131956429406352)) (lf 3195149)) (node (node (lf 117110136283283) (lf 864776897476165660) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 8855464092651374805076) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (lf 3309929)) (node (node (lf 2214846487) (lf 8043735273822407524396) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1103475376321282056) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 693636812966674454) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965375221812))) (node (node (node (lf 9463472261) (lf 1035951068926492768) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 954868679756546112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 828743704423596040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 7969885257028256448574) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1035944469373550616) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 126450951569480) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 909828288926007304) (lf 48384216547348) (lf 48384216547348)) (lf 3162395)) (node (node (lf 86871553228934) (lf 8412670146501176623132) (lf 86871553228934) (lf 86871553228934)) (node (lf 1515701) (lf 1035953265466703958) (lf 1515701) (lf 1515701)) (node (lf 6510338139) (lf 6124994653782087483412) (lf 6510338139) (lf 6510338139)) (lf 9328721944)) (node (node (lf 12819095703) (lf 1008900881645305900) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 134699570495500) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 882787997316579350) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1080962875944468532))) (node (node (node (lf 1237127) (lf 136347495776267) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 105560230510656) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480325) (lf 7231799291609604079624) (lf 15906480325) (lf 15906480325)) (node (lf 2023655) (lf 999910174930747466) (lf 2023655) (lf 2023655))) (node (node (lf 2214731785) (lf 1117015860944044056) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 8265123241897275113548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 4353854988144777773126) (lf 8191264170624869285896) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 8486529180390187106332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12617859226) (lf 1026940568922259546) (lf 12617859226) (lf 12617859226)) (node (lf 53332622901280) (lf 6272613642368306118676) (lf 53332622901280) (lf 53332622901280)) (lf 131950455947288)) (node (node (lf 87046201075363972785569808) (lf 864790091615698996) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311491) (lf 1103489671851704356) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320979018) (lf 7305658338692754096160) (lf 60480320979018) (lf 60480320979018)) (lf 126452897726536)))) (node (node (node (node (lf 548883) (lf 1035944471588290644) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 8855392017465150701620) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1103490773510832196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192058031) (lf 972878685722574886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143932933) (lf 98961818288152) (lf 42333143932933) (lf 42333143932933)) (node (lf 26391299309604) (lf 112157300195400) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 7453205256490795139080) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 14161240211) (lf 810733699665920028) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1117009263874195540) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 666609717644263436) (lf 66526963769369) (lf 66526963769369)) (lf 3342663)) (node (node (lf 86322065875085) (lf 94563771940908) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 1080989262411546724) (lf 12953575583) (lf 12953575583)) (node (lf 1035953273856082082) (lf 882786897804951572) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116978478823964700))) (node (node (node (lf 1597603) (lf 136348770959446) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 8855446060660679245876) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 828739306377019400) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124990128) (lf 1071953475720249392) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980775231620) (lf 119852807815192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709976289488437388) (lf 1008926169741606984) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 7969759126551875895304) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 117110136283269) (lf 981870486714122268) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308695) (lf 1080980466318524500) (lf 12819308695) (lf 12819308695)) (node (lf 51683154018330) (lf 7453223273088327909388) (lf 51683154018330) (lf 51683154018330)) (lf 3342703)) (node (node (lf 4228112411) (lf 954857686116761644) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1103492968507588616) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 7969714098252183502870) (lf 61029942616103) (lf 61029942616103)) (lf 954862086377865268))) (node (node (node (lf 10000375941) (lf 1117015862219309152) (lf 10000375941) (lf 10000375941)) (node (lf 1892519) (lf 105560230395968) (lf 1892519) (lf 1892519)) (node (lf 1679437) (lf 7969660047360073564168) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 8191246189211708604484) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 119852807929880) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 136347495776328) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 7305793433487435923464) (lf 119311307530389) (lf 119311307530389)) (lf 3293467)) (node (node (lf 18143619768329) (lf 1008892084881113116) (lf 18143619768329) (lf 18143619768329)) (node (lf 2039993) (lf 126450951569494) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 7969669061156398088212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 116557561364504)) (node (node (lf 35736342749213) (lf 9150611975841031946284) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1103489670777962516) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 972859989864153110) (lf 66528037642343) (lf 66528037642343)) (lf 1116991672963498036))) (node (node (node (lf 9739988966106397196292) (lf 1117024658312331376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275464) (lf 8855419045659984740416) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 8191029983444245594120) (lf 1695823) (lf 1695823)) (lf 8121139288)) (node (node (lf 10805715085) (lf 1080990361923141656) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1008918473831350348) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 999873891047030792) (lf 66526426882133) (lf 66526426882133)) (lf 3244331)) (node (node (lf 14698127515) (lf 9150620974244193681436) (lf 14698127515) (lf 14698127515)) (node (lf 1548461) (lf 8855473103149164445786) (lf 1548461) (lf 1548461)) (node (lf 15101321433) (lf 7453205263087864905748) (lf 15101321433) (lf 15101321433)) (lf 136348770959384)) (node (node (lf 123708011454621) (lf 981883680853655604) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 1103490771497566246) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 972878685319921696) (lf 16175177957) (lf 16175177957)) (lf 131950724382792)))) (node (node (node (node (lf 1138821) (lf 1117009263874179083) (lf 1138821) (lf 1138821)) (node (lf 55528357404707) (lf 1026919677798563892) (lf 55528357404707) (lf 55528357404707)) (node (lf 126457193447558) (lf 134703462809670) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436039342) (lf 891803992664358950) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017446539126980612) (lf 1035926877187244056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1008922871206674504) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079629) (lf 828752500516749320) (lf 16175079629) (lf 16175079629)) (lf 3318163)) (node (node (lf 29139004497941) (lf 8264952078723155656732) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140413874196) (lf 981901274113589332) (lf 29140413874196) (lf 29140413874196)) (node (lf 103972048137830297449857048) (lf 6272586616372495335436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293515)) (node (node (lf 103914386137229) (lf 1080958476085690412) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356162593) (lf 9150666050922397696102) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383442468) (lf 891794097059708948) (lf 57181383442468) (lf 57181383442468)) (lf 1035922481355735084))) (node (node (node (lf 1409359877) (lf 1035947767908483083) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 8855464075059188760628) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 7969624018563054534664) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 972886383511928902) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 131948912115736) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1117012562409111624) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7305703361494888349704) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 954862087049461892) (lf 1116978477548503068) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577454247) (lf 1035947767908483158) (lf 16577454247) (lf 16577454247)) (node (lf 122610245001371) (lf 7305793435686459179020) (lf 122610245001371) (lf 122610245001371)) (lf 9059893259)) (node (node (lf 6375858207) (lf 94565114232876) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 1103463281961631756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 7969759134248457289750) (lf 131407143526599) (lf 131407143526599)) (lf 1008905281637974068))) (node (node (node (lf 13221666949) (lf 1117018059967332363) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 9150503900445091135552) (lf 11208532105) (lf 11208532105)) (node (lf 5167988748) (lf 5682272789415183171592) (lf 5167988748) (lf 5167988748)) (node (lf 991351) (lf 7969903275824812474438) (lf 991351) (lf 991351))) (node (node (lf 1433759) (lf 7114244120) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8412670172889455689804) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 882780300735184904) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3277089)) (node (node (lf 48930482233365) (lf 8412697168098940895260) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711688377) (lf 136347495776342) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 6272586620770541846548) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 119856096296984)) (node (node (lf 53330676293661) (lf 9150666019036560490540) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 1103490770423824406) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129454227529) (lf 7305631313796454940698) (lf 62129454227529) (lf 62129454227529)) (lf 112159246352456))) (node (node (node (lf 9740205143287027277830) (lf 918820090991050776) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 9150593972437638709312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 6493947543058389352456) (lf 6375989319) (lf 6375989319)) (lf 136905708437688)) (node (node (lf 11879587985) (lf 1117024657037197336) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 1026932872340865100) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 5903624713299868942348) (lf 53332287348761) (lf 53332287348761)) (lf 3211569)) (node (node (lf 1286173) (lf 7527082324569524437036) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 9150666044325327929434) (lf 12953559197) (lf 12953559197)) (node (lf 123709958062240) (lf 8781370836397368541204) (lf 123709958062240) (lf 123709958062240)) (lf 85771235688476)) (node (node (lf 1008911880453079196) (lf 1080962874132201524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026932878448541828) (lf 1103489672254357546) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 882793494874718240) (lf 15906676909) (lf 15906676909)) (lf 954875280248963148))))) (node (node (node (node (node (lf 155653) (lf 1117004866834595916) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 918833287144243252) (lf 2617548835) (lf 2617548835)) (node (lf 47833655337027) (lf 134703329247300) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584211051) (lf 972865487422292000) (lf 7584211051) (lf 7584211051))) (node (node (lf 352267) (lf 918828887084204056) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 9150666030031676768320) (lf 11745452195) (lf 11745452195)) (node (lf 1827023) (lf 693629116385280008) (lf 1827023) (lf 1827023)) (lf 1941693)) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 9150666036628746534988) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (lf 3309887)) (node (node (lf 17594132414484) (lf 810742498040643628) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362592303) (lf 8855473106447699329120) (lf 4362592303) (lf 4362592303)) (node (lf 7181459523) (lf 792714905257377812) (lf 7181459523) (lf 7181459523)) (lf 1026906486276390940))) (node (node (node (lf 1335431) (lf 126452897726550) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 8412697181293080428596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 134705073422430) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584202856) (lf 972878686393663536) (lf 7584202856) (lf 7584202856))) (node (node (lf 112710479093893) (lf 954868679756480536) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 119852807929928) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159128408208) (lf 7231871349203642138632) (lf 123159128408208) (lf 123159128408208)) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 864776895194464284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 9150593983432754987092) (lf 103915996881045) (lf 103915996881045)) (node (lf 16644776148) (lf 8781343810401557757964) (lf 16644776148) (lf 16644776148)) (lf 3277151)) (node (node (lf 846764701413179532) (lf 918828889097732140) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 1103469878763061256) (lf 106115691421873) (lf 106115691421873)) (node (lf 1099008066820260036) (lf 1071938082557460500) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116987273641295883))) (node (node (node (lf 4630618117) (lf 1026943869671735392) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 1116991671688314932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 6124985639985762959368) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 118759604682840) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 116554004594712) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 125351439925320) (lf 4228243495) (lf 4228243495)) (node (lf 48933972369429) (lf 855785093397463048) (lf 48933972369429) (lf 48933972369429)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 954848888681562140) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252279607446) (lf 123152416637014) (lf 135252279607446) (lf 135252279607446)) (node (lf 120410617757850) (lf 972854492306014220) (lf 120410617757850) (lf 120410617757850)) (lf 98965106622488)) (node (node (lf 10671579287) (lf 8855419034664868462636) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7305766419586253045782) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035926877187244043))) (node (node (node (lf 319495) (lf 1117019160754192486) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 9150539929242110165056) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 6493929528659879837704) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 999907975907491910) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140957193) (lf 1026943867054456856) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1008918473160179788) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 891787499989942280) (lf 48934106488855) (lf 48934106488855)) (lf 3211559)) (node (node (lf 10404098780955983101962) (lf 8486511165991677591580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12752224426) (lf 8855446081551400173658) (lf 12752224426) (lf 12752224426)) (node (lf 1843297) (lf 8191048004439824875540) (lf 1843297) (lf 1843297)) (lf 126452897726488)) (node (node (lf 87046200935750735069642768) (lf 8265006135112823734324) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 134700912672800) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044872) (lf 6493992592248802672672) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 123154631229512)))) (node (node (node (node (lf 286731) (lf 1008922873824018516) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 8265096207105371308084) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 16443179112) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960551) (lf 891802893152731172) (lf 7449960551) (lf 7449960551))) (node (node (lf 1400971) (lf 94565113888792) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1008918473160097864) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 828750301493461000) (lf 16040714443) (lf 16040714443)) (lf 7919747134)) (node (node (lf 14161191059) (lf 774704904928591900) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1035944469373567060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865689) (lf 7453151215494289850380) (lf 66526426865689) (lf 66526426865689)) (lf 3227975)) (node (node (lf 88521223397525) (lf 8043645201829859950636) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 9150666047623862812768) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 855765300040679444) (lf 15369789603) (lf 15369789603)) (lf 1080949681804935196))) (node (node (node (lf 1597579) (lf 136347495612423) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 8412724202890844700724) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 5682227753418909384712) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194349) (lf 891809490222497840) (lf 16175194349) (lf 16175194349))) (node (node (lf 7526974222789667537028) (lf 112155286896664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707655931444491223180) (lf 7114244168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131956429389968) (lf 6494019600652427411464) (lf 131956429389968) (lf 131956429389968)) (lf 3244301)) (node (node (lf 99516339626117) (lf 9150449837458353291292) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 9150611997831264501844) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 52232909840411) (lf 7453205258689818394636) (lf 52232909840411) (lf 52232909840411)) (lf 3342697)) (node (node (lf 4228128799) (lf 8265096202707324796972) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 134702523547656) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820014244) (lf 828750302432985110) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 918833289090400308))) (node (node (node (lf 10000343173) (lf 123154362876000) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 105558888218688) (lf 1368227) (lf 1368227)) (node (lf 981897982156300426) (lf 7231790284410349322248) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 891817186803892286) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 116555346771992) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1080990361923141704) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 972878683709308936) (lf 46734747664404) (lf 46734747664404)) (lf 3195163)) (node (node (lf 18143619768341) (lf 8486457122796149047324) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 125351439925334) (lf 16711622837) (lf 16711622837)) (node (lf 6510338135) (lf 6493929535256949604372) (lf 6510338135) (lf 6510338135)) (lf 112159246352408)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1103472078591655956) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7969885235038023893014) (lf 62129454243941) (lf 62129454243941)) (lf 1116991671687872519))) (node (node (node (lf 1368199) (lf 136348770959466) (lf 1368199) (lf 1368199)) (node (lf 101166882275492) (lf 1116998268757917760) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758931085) (lf 7305586267904576503816) (lf 13758931085) (lf 13758931085)) (node (lf 2039929) (lf 8781650089261079969866) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 125351439925272) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 981896876067078220) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 8191327221019652587528) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 10671595675) (lf 1026906484061798428) (lf 10671595675) (lf 10671595675)) (node (lf 12752076954) (lf 8855464095949909688410) (lf 12752076954) (lf 12752076954)) (node (lf 6510329888) (lf 828750302298767380) (lf 6510329888) (lf 6510329888)) (lf 131950724382744)) (node (node (lf 123705863954589) (lf 9150449850652492824628) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 1103490771363348516) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320978986) (lf 7305676353091263610912) (lf 60480320978986) (lf 60480320978986)) (lf 126450682888203)))) (node (node (node (node (lf 548899) (lf 1035944469373550603) (lf 548899) (lf 548899)) (node (lf 1017906985415508131) (lf 9150539922645040398388) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 98531217821735768159698950) (lf 1103500669115629636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 1071957877524906022) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 981883680853491736) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 1117004865827602504) (lf 26391299309580) (lf 26391299309580)) (node (lf 15101190349) (lf 7969714090555602108424) (lf 15101190349) (lf 15101190349)) (lf 3195139)) (node (node (lf 945840594210685075) (lf 7527082315773431414812) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 29140480991253) (lf 8265123246295321624660) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426767385) (lf 8781316788803793485836) (lf 66526426767385) (lf 66526426767385)) (lf 3162443)) (node (node (lf 103914386186389) (lf 981879282807144492) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 1117018059967381604) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 7453376399873705295892) (lf 1876069) (lf 1876069)) (lf 954857688331354156))) (node (node (node (lf 7158066364012550996100) (lf 1008926169741606919) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 9150593965840568942644) (lf 15369347237) (lf 15369347237)) (node (lf 396356904081195016) (lf 7231754255613330292744) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 974947) (lf 972881985465417790) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 123151745351704) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1035947767908483144) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 765686710423339016) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 810733704834072708) (lf 1008892084880998428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416508055) (lf 1117009263874359380) (lf 12416508055) (lf 12416508055)) (node (lf 50033282596890) (lf 7305658327697637818380) (lf 50033282596890) (lf 50033282596890)) (lf 3252619)) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 1103500665089097736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273252903) (lf 720658410730946582) (lf 57731273252903) (lf 57731273252903)) (lf 98965106901044))) (node (node (node (lf 11074117765) (lf 1035953267681312868) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 1116998268757803072) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 8191020976244990836744) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 891820485338775620) (lf 2007253) (lf 2007253))) (node (node (lf 1302663) (lf 123151745466392) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1117024657037197384) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 7453367386077380771848) (lf 117112149942421) (lf 117112149942421)) (lf 3178785)) (node (node (lf 48930482233367) (lf 1026906483659030556) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526453) (lf 1080990361923141718) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 8191029990041315360788) (lf 123710025195727) (lf 123710025195727)) (lf 9060401176)) (node (node (lf 35736342732825) (lf 9150620983040286703660) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 134700107366420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 999881587628425238) (lf 62129454243913) (lf 62129454243913)) (lf 1035933476472012864))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166882259080) (lf 9150566950839874437184) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 675614717875765256) (lf 5302214727) (lf 5302214727)) (lf 8121024600)) (node (node (lf 1187981) (lf 1117019159478976536) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 8855446073854818779212) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603545) (lf 1071931485487693832) (lf 48934106603545) (lf 48934106603545)) (lf 3260715)) (node (node (lf 14698143899) (lf 1080949679992946716) (lf 14698143899) (lf 14698143899)) (node (lf 1548445) (lf 9150621008329054142554) (lf 1548445) (lf 1548445)) (node (lf 123710025179297) (lf 7969714097152671875092) (lf 123710025179297) (lf 123710025179297)) (lf 774704907143184412)) (node (node (lf 123708011454609) (lf 1008905279020531764) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 134701315325990) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 7305766425083811184672) (lf 16175177933) (lf 16175177933)) (lf 136347495497735)))) (node (node (node (node (lf 1204357) (lf 1117009265149542484) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 98963160743988) (lf 55528894275619) (lf 55528894275619)) (node (lf 126457663250566) (lf 1103512763877933126) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080995317645164718) (lf 972868785957175334) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 98963160465432) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511147) (lf 1026937269984591944) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101173905) (lf 7305649318299359805448) (lf 15101173905) (lf 15101173905)) (lf 3178761)) (node (node (lf 46731190542357) (lf 8412526031313100505116) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557064724) (lf 8855419056655101018196) (lf 3557064724) (lf 3557064724)) (node (lf 136904298930389) (lf 828747003226963980) (lf 136904298930389) (lf 136904298930389)) (lf 3342667)) (node (node (lf 720662262378037388) (lf 1116987273641525292) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362584112) (lf 1117024657037197418) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 7969903248337021779988) (lf 55531914428452) (lf 55531914428452)) (lf 1035922479140667403))) (node (node (node (lf 2483101701) (lf 1117012562409111559) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 630578721601978376) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 999907981276201030) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 136347495497752) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 123152416637000) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7453277314084833198088) (lf 14698569923) (lf 14698569923)) (lf 3195157)) (node (node (lf 7822230220957683957892) (lf 8412634117704157593628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577257623) (lf 119853881704534) (lf 16577257623) (lf 16577257623)) (node (lf 120410684874907) (lf 882782499758440460) (lf 120410684874907) (lf 120410684874907)) (lf 126452897726475)) (node (node (lf 10805829787) (lf 1116987273641639980) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 1103466580496564236) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726941383) (lf 7305703369191469744150) (lf 135805726941383) (lf 135805726941383)) (lf 1008905281906409524))) (node (node (node (lf 13221798021) (lf 1117018061242564708) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 954868679890862144) (lf 12416589991) (lf 12416589991)) (node (lf 42336164282380) (lf 5903633718300100444168) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147495) (lf 909835983359918150) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 131948912230424) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 8486457149184428113996) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 8781532959386884407304) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293473)) (node (node (lf 48929945329673) (lf 981870487788011548) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819341483) (lf 1117024657037197398) (lf 12819341483) (lf 12819341483)) (node (lf 123160269373598) (lf 828747003763834900) (lf 123160269373598) (lf 123160269373598)) (lf 123154362794008)) (node (node (lf 53328528744465) (lf 864790089333997620) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 134700241584150) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 7453205266386399789082) (lf 66527500738633) (lf 66527500738633)) (lf 116557292929096))) (node (node (node (lf 79174032212100) (lf 85767678558232) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616842) (lf 1026926275271098432) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731143) (lf 828747002958528520) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424)) (node (node (lf 1319057) (lf 6641602571436743295004) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 9150611993433217990732) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (lf 3244337)) (node (node (lf 18143888236565) (lf 7822230229749414133804) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 8486529217773582450784) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 7231862348601457147924) (lf 1859683) (lf 1859683)) (lf 954848891969896476)) (node (node (lf 8265006124671624773776) (lf 1116991671688036404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276495052932) (lf 1103490771766001706) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 7453376406470775062560) (lf 15906480301) (lf 15906480301)) (lf 112159246434380))))) (node (node (node (node (node (lf 286725) (lf 1117004865827602443) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 9150503893848021368884) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 134703463465030) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929871) (lf 999887085186564128) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 614411) (lf 954857684640038936) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 954875276826345544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1958095) (lf 8781343808202534502408) (lf 1958095) (lf 1958095)) (lf 16376496316)) (node (node (lf 1812127763) (lf 8264916049926136627228) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 981901273039814740) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332377) (lf 7010429357724455305228) (lf 53332287332377) (lf 53332287332377)) (lf 3350935)) (node (node (lf 17594132414476) (lf 9150395803058917769260) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592287) (lf 9150621011627589025888) (lf 4362592287) (lf 4362592287)) (node (lf 7181459491) (lf 891813891221798932) (lf 7181459491) (lf 7181459491)) (lf 1035913685262712860))) (node (node (node (lf 1597575) (lf 126450683002891) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 981883681927544884) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745223) (lf 134706147213416) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129789796400) (lf 1071957878195994672) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 112711552835717) (lf 105558888153112) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 123151745466440) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955221430416) (lf 7305658325498614562824) (lf 131955221430416) (lf 131955221430416)) (lf 3326217)) (node (node (lf 99516339626131) (lf 8412580074508629049372) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675520925860) (lf 8486529211176512684116) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16644833497) (lf 6272613637970259607564) (lf 16644833497) (lf 16644833497)) (lf 3318163)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 1103472077786349576) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260004) (lf 7305604289999667413014) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116987274916986924))) (node (node (node (lf 2483200005) (lf 1035951068658057312) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368157466630) (lf 9150666023434607001652) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 120410282221763) (lf 6272559592575707807752) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 1071975470918910040) (lf 2007251) (lf 2007251))) (node (node (lf 1187975) (lf 981901273039798296) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1080989262411497544) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 882806691161735176) (lf 48933972254741) (lf 48933972254741)) (lf 3277079)) (node (node (lf 10256777031044749778950) (lf 8043735265026314502172) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135252682260630) (lf 1080987063388209238) (lf 135252682260630) (lf 135252682260630)) (node (lf 1826911) (lf 5682272796012252938260) (lf 1826911) (lf 1826911)) (lf 98965375057944)) (node (node (lf 12819095707) (lf 9150566939844758159404) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 7305793441184017317910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965107064884))) (node (node (node (lf 581639) (lf 136347495776263) (lf 581639) (lf 581639)) (node (lf 12416491657) (lf 981890277923536960) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871749) (lf 828744803935240200) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 1071965570348154950) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 1035951066443415576) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 112157300277324) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 8781541966586139164680) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 1008892085552283676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752224410) (lf 9150593986731289870426) (lf 12752224410) (lf 12752224410)) (node (lf 53332690018337) (lf 693635713455046676) (lf 53332690018337) (lf 53332690018337)) (lf 126450682494987)) (node (node (lf 87046201075363972919820304) (lf 8412580087702768582708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 1103475378200330276) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282196226605860028488) (lf 7305649331493499338784) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 125353386082376)))) (node (node (node (node (lf 548875) (lf 1026937272333533268) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8412670159695316156468) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 134706147819630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960527) (lf 972867686445547556) (lf 7449960527) (lf 7449960527))) (node (node (lf 1663115) (lf 1116987273641295896) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1026932871938015304) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7231844327605877866504) (lf 14966972615) (lf 14966972615)) (lf 7919616062)) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 116555346788436) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (lf 3260743)) (node (node (lf 88521223397517) (lf 864785693569187884) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 8855473108646722584676) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 7305793440084505690132) (lf 15504007363) (lf 15504007363)) (lf 1116978478555529244))) (node (node (node (lf 1335443) (lf 136348502523990) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 8486511179185817124916) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166948361) (lf 5903588682303826657288) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194289) (lf 8781541988576371720240) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046280383705464964) (lf 116553870278680) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486540) (lf 131948912230472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 828755799051681800) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 117108525670533) (lf 954848888547246108) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 1035944469642133588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 51683154083914) (lf 7969714092754625363980) (lf 51683154083914) (lf 51683154083914)) (lf 3285391)) (node (node (lf 6375612447) (lf 8412670155297269645356) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 1103489669972656136) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 7231844335302459260950) (lf 1892455) (lf 1892455)) (lf 918833289358835764))) (node (node (node (lf 11074084997) (lf 1117015861950873696) (lf 11074084997) (lf 11074084997)) (node (lf 1433767) (lf 981890277923422272) (lf 1433767) (lf 1433767)) (node (lf 981896882577490058) (lf 7305577260705321746440) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135256306630866) (lf 7453376426261984362564) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 1302667) (lf 1080980466318344216) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 1117019159478976584) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 999900281473581064) (lf 48384216432660) (lf 48384216432660)) (lf 3244315)) (node (node (lf 13745439023113) (lf 954848890023739420) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581241) (lf 1080989262411497558) (lf 1581241) (lf 1581241)) (node (lf 6510338127) (lf 828744804740546580) (lf 6510338127) (lf 6510338127)) (lf 112159514787864)) (node (node (lf 14966841503) (lf 8486529189186280128556) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 1103478675661520916) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 8191246163922941165590) (lf 66527500755045) (lf 66527500755045)) (lf 1116991672695062580))) (node (node (node (lf 1630343) (lf 1117024658043895920) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 8412697187890150195264) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480269) (lf 7453160220494521352200) (lf 15906480269) (lf 15906480269)) (node (lf 66528373178456) (lf 999917871512141912) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3288604689) (lf 1080989262411497496) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 9150566957436944203852) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 972852293282758664) (lf 53332287348821) (lf 53332287348821)) (lf 3162411)) (node (node (lf 10537361555) (lf 9150611967044938924060) (lf 10537361555) (lf 10537361555)) (node (lf 1581245) (lf 9150612001129799385178) (lf 1581245) (lf 1581245)) (node (lf 53332622901280) (lf 7231844334202947633172) (lf 53332622901280) (lf 53332622901280)) (lf 136348502523928)) (node (node (lf 123708011454623) (lf 954862082686779444) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 134701181108260) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320782378) (lf 7305703374689027883040) (lf 60480320782378) (lf 60480320782378)) (lf 126453166161992)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557561544788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 981883680853770292) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 134703328591940) (lf 113263053914246) (lf 113263053914246)) (node (lf 131957436235950) (lf 882796793409601574) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 1008905279020367896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 116554004594760) (lf 24741830492172) (lf 24741830492172)) (node (lf 16174932173) (lf 8191075019440519381000) (lf 16174932173) (lf 16174932173)) (lf 3227907)) (node (node (lf 1220629) (lf 7822230220953321111580) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 8412697198885266473044) (lf 3557179428) (lf 3557179428)) (node (lf 103971162662587912732344344) (lf 7305586270103599759372) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195211)) (node (node (lf 103914386186381) (lf 1026915279751938092) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564831) (lf 9150666049822886068324) (lf 1564831) (lf 1564831)) (node (lf 57731139018789) (lf 7969885233938512265236) (lf 57731139018789) (lf 57731139018789)) (lf 94567060389932))) (node (node (node (lf 1089541) (lf 1008926172358901850) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 8486529193584326639668) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 7305541231908302716936) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 125351037042712) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 119853881704520) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 828759097586614280) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 954848892909928580) (lf 1026906483658915868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577405079) (lf 9150666041026793046100) (lf 16577405079) (lf 16577405079)) (node (lf 122610245066955) (lf 7305676342096147333132) (lf 122610245066955) (lf 122610245066955)) (lf 3187075)) (node (node (lf 4228112407) (lf 981879282807259180) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 134699302060040) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 7969732112650693017622) (lf 61029808136231) (lf 61029808136231)) (lf 981883683873701940))) (node (node (node (lf 13221601413) (lf 1035953265466703883) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 7822338327135587500096) (lf 11879637157) (lf 11879637157)) (node (lf 5167988804) (lf 666607518621007880) (lf 5167988804) (lf 5167988804)) (node (lf 2007221) (lf 972885278631592004) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 125351037157400) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 8043735291414593568844) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 7969876220142187741192) (lf 119311307415701) (lf 119311307415701)) (lf 3211553)) (node (node (lf 48929945346057) (lf 85769021210652) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184565) (lf 1117019159478976598) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195679) (lf 675621314945531924) (lf 123710025195679) (lf 123710025195679)) (lf 9328836632)) (node (node (lf 53328528777241) (lf 1080958476085968940) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 134702523662358) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 6272613645666841002010) (lf 66527500755017) (lf 66527500755017)) (lf 1116998268757737483))) (node (node (node (lf 9740205138888510980100) (lf 810733698323546136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8486511185782886891584) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8781325793804024987656) (lf 6375989323) (lf 6375989323)) (lf 136905775325369)) (node (node (lf 10805715081) (lf 131948912394264) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 9150593979034708475980) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 5534689831825006821388) (lf 53332287348809) (lf 53332287348809)) (lf 3309867)) (node (node (lf 14698111123) (lf 1116978477548781596) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 1080983764853407834) (lf 12953559221) (lf 12953559221)) (node (lf 15101321377) (lf 8191075026037589147668) (lf 15101321377) (lf 15101321377)) (lf 810733703893778460)) (node (node (lf 864779649745649808) (lf 1026919677798449204) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276964839618) (lf 1103512761730449446) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177901) (lf 7305793446681575456800) (lf 16175177901) (lf 16175177901)) (lf 136348502523976)))) (node (node (node (node (lf 1335429) (lf 119855827861590) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 1080962874132316212) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 134703731245130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 972878685991010346) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 1080962874132037656) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 116555346772040) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174915729) (lf 7969732104954111623176) (lf 16174915729) (lf 16174915729)) (lf 3211529)) (node (node (lf 46732801155093) (lf 8486313007608072929308) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 9150566961834990714964) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354476007636) (lf 7305604284502109274124) (lf 136354476007636) (lf 136354476007636)) (lf 3227993)) (node (node (lf 846764701413228692) (lf 918828887755554860) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362584096) (lf 1103458883646619656) (lf 4362584096) (lf 4362584096)) (node (lf 57181383196708) (lf 909808495569223700) (lf 57181383196708) (lf 57181383196708)) (lf 94567328989228))) (node (node (node (lf 4630585349) (lf 1117012562409111563) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 8855473082258443518004) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 5534689829625983565832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 108864000032838) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 954875276826345496) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1080987063388209224) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7969786148149640167432) (lf 14698569875) (lf 14698569875)) (lf 3227925)) (node (node (lf 954862087519248516) (lf 8486421093999130017820) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104465954029718) (lf 1080983764853276758) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060489244874) (lf 7969885229540465754124) (lf 122060489244874) (lf 122060489244874)) (lf 85770966892568)) (node (node (lf 10805829783) (lf 8265123224305089069100) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 1103472078054785036) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 7969786155846221561878) (lf 131407143297191) (lf 131407143297191)) (lf 1026919680147488820))) (node (node (node (lf 1105927) (lf 126450951569419) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 8043735284817523802176) (lf 11879637129) (lf 11879637129)) (node (lf 5167939596) (lf 6051207670890045292552) (lf 5167939596) (lf 5167939596)) (node (lf 8121147479) (lf 8191327255104513048646) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 136347495612440) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 954875278302806092) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 7453376393276635529224) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195173)) (node (node (lf 48930482233353) (lf 8855419025868775440412) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819341467) (lf 8412724223781565628506) (lf 12819341467) (lf 12819341467)) (node (lf 1008928926708908190) (lf 7305604288900155785236) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 123154631229464)) (node (node (lf 53330676293657) (lf 7822284277342989189172) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 1103490770692259866) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 7969714100451206758426) (lf 66528037642313) (lf 66528037642313)) (lf 9060401224))) (node (node (node (lf 1138699) (lf 1035913683047514136) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 9150611986836148224064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 7305604282303086018568) (lf 7449862223) (lf 7449862223)) (lf 136905573990584)) (node (node (lf 1450129) (lf 7084324429206577840156) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 9150621000632472748108) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 6124985642184786214924) (lf 48934106505241) (lf 48934106505241)) (lf 3260721)) (node (node (lf 18143888236557) (lf 8043591158634331406380) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 1026943867457142880) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 747678908983590932) (lf 6913040483) (lf 6913040483)) (lf 954848892238331932)) (node (node (lf 1008911880453079184) (lf 7822338320538517733428) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 134701583761450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 7969885240535582031904) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008918475777507404))))) (node (node (node (node (node (lf 548869) (lf 1117004867103031372) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 954862082821095476) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 134703731900490) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211047) (lf 7969885242734605287460) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155211) (lf 94563771711512) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 112155958018120) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 6125039683181291503624) (lf 13893198023) (lf 13893198023)) (lf 7449862207)) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1008922871206690900) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865737) (lf 7231790286609372577804) (lf 66526426865737) (lf 66526426865737)) (lf 3162439)) (node (node (lf 15944663597068) (lf 7527136367765052981292) (lf 15944663597068) (lf 15944663597068)) (node (lf 1432179870104141854) (lf 1080987063388291168) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 15504023779) (lf 972878684514615316) (lf 15504023779) (lf 15504023779)) (lf 1035913683047514123))) (node (node (node (lf 1204363) (lf 131950455947350) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 8855419039062914973748) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584202800) (lf 882802290967740464) (lf 7584202800) (lf 7584202800))) (node (node (lf 112711552966797) (lf 105560230330392) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936768500368374268044) (lf 125351037157448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069697327248) (lf 7969741112153366380552) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3178765)) (node (node (lf 117108525670547) (lf 8486367050803601473564) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098981675520925844) (lf 1026937270387376212) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 136354476007636) (lf 828750301761896460) (lf 136354476007636) (lf 136354476007636)) (lf 3211625)) (node (node (lf 2214846491) (lf 954857684774584364) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 1103473177297993736) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099004218327990436) (lf 7969687076654419230742) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 98965106786356))) (node (node (node (lf 4630814725) (lf 1035951066443415563) (lf 4630814725) (lf 4630814725)) (node (lf 1324114368627269638) (lf 918839882200711232) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8043708269824413548682) (lf 6493920521460625080328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023651) (lf 130854232637544) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1008922871206674456) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1117018059967332424) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 891813890416492552) (lf 48384216547396) (lf 48384216547396)) (lf 3293463)) (node (node (lf 10256777031044682629126) (lf 8265096193911231774748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 1117015860944044118) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 5903633724897170210836) (lf 53332690034775) (lf 53332690034775)) (lf 9060286488)) (node (node (lf 14966579355) (lf 8486511174787770613804) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1103490769752735756) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 8191237156723686408214) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 98965375500340))) (node (node (node (lf 1122439) (lf 136348502524010) (lf 1122439) (lf 1122439)) (node (lf 12416589961) (lf 1008911876090413120) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 7010438362724686807048) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 972888577166475338) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 123152416636952) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 1117004865827684428) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426780905495) (lf 7969903241739952013320) (lf 65426780905495) (lf 65426780905495)) (lf 3260711)) (node (node (lf 10404368998033204142090) (lf 9150593952646429409308) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 104466222497946) (lf 8486529214475047567450) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510329944) (lf 8781343814799604269076) (lf 6510329944) (lf 6510329944)) (lf 9329000472)) (node (node (lf 87046201075363972919787536) (lf 8486367063997741006900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 1103478676735262756) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 8191093047033168429088) (lf 61030076604459) (lf 61030076604459)) (lf 125353654517832)))) (node (node (node (node (lf 286739) (lf 1026937272601968724) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 954862084163272756) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 134702925938750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110620845065368920025317422) (lf 8781442903887011250214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 98960878764056) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1035940071326974024) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7305631303900850290696) (lf 16040714439) (lf 16040714439)) (lf 7382745150)) (node (node (lf 14161207443) (lf 7084360458003596869660) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1080980466318360660) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 8191020978444014092300) (lf 53332287234073) (lf 53332287234073)) (lf 3293511)) (node (node (lf 103914654638235) (lf 9150449846254446313516) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 9150621013826612281444) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 8191237155624174780436) (lf 15504007331) (lf 15504007331)) (lf 1116978477548142603))) (node (node (node (lf 1597587) (lf 136347495612427) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 1008905279691817012) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177905) (lf 972874283515314224) (lf 16175177905) (lf 16175177905))) (node (node (lf 7527046286980976582794) (lf 5771952152) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709974640019669132) (lf 136347495612488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 7305676339897124077576) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 117110136348821) (lf 85767678918684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819308711) (lf 9150621005030519259220) (lf 12819308711) (lf 12819308711)) (node (lf 51683154083866) (lf 720652913172807692) (lf 51683154083866) (lf 51683154083866)) (lf 3309935)) (node (node (lf 2080595991) (lf 8486457131592242069548) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 1103490769484300296) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 7305631311597431685142) (lf 61029942616135) (lf 61029942616135)) (lf 954862086109429812))) (node (node (node (lf 13221568645) (lf 1117015860944044043) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1008911876090298432) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 7453151213295266594824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 7969885260326791331908) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 1117009263874179096) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 131948912394312) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 101164197412872) (lf 119311307530437) (lf 119311307530437)) (lf 3277083)) (node (node (lf 48929945346069) (lf 9150539909450900865052) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 6376087639) (lf 7305586274501646270484) (lf 6376087639) (lf 6376087639)) (lf 116557292929048)) (node (node (lf 1318945) (lf 1026915280154820652) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 134702523645972) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 891795196571336726) (lf 57731273498697) (lf 57731273498697)) (lf 1116991671687872523))) (node (node (node (lf 1122313) (lf 1117024657037197323) (lf 1122313) (lf 1122313)) (node (lf 101166211170440) (lf 981890278997311552) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 7969669054559328321544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139304) (lf 1071975465952804952) (lf 8121139304) (lf 8121139304))) (node (node (lf 9731940489) (lf 1117018059967332376) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 8486511192379956658252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106603593) (lf 8781623031379431981064) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 120407060603027) (lf 1035913683316555804) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548469) (lf 1035947768177016922) (lf 1548469) (lf 1548469)) (node (lf 6510280736) (lf 7305631310497920057364) (lf 6510280736) (lf 6510280736)) (lf 136347495104523)) (node (node (lf 123705863938193) (lf 98961818452020) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 1103489671985922086) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830449360938) (lf 891813892027105312) (lf 58830449360938) (lf 58830449360938)) (lf 9060565064)))) (node (node (node (node (lf 1106053) (lf 1117009264881107028) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 1008905279020646452) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177349128326) (lf 1103500669249847366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 7969885243834116915238) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 1026919677798285336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 981901273039798344) (lf 26391299260428) (lf 26391299260428)) (node (lf 16175079631) (lf 720650714149552136) (lf 16175079631) (lf 16175079631)) (lf 3252619)) (node (node (lf 29139004465171) (lf 8043591149838238384156) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 8486484175180238897236) (lf 3557179412) (lf 3557179412)) (node (lf 103972048137830297584173080) (lf 675616916899020812) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3260747)) (node (node (lf 103914654638229) (lf 94565114118188) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 1117019159479009382) (lf 1581121) (lf 1581121)) (node (lf 57181383442500) (lf 8191246162823429537812) (lf 57181383442500) (lf 57181383442500)) (lf 1026915282369413164))) (node (node (node (lf 872488965) (lf 1008926172627337306) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 1026919678201331764) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 7453115184498247565320) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 107764488405060) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 126450682888216) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1080983764853276744) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7231916385199915925512) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 954862087519248530) (lf 85769021095964) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819161239) (lf 1008926169741606998) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 972878683977744396) (lf 122610245066907) (lf 122610245066907)) (lf 3219847)) (node (node (lf 6375596055) (lf 1008900880974135340) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305052832) (lf 1103512759717183496) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 4353927054535982596166) (lf 7305676347593705472022) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 981883684142137396))) (node (node (node (lf 11074183301) (lf 1117018060974129252) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 918839884214009920) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 8781316786604770230280) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023543) (lf 999906876395864132) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 126450683002904) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 8265096220299510841420) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 8191237149027105013768) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244321)) (node (node (lf 18143619751945) (lf 1116978477548617756) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 131948912394326) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 5903651739295679725588) (lf 123160269373646) (lf 123160269373646)) (lf 119855827861528)) (node (node (lf 35736342732817) (lf 1116987273641803820) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336097181763) (lf 1103489670912180246) (lf 42336097181763) (lf 42336097181763)) (node (lf 66528037642341) (lf 828750302701420570) (lf 66528037642341) (lf 66528037642341)) (lf 1116998270033264704))) (node (node (node (lf 9740205143286557491204) (lf 85766739034136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 1008911876761583680) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 6272586614173472079880) (lf 7449731147) (lf 7449731147)) (lf 136905708437720)) (node (node (lf 1187977) (lf 136347495776280) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 8486529206778466173004) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 5682263784414951669772) (lf 66526963769431) (lf 66526963769431)) (lf 3178801)) (node (node (lf 8043492070650799079562) (lf 9150666010240467468316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 1117012562409242714) (lf 12953559213) (lf 12953559213)) (node (lf 15101272225) (lf 720657311219318804) (lf 15101272225) (lf 15101272225)) (lf 810733704162213916)) (node (node (lf 1008894837821505680) (lf 98963160629300) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 954875284410613892) (lf 1103478677137915946) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 8191237162221244547104) (lf 15906676941) (lf 15906676941)) (lf 136348770959432)))) (node (node (node (node (lf 1597573) (lf 123154362794070) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 1116991671688151092) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166964805) (lf 134704670769240) (lf 48933166964805) (lf 48933166964805)) (node (lf 1974385) (lf 7969885246033140170794) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 1116991671687872536) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 1080980466318344264) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079569) (lf 738665112659066888) (lf 16175079569) (lf 16175079569)) (lf 3227913)) (node (node (lf 29139004465157) (lf 810733701947621404) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 8412724220483030745172) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034163412) (lf 7453178237092054122508) (lf 15034163412) (lf 15034163412)) (lf 3277145)) (node (node (lf 846764701413228684) (lf 8412634126500250615852) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362469408) (lf 1103463281693196296) (lf 4362469408) (lf 4362469408)) (node (lf 125909316706469) (lf 972858890352525332) (lf 125909316706469) (lf 125909316706469)) (lf 1116987273641295879))) (node (node (node (lf 1409392645) (lf 1117012563684425818) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 9150620987438333214772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 5682263782215928414216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 64877763379250) (lf 1071965575314260038) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 647215) (lf 112157300195352) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1117015860944044104) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 792708308187611144) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162391)) (node (node (lf 1237015) (lf 918820093004709916) (lf 1237015) (lf 1237015)) (node (lf 135252682408102) (lf 1117012562409111638) (lf 135252682408102) (lf 135252682408102)) (node (lf 122060489244826) (lf 891789699013197836) (lf 122060489244826) (lf 122060489244826)) (lf 85771235328024)) (node (node (lf 12819112095) (lf 8486484153190006341676) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1103475376589717516) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 891813891356016662) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026919680415924276))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 8412670166292385923136) (lf 12416508041) (lf 12416508041)) (node (lf 13758980293) (lf 6124994647185017716744) (lf 13758980293) (lf 13758980293)) (node (lf 974951) (lf 972886378143219782) (lf 974951) (lf 974951))) (node (node (lf 7600842271574581133446) (lf 119853881704472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446959) (lf 9150539935839179931724) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775721031) (lf 7969885227341442498568) (lf 52232775721031) (lf 52232775721031)) (lf 3227941)) (node (node (lf 396334361072549908) (lf 9150566931048665137180) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 12684976283) (lf 8486511200076538052698) (lf 12684976283) (lf 12684976283)) (node (lf 123160269275294) (lf 7453178241490100633620) (lf 123160269275294) (lf 123160269275294)) (lf 125353386082328)) (node (node (lf 53330676293649) (lf 864790090273521716) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505183301) (lf 1103489671583268896) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044900) (lf 720660609754202138) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 9328836680))) (node (node (node (lf 106507) (lf 85769020735512) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 9150620994035402981440) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 7453178234893030866952) (lf 1695947) (lf 1695947)) (lf 2007277)) (node (node (lf 1204243) (lf 774704902646890524) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1080976068272013388) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 6272559594774731063308) (lf 66526426882073) (lf 66526426882073)) (lf 3309873)) (node (node (lf 15944730714125) (lf 8264952087519248678956) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 9150612004428334268512) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 765693307493105684) (lf 7181475939) (lf 7181475939)) (lf 85771235803164)) (node (node (lf 1008911880453062800) (lf 8412634130898297126964) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276964839556) (lf 134702523875376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1957999) (lf 891800694129475616) (lf 1957999) (lf 1957999)) (lf 1026932874287022156))))))
set_option maxRecDepth 524288 in
private def p28414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ae60458eb88957022c2554e8980da3a22748c0fb1d2102c604380b0815b021c05645a58ca21692194c65506510cae32a832a88930234224444d811a1132142c08b0509136632984d88157021c05540a9810e02a2057c087015d052603481488b4719442d145ab8ca216aa2d3c6510b4d16a632885a889bb194c26e44d78ca6135a26dc65309b50cb632a832c864b1954192467b8c9e19ea73ec0891cf905de0448176883301b420c441b80da106a7cec66506113a7632a8e9c9d330f2474c4f9b809e1c827ccc081020605ec0b14f2b81d63caa695cd2b02fa05ec6854d2b9a5605fc6b846f9857203b41cc82e88d9f020c0d886cf02c51bbe37c86ee9e9306c40318f489f2f15dc2544f95838215cc0fb4ee38ae607e220ec06d08391b3e367827c8e0715cc0e0855e8de73a8c2af46cf8de61b3a374c7250e051b96161806303620e1c3728ee28da31b4437446e58dca1ccc3804f93836a3bd238dc7050e351b2639a86c89f2304040a581409f1f02240e38f829f1b06f406f4f51891e3d42745c04f1d153e2e16a861c8d6b0d24099424380c6090a060c6b5018101260248e8a9f130bfc252469780c61a5a7c3c0fd0902037a7c2c4b31d093e0e07e8f818906037a783cf0701313dfe17b80de9efb020c7994f7b8a962ce2383c7070d353d167a281e69ebf0efc7af4f798a962cea7bbc0fd01bd3dd615e8ee29ee703f47854f718e121c5639b87149e17022c16480de8897023422546af80be030435787350d3601d40028ee48e17030478581428d67030435786b30e6a1ccc34d870b00e6001c206444f811a113a7b7c06b0596037a7a8c2d91ea13db624185609ed700dc04c4f698d3e1bc27b3c0eb08e63c7a7b2c0eb08f216cc78f4f63893a037a35cc6b901813d8606086af0e6a1a6c03a4f5f8bce110278fc42900be3c7a7aec6af01813b9677282429eb3017c7ac4f5b85863bd203cc05f00f13d6601d80709eaf054407482b71de93d562d6861c9ea7017c76e4f518b7a18727a7c05f007a10bc0394f4d87320bba77ac05f1e2a1c943748241001e001477a4f1580be1a8c3638f149df300540608ef90d251bd639286f49e9701a40e581488e231c1438846d18e4a1b42783cf0701811ac635880c09df7030477d81629e9304140a04f478966151c2974277810609da7a2c6c30dad1bce39686f28d5b1bd439286ac9197232c08c811d1299232e465812110fd3d0e258850b09913d062ff85c08d6f1adc0604f3f869a0eca79ec255067d3cee12d83449e7319842a5868c9db33b644e24909890a037a077c0ef12111bb639a86ec8493081c2da82489e6f1ccc3724f358dae1a7e399869e9e57018c7954f3380c2030478581469e6303ec2bb81fc9e5f1bbc37c82ea9e5b012c3904f2b807201c2354c7370d513b7e76f82ea8d2f030435986970dca091a78cc08300c6081c78c82790dc63ca639b86ee9e4f07c41dd4f2580c63c62791c1a702fa030404b8f078d5e1cd43534909810e012405446e19212247410e89688d33012402581a08d231b8437486910d321a6c3878f069e431acc0604f1f81821abc35986910d2e1a6c3858f079e0e01d278ec7330e153c6e37487250e1d3c6610382429e2f0efc27284129e2b01c400181409e27025417486a90df31cdc37c4f11811a3c3e23f80de9e1b3c2c0604f099e120302361c7330d853c2e36187330d653c2635a8e9f02811bfe34c86fe9e0f001c20746bf8e6a1afa782c061007603a40a88edd80e2030476e869a9e071cb43674eeb9dd60302778cef10dc13c060d781409dff1cd43704efd869a0eea365c7370d951c1e39a87069df71b2c77cc7370d611c5e367872d0e2d3bde36981e29dd73bac35b46c58d8a1cb43734ef5828201c4779c6bf1de31cd434d4eef8daa1aee39b86ba9ddb19843454e97811a3a5a775c2411dd31a643744ee78afe17a2772c6e901821a6435b4ee3840e0902770c2e91dbf030437b8edd8e6a1aba76dc5490acd3b662a789ba9daf197c3454ed58cb219ba769c1d50ad13b4632d85d50cd93b3e32c868c864f19541934ecd8cce19e6327834f0cf13b2e331840709d119de33386769d93193c33c4ec783ba15a2762c20d00653b0e0ee839c9d8312cc2974ebf83b20e7233bc64f06b219ea184c64f0ced0be618482f901bd3af6016802f0b213aee04e81ef033d3ae610882d5050912ae16882848943128406584aa9d6f194426b4eb589de3ace25784c69d63006c01783f69d5f082c1b44ead86ca0da4045820b05a60a12755c08d090e0f242274ea985d61b8439a86f69d4f0dc41b44ea586ee1a12751c0cb01b607da20ac06d08293a863868e9f8e5a1b1274ec36f06493a6e06880d700650836106864c9d3301b424384149d2f12242274e95864204ca749c49101bd1c8607a807b80ce01ea0ffc7350e4107e60ff80c703f119f6327867c9d2315d42adc4830951111e04683c3088d105e240806d0782105a2abc55b01b6155a747c1c10aea120c2ae4e8d80ce120420b4e8b80ce03dc03d444788be11fc2234e8989021052743c23d045a00ca742c43b0a593a0e21d85329d03197473fc4ff0ce139f608881769cf712dc25c80329cf319c431b83149cef0b8c3144e758a8e299e259852c949f299c27b84fb149d299e525850d14cd39ce5358a7909ea294a738c2e30521) (ReplayFast.packedGroup 6 0xf843ff508b87c60f743f24e7d85c60e6a206ce7d08194226686815519e91ab614586aca10f015c09c46ad812a1ab413b5085835e04140b14fdf9f561aaa7ebc0e3006e3f5c2ba84a302f23f7a841c08b05a6037a840c101020a33da385c0610e1541fe145820704ed41f6102828d04ed41ee2c690798cd2193283bc0cb01921862377c2b505d21bbc13b4f0d88f616bc207479b890e1e6a0a2c1a91e1a051283ac09308b941562f5902f870209d41b1486187120d8a423c0a7034520e67e783ba902715f42cc47c3895e13b42644787845e0c9209ec6671d9104de09e801b026d1d96301868a87ff0ffc03f87c30f0e02040c2818710261d9442348138f861e1c41c88610a3640bc409502d8cce0c2280ec4d710bb192c2d1485587aa13321acc35907663b241c086570d1520962a984488fd712d426b47c386e620e4430864f203a1a123b2c1d50ec91e6e1e4841c87ff0ffc42e81150fd6415432484d7104a204c25784ef09910ffe41c88610c9e0ffc3e1879b100317ec81947c38fd60f541ff87c3205a204a3e1c3ed10aa20043e1883910c20d5c33e480180fe020c22bc21d05290ffe40083d5010a01fc22b43f587ea007c1ff507388ce0ffa838c0f3015940c61e183f690bb20e443087eb2062204c327885d0d0a209425784ef09920dcc3c3902f82361d9242ec7eb2062204c042807f10ba40ba82ac83910c219ec41c835110c120e641c9055102641042759031a0621362837c5490ad141b625a84d8a0ab196482a8670a0d718ec2cb5069896a136a833c171034141961f684daa0c70c143185061860a0ee282fc5030ce1417632c9026a0b70dd411b832ca0b3192c2d285a300b60f141fb5057845200ca82ac4f11049414e1ba8684a0730fb42d44839a0a620e408a8081010a01fc8078533030e204c31e90390f0d414e8298115010201fc0c38787209a05c476785450a7d414e08a84ad096a204c412905189e21322827c6030bd941361c0904b86e605c41b2504983e20ed2823c54b0acd41160b8853ea087162c01945318a9214c2818c081010a12b425a9030a0831964338503f860a0eea81ec4c90c6a19c281dc1dd0add40e609783170f8540de2c58589006540d625a853ca0670dc434250318a6620e2817c80107ba115a816ceb5104940ae32e8670a05307bc0f580dea04f13ac3385025825e0caa811c2e3052540860908186a03f082c142501da03a200442ec5f710ba406c42a501d810a01fc22c501b810a020c808501985f60eca80bc1cf076d40560ec8184a027120c24f80dea02315fc2f7500f896214ca806c0630e1e3c747748f210016090a805c08508ee1caa804c05501553f5e07d8fd6a00f0efc2148707881e1c1c03a5005838203ec7c04ea180c213945278ea1028d400e15c8399070d400601e80eb085e01d27ffc2b907321adc37483869cfb1c1c03945378a6e39f27fec64d041a00cc2c4823e9ff706d40a042798512081413c4ff98ca61a1219ac3351d113fde0e481489feb07342af4ff38a5215622ddc5710b73120c2af43cd8b7216ec3264335866a0f2e1e683cb0c993bee04182bf1df53fc61be83249fdf3bc41214f499e921b141204fed82023dd436281409fd70ebc3424fe980761b7a7f3c57503f93f961d586849fc70dcc1b44f8d80d23e327f0c0d903e93f7e22880969fbb00dc0384fdb81f212947ecc62f0d093f5e2ba81fa9fab17cc3424fd38362058a7e8c38d01bd3f3e16681cd1f053a4e0e68e929f9b00bc20a4fb589223ed27e5c2b70b6218843074e9385b63a4a7e4c48d08353f1e35e86aa9f8b3cd40f14fc38782123420a4fc189023efe1e084149f7b193c3424ea9856e16c43108ea904853eee27281469def1cac77b4fb9805a08fa7dbc17902653ed616d861a9f671a7c03a4fb1809a01ea797c2db0557123c06f42a785561a0c1534279856a3cbc13c4faf805a0c9c11f4fad8d561b0c0a04fab8d3e01c27d4c0f308d602b27d3c3c107f53e960288fa381e602a27b4cf6900e13e8677980709f230f1c1e2864c8dbf01c47798f008443088436f86f09e27039c020828f1e253e1e07d84a29ed7041c0a44f67891e106a7b2c1511e013d7e3718f2904f93d7679b82409e37091c78d840e9e2701fc7894f0780fe3c1a772c0631dc93c8e0728f229eaf012c03d4f4d810a3d9a78cc2b71ec91a4603286909e0b06a478246cf857e1b3a78bc2b91e9939ce0428f5e849301941244a4f88ea3c5a39bca4f1ce51cd60d48f908e6701b47c3473183523d5a397c07f1ed51cb615e8f1880eb017c03a407180be01c203bc05f00ed01ce02f807282c702040b1424180c6090204cc07f013109e6041827882cb02040b24169810205a2208c0650821103e032840e812b01fc04a443f810a10fa206c0650819104e032841282cf02040b3424580c60912123c063048d051e0308146828701840a1414580c205120a0c061028110f6042843c812f01fc04b427d810609f2220c085088109ee041827a802b1ccc00a471d8e661c7236fc7330dbd1af639986bc8e571cd47ae47138e6a1c4a382c7050e611ca6382872a8e4b1c9439747238e4a1ca238fc72d0e451b76396871e8db31cb436c46938e6e1a4a34ac7370db9005634a80148d271a4c00a4f9f83620afc1c34f7580c63dd2780c10500c23c027ccc1a71f31)) (q (ReplayFast.packedGroup 6 0x5c0118bb3193a33b425191290642421c210813319aa1a143e6c37f216115b609e85c700ce149466541df8eda19c476886730cae1d8c2ed911e808304f4020915b0ad9010610a85c701ae0314035806709520104316826c8333161c2d24041a252035c06284a309520854035806722ee09bc035806d0b86114410a813d00ce0174010801703be453c2d585270ca61a1418f813305fe064c0cc87cd10a632a46798c83187611ec162808100823c8a429c5d50bb6214a0efc06703be1a145da84251765077e035806d0b8601a403383ab1c2a14348478cef18de329c39d87d308f60b140d4820303be3b928bbc06b042a45c6033826ca2db008400b8139026a195488d4eeb856e01747754f058e2a1b8a736c0851e09385642f84071059171e2e3813d22da45dc70a8e2722b645d2713c4271cd938568bb806b00da170c09e80d7018a01a4275914f0a4e194c8be842322e2385425491290c5a45cc71387311bf145f609e85270ca601ac03685c301ae03140348e191b9e12a4894862d22e638ac3988dfea2f706a477a5177827a10c4214852522eb035c069806d0abe39728b6c5c700da45b48ba8431085e45dc8bd8c1722f237f28bdc13d00da453c6088df522f344a48b95177885e04f4036806922f2453c8bb8dc4a2f310c409e806d00d2372c8bbc1510eda17543b15175827a456c0369129183201a46e7813d22e637fc0a887630cda1db28b6c13d084610a4213916d0a4a39528b9d12b0d0945b6213813d0b8e453c2148e6d81ae45b473651719ba2453c6e445c78b8e10a48b78da09a9335248958d769a9301746a481a91db945be06b916d81a6157a2e3c0d701a601b42af8d968b87171c32385c2a2d7034c06281fca2d301b471e5167827a456a71ed1670862109c71e51679c7210a47214e379c6e10bc2118e3c9c6f38d42148e36a2cb066405451639fb209c27e3c0371fbe025a6ecc1811f8d347668e8dd902fe34a268ec18102f634728b0c63d0c6e13a28afc06d00d236bc0a68d6ea2bb19643444145858605128adc50d09ea20b28acc4b50ab1455e09e8524a2ab080c8865153827a14728a8c025002e17cc2f883f8a29f1354293514981ae00948a450a3835e428a8a6c0d3004244040bb47cd8f421f3410e8856a29708742ce4fc7812e3f1c09151498be61122383c013000a1c1a8a3c3511d9144961b99124a28b17c42d15143895e3b2a8a0c37706020eea6b5c06900ce35aa89fc5f90d09445e333834b222d44f6036806719de16d466f513ba27644f440f850f0fb944f627c84fd0fc144ee3ad874709ea1d4a89cc06d00d2019c6758c7109c6338289bc6190b8d44d632f86070d1144ce665815318c935ae6a68d6b189201a40339131829631926b5c0691a9a019c6454d4d9ad605440ab8d4c9ad735ac0a68daaa25f090c36281468f0b1f0488d8784a25b44a4342512b81a603140fe837903ed44a606b80c5095217cc2514c9580d2019c6388c950296314a893c357027104f61a8813c908f0dfc423512582e20672891c2dd04d93526036806b00d205440ab8d491a9e16cc6aa51218ec6447e889875ea23b0dbc342511b86fa1a123bac36d076d1d0e3ba8742a2331d8c3a384070ea5445e0358069068544562fc85aaa22701b403591118b0e1712801c1ab2005443e15b900ca21b0adc77246918d22090a885c28522130dc41b2510783860522882c2030e4b0b141214719891e1072307c0db019607f221fc43f0c1e1c9438c5103815244061b98684a1ff14ac0b446ad856a1ab287ec1af020a051a87dc3d10c991cb6165829d041e0a12172c0850bce081c77282430e5a1bac17287050c1d43e61f980570b5143de24583d1089143d621a8540a1e70d341da50f182920d12430c36d10c11d0e39e874f02421d0a3bad0f10eea04743bd50f1823604643d750ef81260622876c36d0d0919b632d866ca1d7175c76a50e987c2439e2bf8596a1cb06fc84150e3a1ae18e42f450e18cb219b286fc683033e067402880aca1bb161c2d150db8afa165a818c5a50b46016c818506ba0d60c5a86cc6031dcd435e2a4852ca1ab1804869c5810bd1434602a80b09fdf3fbc03a50cf823642ea866c08d01121502865c3bf1df143262858766a18f17c434250c59ad6356c0be8d02a18704548604dd586ee021c04583011ba935a61bc80870112430a21cc115034110de21b84391df135662bf85989a4b022c6ac8d2502fa05fc6b44d259ab2021c0458cff02f63492861c1f1033d4306281903ca17f023404490b48ea342fc860874502421d42860c11b02321ec285fc73f0eee04743be50bd9a8a33d40be8d46a17712bc27984c8a17310ec2f750b7810e02240cf50b5896a150a6eac5f505593566043808b011234646ea81811ab142ce01b900788e6401a829c65520a542c61f6823ea15f15242974d2d82fe34b276bc60b1dad42b6108864ca15719341088368a153020c15a86b6a14f41c41bf80aa9ee3157c06384a6888311cc1df84131ee21102852c477077e16d420950a3820a1c2a850c08508ea1caa84fc2c303723c8284ec0f9213706fc06f509988ca1a1284bc53f088d425607c81c101bd424e2ed85d715952b162e885d50b9a2b12848c60715a5423e2ea8e6f1c3616d472f508d896214ba845c57f0b351ffe84180df01120da23ecd08b0fb2) (ReplayFast.packedGroup 6 0x15e425484a30c5a170c40f8429084e386c6e88e6f09ca16d4411481f80da01ac0348c9d08be333c2188e071bfa372c70b8e61103e3962667c06d00d601a47328e0b1c32373c6ff8e5b103f11f41628e6c8acb151406b80c500da01a40338ccf008215e4254862d1b8e337c6358c8f09c2159440f4dc780d601b42e1806900ce371c6378ca7227a13944114dc780ce137c212881f0aca325a667c06d00ce33166638ccb084a333a0cbc06d00ce065c8b48cc719962eac20f8cc51b071f343424197832e004264ecc9d1c9e10c47294c9d885a42c20cbc06d032e3b448ad880b842e305c2168c10842f108c21484271ca9065e2a28685032e15e489441978d0a035c06a80c507623f6c7ec85fb061500466c1880b1b8e00440cb82170846109c14d842900da39543e68685193a373471e4e038042005c1bd91529b9b0354062806b00d20eac1308e0d1c06386c6e8803b01d20544038869b1dfe0dc4185862d1cde16d48824cf3840e3b9210bcd831016371c0088197084e085c64e842900d601a47018e1b1ba21cc47174c9d8aea010472042178846109c10b829b9da2304a10bc4270852108c34287cd1ca9065e4058dc70022065c036806b00d215d410b8e391b96385c6fe8c1701d2054472f842f1c9e1f34342829b0e6238a214dc06d07560984703803b00da01ac70b80d5018a01c434d869d1dfe1a5414d830b0c5a39842d891048537080c143829b0446387c2e78c33857a3c9210bcdc7002201b471e8011086210b44058d831b8e065c2ba806d1bfe085c72947cd81ae031423491510949085e034806d1b9e06a40a880e9183201ac70c80d701aa031401080170e6238ac10b84a508d21a1418f83ab22b1085e03680691b9e01ac70c862d1cca0b1477a419780da39742188e628083008400b831f032e04ca008c80b1b8e3734036806900ce15d40088cc718ca332c70a8c8a8023202c6c18dc71b9a15d402080d7018a01b403480670f9a129410b8011084a10ac5d78c6b191e33448bb815322a230d4033806d175e1a1418f8575191e008400b8c3318fa064c0994c3381ca019c036806918d606a40be81e30daa1b2c84247d380d645c2008c217018a035c252806d00ce00443e9915b22ee30d420f8c328fa7031406b84a500ce3b448bb8c3a802301ac0338ca9042e01b403387d319c63b4406280d7094a4544342807f0aea01a4033805d18e6325c27181530352039464e862d19e60b1423d85b500213276033806918e6138c65f8371193a32cc1458794993b035401182848ff30a3c76f47d380da019c3cccce3083e3362008c70b0fa60044209421780ce031406b84a5176645dc61c8ced22fa0c7c010801722a601ac0338ca700da337c2d985751926039403f806918de06a43fc914f0c5a170c67782610f321f04162847b193a085c77247f980d6019c653806d19be039403f806918de06a406a8023056e1fe4145828519611fe630f805d0ff23b7a8bec067176601b466f868519da45442108cd4a2ef031400b90a720e2459e2fa86848f9b371c03680670f9a459c8baccdf22df33542108ceca2cb031400b9164a2cf1f34891c06d00ce448c668842b19c5448e0339122a2b701b40338bb3175e107c5d65123883e109466c47cd9b0611a47688685063e448c0108017004645b43e68132a247360c4058dc708d23b448768685063e126406a80c50042005c891914f22b30c2c8a9c37f0265453e0368067229d448e03580672245453e65f8cb9084a32f289cc6ff05d1446e0a981a903cd3b4601280170ca619441fd4dcd80da019c6758ce1084a33c26e3c80b1b0601b40338025002e371c2b88ce119e210846e68cd69ca313548b684d51bed203601080170caa203271dc021002e382618f83730265203632981388ff310143ca47d98fb21fe41ef880c9b8f202c6e38423085e01b42b88e629b8f202c0208d830ae2371a6fbc025002e0fec2fb83f69b8f009400b8dc71b9a15dc6fb4dcd89aa446a6e3cdc700da01a4010801701d244e47288e3b1b9a13540d48139026a0c840bc8ed11c1144e6214913909aa395a89cce57004a005c88dc3fb07ee17dc8b64ed19f8a3d626e3c0250042005c6e384d507f60fdc09c81350ca2389e2fb911a9b8f01a42b885771b8e05446fb480ba2ae202a420cccf08423312405c80b108210a471348418082035c069881f0abe44e2405c041027a2134036806710823b44405850722a6337c72790b1885e397a768d1571082035c069806d216239748ac84d69083010409e884d1082202c283851d22e921060208d83027a2134768806d09aa0fb442085db2162397a88fc637062d42c6020813d21622132768c0d7018a128a6c1cd831da1423e0368d5d1ade066c8478d08a16313ec40f4ed180ce01b46268d9701ae034c6cc84311b2a368e2b8855e9b073b4421484271b3e36842b8916e9a93368c31686851b060adc6a44fc782fa3f1a847c17d0e793b460338c531da204f489d852518a13b460338069187a15d46208e150ae2314270ac1530b8f138c3a9404180ce158c2e3804122de314a3e9c70d1e3a3a7c7908009028501068b38563027a171c03680670082149466f4041827a456c020456d8bfe01b403585af0b861d8c0ee90630fa501062e380410ada04f42928e1499b733cc2108cda9c2b035c06280670042))) (q (q (ReplayFast.packedGroup 6 0xb96036806705ca30d4236868506af380c8b242e5835a039402182e51c761a12172c0d500da019c01183570c5e17d4315914919720a146728cdd056e32bc23e85b105c90d5e06b80d5018a01b4033805d0046129422885fb08c20a1466e8caf08ea0af4783828b051a32e41308c9a863b01040a2832300221ad4036806b063a0d5c28d872f0eb616cc2728823105a170c2ee862b104d1cbe1918795063a1cbc236c0d7018a11b48bb84a48e5f0c8c033872f18750d5e0a28323063a019c1ab8c4b08421f64236872f184d0d5e0208021002e04e41ab85228fb3035c06284a50be21f6218ec011028a0c8c18e86850f2b019c01080170caa194c09c8b9e8e5f0514191806719b2039403f8011028a0c8c35a81ad0eb6139423c80670f2a098465f82b70e5e3baa3cac04301ca0c7423c81ad01ae0354062806b00ce01740118bb504da327c7ec8685094a11442fd828519660af41468f068eb701a40338c690eaf1084639431d80d2019c3ab831d18e51d5e03384211c76312a18ec0670eae0c7462a83731b211d5e272868300ce315464f85ab063e380c3ca87b3043a208235ac323028a01b40358067194a328c2108ca8864735f401e842f18ae0104008806d0d6a1d5c2b185770eb606b46c58d85180a1a144068d9106463a726c8c021002e04ca406c06900da36fc074880c9b1703a42b1806d00d2008400b8c191b32373c342831f026620360bc8d888eb701b46ff47578d6a35f42178c5700da1d5c60c91731bfd1d5e35a8d7d085e315c0a28041002201b471b806d1b32151403680690042005c4068dcf02a21d6c8b684d10d0a1d4c18f854702661d5c0c9853e9b130544662cfc500e11ad66be842f18ae331435a806d1b3133160a28cc48d6b35f401e842f18ae0104008806d00d2008400b8dcf036e44a46c185631bfe03a40a880710d421b640f181790d69360e2bb91289afb01b40a28c571c6a01a46e28c111afa44a46c1815122e637d26c1c06d1ca61d7c1a8876c9afb01b40a28c571c6a01046c680691b8a008400b85771bea05446be875f0eda146c893475f8baa17742ed87630ed21d7c6bfc5f121b935f60a28c5700da394a62bc0411afa15dc62b8429084605143a081511bf135f662b8429084605140348d911afa05446e44d7d901a44a48b98df8998b01b471b4c578022051421184290e82310e27287528e8301a46e441458082004406b80c500d2009400b8741028a0fdc26a8c430852355427284a30aee1d4c0a88d769887019c012801707ee13541fc806b00d230f46218c5509ca16cc41187098cd2444a0a2c0411ca205120cbc06900ce06b40db8c5a828b1144008874108f23b44020806b00ba1c246bf84e518ae10a46be87cd08be11ac2bb8d9d1a2235dc342808501c605440cb81451aca0d746c54c57836e11e406b80d500d6019c02e8c43198a315422f846b093215dc2d98c4f184e310452780e51e3a3c84162861918ad35fe03380691a911c260338741002201a438484e51a9330f46a1c4291aa91c2600887411a8610a4384472f801e3cca384cd4308a211e476880d7018a01ac0348d7d1aaa1f3422f846b095206dc6ce8d11010a0efc01b80e30e12104c8528d488e13038c042806b1afa035402e80230e123c743548f210e5e0af414382851afd350e033845108f23b44069806b00d201740108c3d18861f3422f846b189e0efc62a85b3149e1c2438a843d0a5214ac61f8d8102ee45cc0d14cc580fe02146138467189d1d060208011198a394403680671da21f343428577018a01a400b8c4d1a9e35bc0a88d43214e34243a583730e7a024c1b887409b03034c010837302ed350e033806d189a01a46a781b708a2117c23584991b2634240428475032e3574033806d189a03a406a80c500ba0db41b8835d061636247ff8d80832f05440cb4cc5808200442a280d7018a128c728845f0a3e3b443e684cf0a7a11ac03680691a9e019c6268685229a44ac84781511add20762a0852b10390a6e0ec856e832f03a47e340418022065c6628d831a8636542118429084e0a6c2a28e551b3e1f3402086849b2b331403680691b2a382e6e584311b9d381e71484311c5536560088197198a360c6a1854500da381c0aa8d949c0f331400881971b06350c2a28e0709c21d4a703c06d1b2b365460b80410d0a37f63e68c9c9b8f03ac15b872b0e161a6c00180709a8744ec06b80c509461144035806900ce017401080171b8e10a410b8d9f1c5e386c6e8845f08d603ac15b81b71cce350c850803704da1a9c04b83211f6d371e89d80d7018a128c22884a90c3e01b4035806900ba008400b8d951c52372c70b8c9d01d606dc15b845f08d6396469e808508ea428401b8edf0d4e025c14781791d2a381a6c1d169198b01b40338cc5032e00446c1913b01ae0314251806d00d601a4033805d197a337c6378ca708f206dc67684210b66335422f846b19ce30e452780e7221d360e008806d00ce37f466f8bb30a8a371c0208ced0842360c66a4dfd802215146e3804122461f348918ed10d093736212842b19a1010602085789b8f01b40338dc68acb1a141d68578832f01b403381970aca371e6268ccf98a2109462a4565832e159440fc429084e367a2b2c06d1b2a10c46cc41978022065c03685651c7a151406b80c500da01ac03482610082) (ReplayFast.packedGroup 6 0x39c65a446d83be019c008806918ca2eac18e8c310c561144020845f08da322c1eb81011ff6050c66184e309ca332c666813d1d1e147425a854306ba44b2236c03f020206a47d6843287af0f5c0ef804100ce11b2315c1df0082035c062806709460f5c236c5770aea332c66684df0ea50f5e033806903be31940208c8b1c2a1d4c66584e50ae2333218ec7cd018a005c235869c83bf0104213813d03bd0b960db81db89ca050a020c06d0082076c71b8735008201b471e81db83b60104008806d07ae1cec703873b05ca3b440ed8011008218ac03680c5002e0c74236869da14e1a12315c74302020534075811501ae034c062806d00d601743a7875f0c5610c470c8e5b056e3cac34d869d0d7e1aa47fd8e4b07523f5c3a58e628c57053407580d701a60314036806b00ba385c3158e59056e3cac1d4869b0d3a1aa47eb874b1cb91d7e012801708be111c83683f68e9f34fc2188d3c8e9706dc850474380da01a4705473b85ca1cd676886ab03b50b960ed804100da0b943558c9c8ddb0b8c1cf46bb83e20d4c3a146ab9b0615dc8b9462b81d601b403580691b96385c72482b71f250f5e31582e507ad18ae6c1846d80da37f21ebc06d022a009400b846d07ae32741fb83f909b2192c13085a488db0ec406980c50d0a07d41bf83b101aa03141858fd9093244aa1ebc3b10aee45aa18ec46b19390b960368ed118320a8e2178c1083b70104008806d03b637bc1728ded07ae0c74151806d17c218aa18ec06d018a005c056831d1bfd0f5e03680691b5e04040358de9022a457c01c805d004a005c694807f01c611b437686ab012e11441308de51eb2080c34e86930d760f5c0918df509820fda376c06d1a52038c08a915f0e9511b60368d2901c601a46d7806b1bd204548af80391a3a11b46f981b51eb511b603683611bd611b414682611bc911b6035806d1bd2081c15e80e31ed209da172c01100da01a40ed8daf020201ac6f481150082457c79582b70d361bb435f8ffb1be60b942368d291a3a0d8483f8dea88db004402081db00da0b940bc80691b5e040408a915f00d637a4795869b0d7e3fec35186ff056e03ac062801701520a1c1ce82e8863b10bc2358df485cb01b40348daf020204548af806b1bd23cac34e86bb0d5203ac01c812309820b946fa842f1bfd0b960368025002e0fdc228846b012e34a2152c1a901d236220cac0c5002e065417241db80da01a40ed81a9034e06ac6d28dc306ba076c0d4806900da2f64020801102ae04541528685063a11b40d1873c854b01a4036815701d200e406b80c5094611446e7842f1b8a01c4235869d1a2a1aa421941db808200440ab80e90072035c06281db094644a422882a50e6a1cec342474b80723eaa39dc11500da01a43288ed117b230445e381a3020206046ec83e10f011cd606b80c52252128c036846b0d0a194c3278c11085a147460b472f9fbe10ca152c2a501ae03140ed84a308a20104008815701d200e4036806900ba01c434d869d0d7e1aa421987351a290a9634080d7018a076c2549129002e1cbc15291028e5f1a0406280170fa60bfc88143578576402a0edc0410022055c074803903b60c7e7d586d683b7158c020801102ae03a4036806b00d2078c0c081db1a66347468a831d06be3fb469a431d80da004402081db03020c743e68d39085e34fa18ec06d178e1a120edc17b02f201b406980c50042005c055846b063a076c0bb831f182218aa18fc0c5002e02ac231806d085a18ac3228c170ae214f20edc06d17ba18aa020c06d00ce004406a80c500d2005c5d78cc718d604040ed8357191e052c0d481430d861b5c020831f01ca03b461a8cb90c5611b47f282a3214e1264185431f8ac6019c036806918d606a40a58baf03c60c7c0c0862b186910ce0c084328adb020c10386928867039404b435780da019c5d7917900ce01b41ab857719bd0d5e033806d00d231ac0a78752864700fc0bf8122863f019c036806918d606a402e831f03c61b5c3618734863f01b40338181186a0c76062801702f20b961b880a883b70104033806d00d231ac008811503b6323c0a582e500ce01b42758ce3198e0c743b686750a360c7c24c87690ba61764890431f8e9e01b40338025002e1d2c1fb83dd19a10c76036806719c61d7c1ea843285cb019c0368cdf09f613bc3b6874f0612192426c41db80ce01b40348c6b0aea15dc67084e119bd064e32584da828b0fb4021c85d09b50106033806d2276455c66f401180da019c010801700220514191804122520b943ca8043189a382434240438f2a44a406b80c5095201b4035806900ce11e40218ca318d233648b981b709ca16cc6468193196e18b42e18cdb0ada21120c9c5b3056e03b48068413001a004c886404388f21e5406b80c50946114489484a900d601a4033805d0042005c1de842118aa31cc2729173036e325c65481db0c5a32fc15b8685063e0d5c0998c3b032601fc0218f231905076e036806b00ce170c66d805d058a16d442287630e76104c78e81db1e410b96191814500da019c18e404186460514020806d00ce0b9435a8577191d1ad603386b50aee323235ac067084215dc64b462f80fe0adc07386b885cb0c8c0a2806d00ce0b9418ec841198d0b9635a8323028a004403680670f2a0c746688c4d05ca338a315c46d0d09)) (q (ReplayFast.packedGroup 6 0x21d60ee887495370b543184a4f8a02140c2768aae941b140427688ae8613147c184493588c6110c222808d06e205d41b082810d0a24d4481803301fa08c415849f588fa3c1a49ac64100d201ac1a2490384fe05cc06f485f941a4044507485387020eda422c4c9108318f418b482d85aa1862413c5030a0a227a21fc477087d208e0d88efa9043041c7d7405d8b9a0172356c0e70d592076031909e9027120c7b84811836e3a82406c2c31e910c8e0818322842f085c64e48098c06438a3fdc1b321fd1f662e690928fa70b3484e47b381da3c5a3cac4731ce509261608248832f071c0cb4405838e10123c2c1bd02911e0608691068edb172c409476986a6416a29bc1c70a6d1cee05580550e751d8e39c875b01591d7e2258449079e41123adc01d003e1d5e14280dd08911d4e2da862a8e9f18e4299474b82e215023a1c6830e8305c41b4473b803e0144834844c8e73032406582850062112239ac5810bdd1cbe23f84488e4b045418d471782e20c72384c11d21751c1e33086888df3199433c46b38cca451a206c6b30002003420646f586ca0dac1b88eb88d7705447ad46b581d618aa355c36f06c910461de84108d3b03cc057469385121be2348c48b0c5f0b5430b462b8e0e1a4230ac3e32115077e0ef8d2d1bb9184e2a78f848b8f17642e985dd171d15b630386031591139e4fa8a9b024224d2255c5cb0bb2175c5664433958e2b14560435d9202241c1f18902863b12d429f42e58c9a3e44107c58f006507ee10784aa832f122429c855c832b0dfc8b3418f8c26037430a409989e613e427f8b2280bb196c33740418b6a1c92008c069008201740088099084e10a46e8409980d2019c6378017884a31ca008c011002e017402080990846063c896409980ba004400b912900ce01a45d0868480230174020806900ce004421187568023005c895806900ce0174020801101ae031404c8c5b18d2128c0fd845108be30a4636803f030211cc1df84330d4e1b24389843d0a52360462c8103034e058a04cc4290d0201a435587411b6601a40fd80d7018a128c2288429007203a40ab872f1a2d005e02e80410022026400b418f80d23b445eb4099885215c42bb80690132063c0d68dd2831f01a46d94099885215dc0348db30852108c03480991b9201a40fd8d168133055c07480390ac6060466240178ae215dc034806700ba01040088ba118b631c40cb818f0d0a005c18e80991851005e23c806900ce031400b81fb214e0654634845108c631641de8c6d020605ec295843d0e2e059204cc06900ce01745d08041031e1a142bb857118e2065c62d80e518e60dc404c41e38a5631b204cc06700ba01a40358c5f008216cc23c8ba10132035406281e318ba080c8aa8ee518c60b147f2830b0c5a31d20f1c06700ba01a40358c5f008216cc23c809904c2318c15b8696831f1f343ad405d831e0174355857706b901760c791570022139c0a680410852108c01c805d031e04042b185711bf203a417281e289cf01740c780110082139c0a586b50a4a019c32786ab0b8e108464644e7831e455c02e818f0082019c3a9857109ca335c2108cf0853312c4263405d9da2063c04c80410022045406b80c500d6019c2b684e7029a171c315813d00ba0a6464385b310be214c1f684a30ae2208c2728c9485333b44355405d8f9a009400b805d0e120fe202ec5ad1da2053409e811500d6019c02e85250d56321c0fd845f0ae212646168c91192a0a642398a4f036e3224388862e8ce714fc227462b9da2009400b83fb1bee18ac88986750a4518ae03580670b8e18ac2d986ab190d18ae408811d02361e122e3c0670d56325a2b6c0110296139e020806d00d61d4c88c84e509ce170c2b2c5ff0d1111b62b88ff2880b14e40bb43d7835203b4385435d8ca6193c28e431d810201fc0418067063a30ac1af8c2e863b020404280c500ce005c0ca90a708c631fa13bc2770dea42a214cc0d5018a3f9434283710615078e0d4810105321b0c36b81e3030234ea172c0e903f63e8414cc2e51cad07ee768831c83bf06040bd8d20831f077c0c78011029a04f43b641df8082063c21384290ce5063e008818f0082053c2e3418f8082063c0ef84050ea5077e0c780670022077c649809900821ce40d480671766040402e81fb1e12039414c8c3883f701ac0338ca7056e0b1465e8cef0c5a33b43b483510bba1db20efc18f00ce2ecc04c804103be07ec1d6912c83f7019c02080d3018a063c0ef81fb22522ecc8804299863a45ba0efc0670aea310c675418f80ce2ecc04c80410022045406980c50296324c0c78cd503be07f40fa857509ba33ac272880907ba04741f087fb0f66389c41041df822a0eb489684dd0d75063e0208011022a0264033814b1926019c5d980d3018a1d7c3e68ce703be15d43428ceb0aca13940fa818f103a32020efc7cd22e5026600880670132077c14c814d029e332a14cc1df008201a40338c65084e37020efc011022a02646b5806903be2f5435541df80ce0264008814d175604543558d6a8133019c0ef804110820044033806903be3194080806b1756010406b80c5063a30c401f862b08a2117c66483bf07ae12a404c86c11ff611b466181af18f60d748b1409980fe01ac0338ca101aa017401186a90d2615b41018cad19320a1414382990132) (ReplayFast.packedGroup 6 0xc5c27d84e68fcb0dc47de87e4920713ac81647e599aa09d43a78c89086a1f94808890319ca25d45808b5902420f8c25784ca920740444818121207a2c041f184cc920741044ba47e599aa09d4644808d086a32746ec8d3509d615e407d847f0fca240a69acd35024225b481589529a6b40f45a78cc9895e132264eca6d04ea32746e78d3516fd29b65c98b4b14da25aa64ec275193a33226eccdd9221132766f78b7f193a2d3a664ccc912c137be090903c99ab0dc47de84350e9e09d442f83c9148240cc320864319a937a62ed90e099ab37a451b8a1b140633546f6c4af1bd70f8c2634de9a02217b42ff860b0b7e28d26f2c503208137762a5856887930f2424384489bb31d3c1b08dd38a7e37461e7872e9b9f140c2788b4320222d02644c1711911248e49283e11245372e1ca83628fc300443f0474f8e9e0dc423182ff05593726040807f204104461e781111d36113a6e1c45f08fe135c25b84b5089d36fe47b84fd15a136be7de85249b4b049c0194d9f8ca640ca6cac54f0a5929ee0ec8a7a9b2319842a7868c9b1f11fc2274d8383aa15ba58ac08d162a00ca6bec495089d35ae22f84d69a77007c58ac3c3162916762ec859c9a73007c1e18d2989b633be084813299af1434663c4fb16851fbe00887f48fcb1fbc80880110fc91fbe00887ee96d704545ea4b158266136a520ca43202228ea49ac54f14351d3e5208935162a1d3a475c4f10a062d023ded0110bde331c5ae474f86fe2ca447587bd014e0dfc13a843516d617bc31d874f02c235aa651c115099123ae1bf8ca311d6335c5948b2699af43ac59848eb86fe2ca447548f58cb2142c33848eb8f7a328c66b88f51afa43ac47548f59afa23d266bcca316d243ac5ba4025804a33ba651c37f1946335c68acfbd1665335e13f8281014e0dfc21a8d151f7a2a048078161033e335c0e7839c9a2b12c4053837f086a3ef44338d291a71328e1bf8fbd16ed2c5649a8a4104ea10d468a8ca3162a34ec6c18d851b16126458f4d8b8cb219c46c4c4f71611361613a90109b07196421a8be1202219c424c8d8189e22d026bec11d1e8534ee1bf8fbd086a34ec8088b2a9a7710d4808837f1f7a10d45f0849916fd34d62768b4e962b345413a84351a6a34ec8088b149a77196424c8275086a404482f8b5c9a6b0dfc7de843520222db2651c93514820dfc05387bd086a34d469d8ca30a62435c0b0863d1ad7068469fc115062d34ee24c8d3a9a7b05848074d3b886a34ec32c8be119b619c269dc4b106fe3ef421a8d39a1ae2e2269ac37f1f7a2c645bb865920be12645b04d338c7a0c52666ca45199a28ca696c6030c4534a604681f10936067c0b58f0e9a4304e40d04d1d84a2170a68bc02f003e04e23dec37f16521ef268ac37f165133be06b844e99db11fc2d183d1089d33ae0fe819e947303ec0cf47bd84ea10d442f8ceb0f7a404451c8be1093228aa3dec43504ea33ac3de827f014e0dfc046900f17c20584517819f08fe40a2675ca252022288a5b5d011209e2daa3a7c74f0bdd29461e88a5095370b2454d4c9584223252672c4f10a0e2aaa671c50319b713c45a14abd8a06141c55e4cd78702442a632c3810d1529066328a4098f7070c086817698d303ec2544c6586e22ca6328868494f7151c2b44a518786168a520ccb314a224d413a8435148231945944a419482336c63d8cd721d629ec5b484b120a231a266dca4321d628da520ca4116622dd46548b9b096241445ab4cd989e2255266bcb77096214b42a78b5899ab13c450d4c7b98f62cca668cbe116e933364048a28999340442f7896d198f18cc82f4cc58b0e32b2661c52d0a9e2d0a65fc1d90311165e2be85cb0b2d32de5f08ab49967193c8194cad8cca16fa654c97302422cc2565c6030c162b2a64dc5490a962c12506c5051419294624a8a50985313dc2868a9497c312c486b4a7b824225aa528c93514a2113c012827f011a127406f83952211297e0ec856894a30bfc49a816119520dc423182b114a208cc52f4a6d895e326a52fc49904ea10d47de8a5f202229b458f8531162929b6536900f16b929b6614829b201e256252fc275086a29b48088a5e94db40448078a6c94a332cc1b882b102c232a41198499089e00bc00f813b078610d47de8a51163214c45904a5194a229ec8078b6094f72f8414d8cac94a324a453b8a7b14c229bc52881210a920f846c74cb38932113c0b083c307a209d421a8cb30b46404465aca23145639d450c4cb3886a283c8078a24995b403c4ad4ca986e209fc0468301092a113c012802f195212747e8910899530d840bb81bb076d329e28184cc926b24d46444ca589ee40aa651c4991641328620385b6993f082c2d44a39a02228e22b6c56d159d327609087c2993704848284c998242430264ac20b0b49322629f8645206531ee8758b2698cb319463d8c8789e240aa63dd01118db413c5ca4c6996b22d2c8758b5698cb40448278b4c98bf14042768aaa947317b43018a3898bb3ce450d4c57899a131c09084af12a9312e31d8316988706ec06f4c39842a0c6a618d0110bde2c7c4b0863b185f048418b4c2d82420c6a615c2330b552ca6808904f165130a62808503158d2f86280850315a12f7611982b097b3075445347db80221f6a5eac1d903051ef63de90110f892b1628084ed13dd)))) (q (q (q (ReplayFast.packedGroup 6 0x8361ae8905011a327417c8651088a10d45628a33145e1ee47138a2d03323e7433290dd09d60f541f884c7006612b41064ac5958a0a6a492c4c9099a18f41ea8df3063124164828121193240f4491c4f10a0e2a92482c08d06ba327417c84451bca1ee44f9850721c2175451681990472415a47ec5870f1b19a46fb42f986ba126464482f906ba139c48289250f1a28dc70f478d924a10d46c289250886243c47e821d0f1a193c876892321151e3604684350f1a24ac72bd0ed0c8a3b9c29f85ff1cad23f64868e3511f9243e4908e35121d249651b89251c6a25b2482cc8905f2139c4828e671c3e0dcc0b88fbd16b238545c44e1f923e242c4ba821d1c3e0f8449b4e67972625ac1b98fbc920b322417c84e7086a399c6c289049ce728cc79c8a1e920b10d443a887390e6087484583e1063623fe08e887690e7241447f83e10a02133408e887290eb246477385ff0c620b7443a839e9ccf34841b981711f7a2d3c5bf8e158cc2152c1b28e0b87021a32690c13d12d9322617c835d0886139c6908499193a382c1b981710e820d941698285003a008c35990e5033a04546444e0b9bca2592690c2f906ba139c24c8443086a34847018d859b0a1d02701d04109e2140c4a84d21993a382c0b8874111d60dcc1b282d3050a007401186b321ca380c0ce4a3786e605c470a46b3813a348217cc35d0d660be451b8e669cdb08746164e678932048409e8e63971239863e18b589cbb04f45c94d8183f60cfa51bc121193240f4278849916850be6273835d0d6628dc090843505f2404413a88611b0238bc09e898e9b03048472e813d10af266c1f084cd0a0212644e542f98242110c0468d811cc20db470483891f7a05840b9885703060be480b4e61827a29f26c0c4351b023976090831b062e18ec2f78275051a0a24810839b1bd305841c0836a9b0304f44e84a3786ba1acc0908dcf06ba1acc24c81211932360481e46b38d6628dc6f48e59827a290a6f4c9f70a0e37a244bc60b112e38d44f34e5782e60be43184dd393b60f844efceb513bd225e3058a3e860f0c1c7bf46b3886a374c44b8e5720223b9c13a88611ca21acc4f54e57886a3956808827510c2276c4f2c5db21d1225e4f2836d1f7a28ec32c86710a16225a6e9c4351ba63b9c2ff863109320b741cf81d903a62252729c9fb14660764280856e9ca3182c09e8a3e9c7b182c5164dfd8a060a6a6e9c4351c4e28d43348dd3228e28ea6e9c66b093228ec6f28a2a86bb37f43a0835d1c7a374c71489489ba710d44a68e2712960f246e94e3d89ce0d7471e89b115ba393e0498e4b886a116271ece2906ba139c21a83c91c79386670c8ee69c7b389c71e8ad99c1a2b646e98ada9c7b389c4d689af1ba73b9c489c5ff1a390d766fe874109ce374c489835d127e242c49e8e2912d524f610e83e3127a25d470fc59b0c7215f4263896f19b313ac7ce493d8b3618e466c84c686bb38a42738dfd0e82374c48984351c3e0d7421a893d1c7625b4713864f08fe25a422483cf20f524f61e48435128224ec23f8ee71c4e11242ff893d07a232b21aec43512020d7422a4e1f8e82387c3f2ce3d1c761f948204e3d927608747179041098a422a70fc7411202387c483491391f638a421a891f1226246c71dc3e32022116c14686148e830dcc3a04dd39c52139c6e98e3b086a38f4090843513463834580864f0cce11fc2248e49879e43ea4d1c9a3139e0f8c26584af137138f6335812102f238f4536ce490126116c1f18a6c9c9338bc57c4e3d8242268c4e783e3099a13c44dc4e3b886a38a44c14dd39c52374a71cce2713a5385e10a81989ba7385c2738dd29c6b0db47de4e2b895a058429f4dd39c5638d40908e39012640840b08dd29c7310d47138e2f1c6f2bec6728af69c6b048421a8e351c3e27447138ce5139938d61e48435133e26947738e270bfe268465683d10e5d38ae71584350cb23834546c1210ce20c6c283821d151938be10e831a9c5719640908e2b132b19c418b85070c7a132c1f189949c57267c6e7ced506360c5c2ca8dce9c2f385c714ca510e5d389e2c0860b0bd1387e1f184549c3719942e18ec904b618c2110c2212021385e2738e169c3317fc8314d359a6a3b9c2ff85be9c2f10d470c8e171c3608861f18ee70582116c30a809301220814110907c9c37385c21a83c9011a34d477385ff0b8618c423f80fd08923dbc1e781730a7d385e21a8e169c33404470bc9ff1302383604984588eaf1d5c3ad87631c19385629f86450d0938361b981711a41382e6f289609c130db41c483649c0f19a419f4e03822a40f26fec4e708fe11240188a9b95360a12501c09305291d5e016802f0ead260e4c18a3714060f8c6bcc09308b52c265848b0c9913338c81e466d8b9a19b2273c74f1912139c6bc4df784a217126bcc3711af137ce10a85aa9bdf182c4f34dd982421cd26e7c63d099535e617f82a9055a08c46b3c0f3015534d64ff8a011a2b182c7734ce59f3a13ac422459187a21642273c74f09ce11fc22483d1206133566b38d7902fa344a64ec4bd02ea14fa4a9c3891e7d1f9627889528e6b210426544e799aa09d43a783c919120dc421a87e509ce4044586873509d62c248168b32961313ec54e47358cc219c468a44e7964e2c2439a8661164a17bc2f6857b0c7617fc6568b2b0ce2) (ReplayFast.packedGroup 6 0x232c4398875121d232e4b08be112b1225e659831290f324343de896c86270c4c42bc20d0441205e02d83fa8627083418483128fcb389c516465b8cb619c23edc60b0cbe1a223a7c3dd0c7f140414c44c384a2381a189c13b041a10d43a784c306261f6c808827517c2403c4b381611fc50c4e25886590c7e15fc6e78313208118fe475904089873aac21a84c30fb63b9c2ff860b1a3a2dca261c6590fca15fc6e7904109860c4e31f84c50626422a3f2cde516b91d3e3a78be1123228ac1b9857f0bde09d43f2474f944237945144743843a39e2296c11d207904ee10683090275088623f8499089504ee0bc8221086a08343a7852d02421d0c335847f089e112c018802f003e0f0c11f813b0932397440b821d1af60f8465b8aba902f27044e48e7513711d0e09084350e8612641ae8e2f0eb727045f089c88e8704840bc843514da1d0a296c435144a12c449a852c8e9f08343a784e686bb2da45f08b7c84430834184875b06ba1d3c110820d0932048421a88171dce17fc3058e2f1d5610d442b847f089e0f4465689c717c226fa40bceab086a1f6c23f844f07a2389c40b85ff189617a240bccad16ce2f845bd47db96fe2f845b647bd843a35623adc20d044204841ae8dcf061205e421a847f0932113c01783cf0eb609d471387bd0d0241ec64c8b7a8f7b0da46e581768eb705e46188be10f790d7610684e684430834755875b09ce08841ae8397086a3b9c2ff90ed112e16fe32086430b7d088675584350612088477385ff08fe126422783d11ca232b47298dd28eb710d43ad83971caa1f6a3f2cd3d06d11f6e106875b086a08843bdc65121d91d6e106835d09ce27944ed8dfd093227ca273c47f08950d76106843504420c265288d8e8443288c258852d0a9e2862106c221041a17cc2f885f50d06139c1ae830915ba25344d88093164e087414a827506d205844658186861308342fa85f309ce08843ad85f1129210d477383090c16252a184c5f1129210d41848ee68eb71d6c10682210be210d43bd87db1c1a17cc09e8ade8fb717c42fa84351dce205c184c5ff06111dee09e8b2a8eb7088410685f30be217d43bd875b079210d432c866f0b9a2b623bdc5f50be217cc3ad83c9086a3b9c48988168eb70f2421a89ad1c4e2b621aec20d0bea17cc273822112f627f448a80930be6392c4fe4221841a17cc2f885f5086a139c110835d12d6247c485893d127d0d762f985f10bea0d744c181211c5e1d0e09089a286bb2be470689ce844310d41ae87431c7608342f885f50be6139c3ad822106ba348421a87e48eb71d0c727835c8e471c8c387474386ba088410685f50be6139c3a185f10be624ec10e831b023a21e23a1c22106ba08342f985f11cda048421a8e271c6e1964546435d8e861d6c3a1820d0bea17cc273822106ba4524341867f1202048464e8435202209d41b48161030614ec4c381d311051d0e10685f50be6139c110835d0be2241c4cf81210e8633944e84743824219644ca435d886a0d743ad8742869f21841c48667069e36023adc3e3086a11523a1c5f30bea34544d0435d8be217d471389cc84430d74110820d0bea17cc27384350e8638ec33485f3079217c421a8d3521ee0c223a1c5f30be227fc48d80930e8514ee334808d1c12218429d875b215a41ec01947438be617c472589fe86bb0d74110c20d0bea17cc273820d0bea10d42f885f311f62604110897889cf1d5c3a1435d841a17cc2f8843506ba10d410684e7086a434a273c5f30be2182c1aeca011c7628d2184c5f307923472106c35d193a139c10683090fb6119c3bd8651088a02344c447db861208343ed8a37129a252421a857f1d32389c2f4894b0bfe386a3edc4e7041a0c241ae8c9d088602343ed837302e21d041b282d3050a007401186b3072a037a3edc949129e196433785db12590c26184820d0fb526be2a58b0c8fb70234273835d193a1f6c32884451313217c22f85a30c96191c11c8ffc90ab0e7c42a829690bf16ac2d283f120850c261ae8499027a0c2242ac1810635205e4d68d15135d0c26273835d041a0c2442a8443011a10d442f89df1312205c5994989886a2c244f3821d2022356413a85db1311279e6c48b1e93bf277c5938b3321c2176c54e49df8886023421a9041102f2cac40b8e5714c526264308a48920b0c141d9485f935a26c470c898890ab10d4273835d041a0c24221808d0f5e27741b690ed10be191413a853f06c605cc1c58f6286130c2442a890516122cca482c855120a277c595821d1ab2422c2158aa093bf19643378c2913572c7c2ed8a98920b26cc4d584f7134d2156820829b16450c265058a1303b215bc17cc4f7140d08361ae84990612139c1ae82f908ce0834701843512ea24e471389710b0e168c1ea8eb512ad119e1b98c9d088605c43a0853f0c963ab41b285a905a6119c1f88285033e1acc01190e4841b0d7424c82f90ca243b421a8905041a04844ef89e714ee29e47138a751f3a4374275885493cf0be432890ed120a083409089df086a0c245408a530a021324713863d14fe385c18c49df841a0d7448282f913be0c2421a8b891c4e2e142c3845f0b45277e09089df1206279a4efca4f03b2277a184c6670611279e0ec812113bf060c71584c8841b0be432890ed086a08344ed89e91c4e279c86e83d513bd)) (q (ReplayFast.packedGroup 6 0x27042c889cf07aa27544cb84550a1a2a424eacaff13aa41d44b949cf923a12d44b44997a1c217745488997127624da4e0c4b507da25a24d6c5dd0ba2168c2c38ac8923b24741ea8025139e10d44d689e516ea27045b4859d1569279686b863909662d2c4dc821d0b3526b61ea8b8713922df455d859d843a167248ec025135a247426b89e516ea2cec2a586610d12181c5b7865320f6363a4f2c4eb1db5273e4e783ed078611324e7c9cf09cd277e2a49134939f26b42fb89cf16ea43744edcb6f0cbe181c7bc8688939f271c26d8115086a210486b49c78bee21724d6c43513432d845a189498966365249ec93d0bae1774561493d9722176c567491f82c2382248ec4b71b1d243e1e88d8e91f7197433748a780a202a243fc5f70b45212e1f6805d8bee33b2012c05d09ce04ec02e80248e77331c55d405d8276017425a8c9d0e2e126449e405d827a0172397c92912ca25540fc887f0a9607746ba8de7120e04ca110c72f17aa244c110472f8e5e0464453472f97b2060a110c1d917aa15a408c854b11b1017609d8221123a017425a853f0ca643b42fa81610e2e10d42c8872f160225d449d89d68e5f12d421a904109d613dc26b83d508aa2b9202ec13b096a14fc0b087170442017452189e9123e28bc487904085cb17d4819405d844204ec38b891d096a14fc0b089490e5e17d402e897515022e245ea811911ed01761b884b5193a1c5c046805d208213ac27b906d09ae01641e1844901963a6c39d8281055a0b744aa893514d1017625a865316fa212c32c89690ce213ac02e906d17020164172472f8276088438b84b50a7e058448e84350b221cbc5808975150226044eb472f886a04ec11084b50e2e14fc0b0891d0b22410427584f720da04544aa8bd5030e295c049898c8cdb0f0c397459195e2259449d89c8861319c4137c4f70a1a2aaa110c13b061209bc28d847f1b86088422484b50786135a137c26f02760c2447d8025804a194c2f9910108fe113c018802f003e0f3c58a426f82761c5c25a853f1a721cbc09d84b50a7e194c18485f3088605cc046843504de19943268e990af617a42ff85c30c6212747b7426f82760c2438b84b50a7e19b40b985911342117c21a8ee70bfe12d422185f3011a34a426d84d7120e012c33a8631093a3dbc13749a1886a268422f84d709d6159c713854b16911646329864d0b22007422f8d289343389c5bd466d8be612d429dc3ed0b56241c69443098a76088429d84e70cda0c24519853b145210d473a8a1e923b04ec2928dc286130c2448e813a931319a42c7864c861304ec2f9866d0a760c246cf89a1086a3b9c2ff8eab13120f54845821d1a3a38e24c4c9a309ae13ac329843508fe113c83d8989122a0a6c4af8e7512ad26ae2a78549168d0c26336853b086a0c245b68b7f1cea2d3a336c53b09ce04ec29d82210cda24761b9891c92b70da41b282d3050924762f98daf1b8519b621a813b1346256c29d8221061232d4773865308fe370c22784eb079e41ec3368e3d1bde0a6c48e49a38ca617cc87648798c7a21e24d0c4b71af9267e73d902709ad265613a85ee92b714ec4ad844d07860f3c4b4813a92b7256c09d498787020d9a4adc95b208125a626b84db09d604544ac493583b20e7a43cc319126a166a29dc8790276194c87685f30be245242fa8c9d0e2e10d44c389950ca610d4713853b12d1261e43c813b0ca643b42f991490bea12d429f8161193a10d429d865321da389c2f985f10bea261c4cad01104ea21824c3caf7127627324a5c4b509ae41b41e1805907f121e643c89490276252c43c83ed1afe1c5c21a8995130e389c4b8499587da35fc4c4ce2714fd261e1f684b509b6126408a853f02c210d45ea8d7f122925e62c582290b49252e43c813b12960fb425a905d09ad256688f8670929721e44a4c5f11c5124664838ffc90f304ec38b8919096a327429f8959130e10d44c4894b129224e443c8ee70b9e17fc4b882511d32170a4a4c499129229e44c78a53043a1ef4845842b0ace152c5354949896a14fc24c81611292272c10e84b512f1262609d8717096a32744ac893d093229f438b896d096a14fc0b08b7f03b22f5408a84d9169e13ac6ee498782c210d44c2893d0932248451d89eb146629040ec8183030a045414684db13070f548454981812640524bcd08b126a0c6a4b0c66904a20d124acc13b12b2252a4adc4eb1b85256625a904109d635aa4a5c13b096a1c5c64e893c929307645ea811509b213ac2b7493d88fe34ec224493b8126116c0c3893587aa045426d491b87260d8a489c4eb122524662fa8d9f027524567138b8492270454836490f89d62dac83642e58cd20b92483c4b51203016c02b84da841b17c4528413b8276083423f88eb089d23ee22688eb879e0f44465c64f0cce193244bc897050904ee1068309041a088409d820d119610d44758b1d164639d458848eb886a23ac47d89ab1da923ee73a8ed50bb62a52475cb132082144446248cb82762cac6c58b1e90eb12cc5884857896212bc59f43098be20c2209dc20d027617cc273431395e22f84575413b841a0884106831310ae193c09d8435220225945f0895a90af215c189820d10e9225e2c58c9e90eb10d443984b117c2330a439cb771bca2d82189c3130276083444b83090442193c33584352202) (ReplayFast.packedGroup 6 0x222c4a6896912de180c8ae854b11a3410428888d092df329459e496991be1444820494d8a920dcc76783811299259633482510b0e17024a6c855127f08842974855895a18f442a491d8876389a3fec5f10ff9245621d8454917f197427d8670906b064443947e18be23ef2110c16106c9065e11087e1032e22fc1108b630c0620d45b28b370cc2319429d4835844220d45b14837871243c241ac659106a20dc76a85d116be161c2d382390452267a359c64b0b1616246d284da832f065c1f687e104420dcc49f83ed0d65065e3f08221032e24541b9891d127f180c3ad8ae31277153c383493782c23a0a48ecaf3087625245a249158bee1ff6237837310e606443fe48739d5a16aa3fec5f700851d6e21d904f04ea1d6c1b146b395e610ec35947e184422d843f08b89168619842a783d10d191f865c38abb0bba335c870455d822a30e2110c3730be23ef41108b65106a15741f583f3156224544858b5e8abb17c47de8b650cb21f82110c19704420dcc43985f11f7a157421d8af50ffa222c1f583f3151624544858aee922b175476a488b8cb217c43f0c67109d640722aec5f11f7a157442689151afe0fac1f9890a8abb15741ea83eb07e61f844858e271115242e2f886510332161c3348ead0c9a022473d825311d717142e088e7891e1052445c45515dd15762f8855c844317c418883ed08de021c3f0822090e70dcc2f88fbd0e772e2439d90408abb21744b442218be20dcc32883ed08de028c2d185ab0c96191c756816d1ff9065e1b982210912065c2ae8757839a0d92110c31104410f461c0853a84431d5c1e882208bdf152429890d702c218e431a85ef0d1a112e13a898687a31c5c1b98651086a1a142fb844b089a037401883cf07a20a1483d864d06c6195c1c08e270d1a15247bd4757804a1d5c11048559a7e136a3abc4350e2e1acc1b98757086a14ec3adc38104dd1d5e32884350d0a17dc22683cf078625a483d89148d6719445b18e271706161c334864d168a12b46ca453b8cce139e1b9836306ca07ec0b5816d21e111860478292862717dc1f690dc84df180c2f486330d150886012822104de0c4c23084e71bca04f449d44e7939225947368b7c88c32cc44d8894d164e0874230834f21d62cca230ca6108730b8c42a4319811a121c1e486b301bd0a5618c829506bb023c21c431384421184445875b0eae0f3c822802504de088421a84e70a760d741f183128eb708841b9875b02e21d0464e844306ca256c169801d00461acc1ca87fe8eb710d4012822108c2222c473875b17c221cc475834f14dd23ae5f082e3073e077446f453b84de088421a875b1d5610d41ae821d0b3614ec2bd878c91cf0dcc27381711c2a2d5a445c8e706e605c470a8b0c88c30094137822116fa27045c4846111d61d5a230c9c9043a10d44d08b8708c21db45c044618cca05c43a084430a7e07ec416864b0b8109be137846107aa08840128435123a25bc49f8937086a222c0908ca7121525be4e489651af22bc248ec26f08c20f5411085f712de009448e8c5f07aa315a48ecb311362253454e8973166624a448e49738a1a1774870496f964237644b249558ca217dc8804757889a1d5c3a0492985c624d2483c2150b4d11861378221004a10d44838461127e24dc6f2890b886a242c4aa834f125125564aa896b89da411a485c3c9086a242c09087c312d626347068a5692d707640c489b901262b92494c9d71c1a2c02485c90b125225d417186270bfe181c662896e926f24dc49fc9b115ba38344a6492589da3772230c025044209bc48385f708c2249449f836d1f7a25d40908e60927f241c012822104de24942fb893721ba24fc3e18a6916a226e43038918927f04844b789d5226924ee4ba81211cc524de65487c316ad24962fb8b3121ba2cb44d79134923b38d453044618bee1184281891d0bee26b4870491d99522492230c4611661241e012826f044210d45908b87139225944838e0d15e1241e2fb8907171243745c086071276272448cc2e30c4d241e0908cdb1249239e21a8b191cea2c322c8c5870b4d09be110826f08cf1d043ab85f708cd14ee29d8be113b514ee58c89df1659139e6688b3088c317dc4d68ed484df0dcc32886850bee139a110c91d0e2e12d429f81610ca6009421a853b0b2209bc1ea84610bfa0884445c455127d11861ea865308ca1184110d0ed04411186485897312d6167449b426f8b22247438b84b50a7e058421a84db09ae0454445891d096a136c08a85910a7609bc29f816108c2239c1a7822091cf275c7178b928e5f21841c48d8088c3247425a84db022a14ec1378c9d0e2e242c4ba896b043a1cbc1b684611f79164629d826f123a1c5c25a853f02c2009421a8b8713922e245be8591043a2aec2ec88e707aa452a473c4b508861c5c4b2853f004a34a448388e708c22e1c25480fd01f6246449dce3514ed246617181d31bc514ee012853b117f0fb4250453b923a1c5c25a853f0a76058421a84db09ae045448c888b93ca060c0ea88bf1276222a4f2c4eb0ace27562a58954923324742218025193a023448c49cf8a963b4a48cc5f7096a194c25480c50b4616ac3238918932f0a3c18d453b82c212d421a85910bee14ea137c025132e270449e826f21c127065c390eb16f9265e012891d0e2e12d429f8161086a))) (q (q (ReplayFast.packedGroup 6 0x4423d3cf3914d508f61b980c502e219ac4098ead047918fe0b8838d075243b486f80cb0e72157c3a544cd880e397a1acc3491d3908f6861832a82db0d2419340c5818a0d62088c3730bee04440b6823d0d66271c2d185a507d23a1a078c16107021aaa062c99f06e63b3407889870fc2212c06283e9099a18fc51789e312fe28b4518463f9d9a03c44c383730fc2212c06283e9099a267c021863f12f6283c5088a2d13b918fe76680f1130e0dcc3f0884b018a0fa426683d5133e18fc512897d144e28b44f0463f86e61f8431f899f0f4e287443944cd8bee22541b9836902da1334280c34b1d39133688b8e8681e3133402183730a022b5c57484b101e22b8c0b0874f8a9e14ba280c043099a3b342808ad5150a29542a488b11d8e22f2280c4cd0e9e2a24280904715c11d3e2668ecd0e9e14044f4474f948e15245068ec7115513364cf804306e61d3c3f284cd160e2c843098b12899b222c5588b6107ba234c266488b8962222c1ee84c711a713bc28488d291172aec55288098a9e3a123f2c37300861f9444588091162326c2b348b189ea143c4614809953a10ec40487e1153d222e021845106e603c40b089df0fcb010c76687e5121e29723f2cecd0fca222a11ec12b047a0caa445c8b1149a14140ee85690a962a8a3f2c3730086267c766874f07ba140426688df111629ba266c3730d66194426384ad095e133408a832b047a00444e3864d0cca25bc59c474f8e9e27cc5178a0b14420f7421d829919b21f923a7c9c908a21d3c4fe8a0e8e9f1d3c1e889f6939328244f88501208e2852056c1390159267e1888a56834301540d0490f952e222c46248cb82e20dcc4098043121e267c46540c5930e17dc06289c894af04f44094a5187961712527c2e30c491eae00e802d0f55267e25e895b003a1eaa439c5f706e621cc1f8884b133d29061b9875721be28d6065855e912f180c344481392aa010c1ac88971026119a516c2e30c06189a44bc17106e617c444b420d841a28ae2448448912f0da41b282d3112d288e1ee8eb488cf05c4233854093fb0f444fe452d8a1614b250ec16113bd27561b989d4940f17c40cc4a018be216aa4f4c3730962277c2648161022a27564ad801d01590d664aa89d506b10fde08e88ba86b3010c4f4837306b22804078c90f1d5a256c00e803107ee169a056c19d034203c40564a0182c2277c5768ab907ba3ad459f435995ea2afc5c483dd06b127fe2f8811093d30dcc58e8b2316660f4456f4897912e0a144f3c01d00620fda4eac95500860dcc4ea85f113ce4104281850719c62af4545875b1561279e76a89e713d241042158a9893cb19444f249e793ce27a6820850d150a2a5c1e88a9c93cf2b5c5898915164127962c3907893bf12c485749db847216aa4eac373165127262d189c78b1616244dc499f86e6243c2fb85a30b4a0fa475789b8930f17dc00f80a307e220d2487c58b12b51eae09c87aa85f30be44fd8a330a02284a17cc90f104e0be2487c9f30a0e282a425c0c301a212a23a3c0110e8d035e01182130506037a04cc0d7149e270446780991621035e425892301ad225664a80d581aa26e2425cb0716461ff627d8a988f8b10542e146b3811200a44ad40d7957e13bc5a340c5818a035a226ce09071205ac116c1490679035e06b84a88087010c1f68373129a12820cbca43140a10ec514411192b632541b4405d945213dc50a404386e6261c02e83730fc212841b987e10bee212c021846f025a027425480d70d66168a02ec197045a04bc088805d089a1f0482040d581aa0a123e0c4a7112a13fc50b44a78a2213dc448422d89ba136c25c84b70c960dcc4d0805d0222065c2d387c1045a08f47438e9b018a129a3e0d05d08991ed650e8e8111391eae1b9899f06ca06fc0ce444d948628a4502843b199904462ab819706e617c46bf81110b4616ac325858b0b12136c756844d024e04b4097808900663a6c06a87b50f561f143dc87c10c3a1524305843b1cd504462f883730ffa243c0129039045a08f40978ead0222136a4e0c51109ee143445749b986e600cc4d8c16d12b526be4d784ff0a262a924d7c8b309f6234a1acc35916c926b64e28f4713752686044808703411ace2fb85890d66021c41a499f833a068407881fc931b2e6c17189d6906b363c23743d387a600ca02ec3730bee271c26d805d106a11ba0cbc373032e261e25a871702e225ce2a184890eae157a401c3c3089117be301915c87a310ec2f74359922a2bd2184c43b1011065e1ac83f307d60fb40cb830907a212841b986510be21f84876880312172ae4539888b11c1234627a85689117143c81d48038a9217bc3ed843b15fa200c48543d186b2065c1e88ab5167621062a584f50acd0f461ea83730a920f4422e856b011e073c0cf81a302c20454420852e87a30fb4548856709ea2b92184c35907da065c18483d110ab329446843d186e617bc21d904109ee143454343098cb20c221acc8551116065c4b983d1130e180c1ac87078a961c1a1acc9870c060dcc59f89b50c4e0b74171835914c9261e5bb8b3b0a9644d42b38cd916dd0f465bc83d1167925ce1b98d7f0fc22dcc5bb896f8b02182c82a8ed690ab065c2a488550a5e05841b9856b039e067408a831706ca18dc70543d187a23ce24b4c373129b1944863488b832e) (ReplayFast.packedGroup 6 0x16da14ac6f9052a2dc42c68ab6852b0a544df89930b9643a214ac603052a267c2ec8ab28df31be44d447138196158237ccb1b052a1be458b438d86e605c41b2838b071a18d229dc3730fc21c4c29d838107260e5431a87390f4e2cec25784c707c22ad23d3c7a7136a270c3018eec8f4f39f459e84af098e0f8455b473994e229bc4c58603133e1764526471386e61f8429d838107260e5431a8b1b135239f452e463586e61acc021817112b63aec01180df0886154c3a5460d87c22a4a2c6c3e10b9e439a258c987167d129e38488e0887b0d4c1da43db896221d214ac5cb0c02267a02ec49b0926037a021c05d052a010c1ed813d16fe2d0427f88e287b7017414a8043027a41045bf43598b0217aa14ac29500ba010c65290410a22235214ac05d027a010c1ac83730c1a0f6a0b6c3d508a9017602e816d052a18345b0837316860cae2a7832a82db10f402e816d136e3a04444416d887a05b414a84a72081083e2c6820e887b04f402e82950c1a2d940b6813d00ba0a544e5821d0a0604f44d58b47087a139a281c6490d4d10f63308e0a865712cc6c88381127d0a5614a835900ba10f214ad04106b105b60b682950f820caa27bc989006505b61b9816d052a0174195843d92461ff4583432ba0820a5218cc3e709b50a5602e813d1466017409e837306b204bc195884d0d6610f202ec635052a0c6402e83730a92140c28884f7110d140e32c821d0d1a0e041b2831502c218f429744a789d6087418d908b022a1c4a1e8c60313610c6631a829507a2129a14ad0410c6904ee1a6890480bb017430688550c69017631a865900ba04ec33884f70a062c1209dc63507a2237c1b981710f720d944ad83690c92192c1c08393072a0074011827503f604ec82084f70a06269a09dc21d02e219641b982950d1a18ec2a2854b0b321a2c2a085cd0bae17fc09d83190b922d4a393d07b131226e202ec63507a204f4393805d20811c9e31a83d106e605c41b4827506ca0e04767854518ba43d480846c9843a1a9e18d8315022a18ec44584da8c6b1a9c2948359027a0f441b986c90a9218d413a872702c226b42978639843a12b431c88788e4f0dcc1b283811b221a344dd863705291c4e1ea84dc8d9322f450f46a78d4e0d6409e88df0c1a2ddc59f854b1c1205ac43081fb106e19a43ed8b728d4f1a9c0b8813d12151a9e1ac813d06e60d94393860d896a1ee21e8c50506b237941e8450586e605b6097816c887b08d41138e7b0a4a13621f2c227046a00ca1e8c359185241021acc359027a010c5bf837307a20f6e5b688bd169d0f461b9817106ca0e0479c8b4e86b304f41e889cb06b228cc10e8b890f4e271a1e8c9c70a0a0f4409e85e307b627121e8c505138e0d6409e85e307a22ddc1edc91f13bd0f4609e837302f2218413a83e507a20f6a1f2ce0902c2277c51443db843a422c1f283db0afe40442f584570522183407380970d4e1b24389843d0a92277c2b58f990635178e0b88e088a0b04f41b985050bc6271445e89ba8bc704f44e3850506e6178c5bb89df02c20d941c087388bc70dcc09e89c706b214141e8896f02f227240b089df145229cc10e87bd21160f841f285e304ea0d8c393c3811e722cfa2f1c21d08ae39c414885e301ce025c3548726939304f41ac850513910f461e88615043a28a24e4c37306d209d41b283811e722cfc2a4868d0c6e0a5473947399e722d62282c35902e21ce21acc13d0a0a2e244e38359042a1e9e84583e1157d141622689c70f4e0dcc09e89e90a0a277c0b089dc8a0b238428281dd139215a24f4c13d14e628744f1c37313bb3ab41ac47a7827a05c435583811e721e9c76188dc9393152c59f444d91be21841a381fb0899271e09e8b2306e6271c09e837302e22ccc1b4895b12de09d40fd8211165e1eac3348f40938f2c7445e8b109363175c4cfcd590c4a0a243d54277856a09da4c3cded15d925fe2f9910092f717f4342474f89661d3a38fc0c10e3e15424b9c8951dcd243e2ec90e891bf0dcc01689b091a7151434648cb80ae3ee2276c4ed1bd922f679c8f4704430e0411048b3887638ea1a5c66706963b2231ac54906c60da41c081610d1a18d429748b183ba13e42b748ab8a0a047442248959ce2179c48c488b87aa166a439c5490a962cf2409c661112d1f9630187aa852b087414a47e18be63ef23e1d0ab12b51ee60b8837312e641123d7cd330a5d1eae2bf85ea8ebf0c2c136473986e61eac4ad42ab80da0aaa25fc17121690ea61f08298847b0f8c14c411192b60da40168031097e42b2056c01d005a02b2062c19d033e014409c4043847a03140b8899f00860dcc08888130f5e1f841d4446791622a5427c88ac847b04444cf823d06e6031440987e10f7205c41d4c87307510446062817106e6044423380c48c7f234c55284f31165119e1b981711d5a3a741b486ab0ca218fc34284670eae2904280ca3503f9119e2a0875f0ec61ce406d8cea847b08f452b43a99196010c233881306e63ef40b887570abe032c244836521be150c1d486491d9108f606281710d560e0411e85010f863ce44dd47c3818a05c43f2850106e627fc756832b022a1aac1c0823d07360b8c3e18b5a8fcb1f94062823d06e605c475686ab06d23a741c086510c7e1e9c280c3731d5a14023f2c0c502e20dcc088c95b0046)) (q (ReplayFast.packedGroup 6 0xfac2d147ff86f207c481f47df82ae052c631475d8be20fcc4ed450d8eba143428887488ebb1d7428987e28a0f191c1a042138b1608a41258212840313fc28987de815b02b410085071186144c54a45078a16141c45746798cb219e23fec37903e2068a3fac5450af108362a1820d0a7d1f0633485c48f7b068c0cf8109210d1ee602c81388f4f3534645913118911e8677781228ebf0fac25b84da8eb7022404583688e7317c42d2430b8b7215020b7c16f0615119e2af8540881b119c206460d967e18345ac47278e4e35cc62881511aa11c9e3898c6f02ae36c2389c14b029a324a37cc3431fee0cfa359c9ab167e152c5b246ad818e1c4a33cc6610f4114161be85048bdf1394851457d897a05bc2be858d9456150a2bec53d0a7e11240b78e9a881b103431845059d0e04941934503938226ba273c343021e1932266c1250065131e02a8fa888cf0324065861c881b121425143ef8906128a1edc0631b8d0f465068466871b0194206410b82161932185c4bd0a7d08f61c58fd0831708f40c5850909de229211eca5b149213f4451420189e213ec27f88ac831722842798a4a81ab010c24c80d5031624f476a418b804613ac06a902d1b7e2d6206ac0230afa035411e818b040226620c5c4fb031508064c889930a9e17ba06ac02309d615f41b980d5205a080211ec3d11daa176c55684ff11710356011823d01aa2b4c5ad84fd11f108f62be80d50b1a08f4301893b155d0a561c087648403163419589ba81ab240c01140ad81aa02b428484f3155d064659a88f909e62d6a0c5c513110d035e06b84f10a16221a06bc9a709fe221206acb11119e13f455040ad917613bc46e409d936626ec279888c804712c482080ad0ca6008c4bf80a306e602742828191027a0f6c3af857f0f4e035c02181eb06e6062c1b280d512b506460218579071a125c2b040238a0602b41b9802301460f6c05680230146140c282809d06e61ce43d38191130613720c8c3730a0a140c01180ad01461ce43d387248147010c1b984b502e2256c01880a28047140c282809d015a008c4eb8a43031b087418d8315022a18ec06bc88b09b9008e06b80ad06e6027401184dd08d6068a011c043015a141428180230b1a1d6c04e8653025a06340b5819104020a5426b83d507ce19e48458727043a10644e989bb13b2266c2e584cc852b12dc269883484030a54263418d86e60da40cf8275011e115c3f289d881af02b4281809d01ae237c02181eb029207bc1b986b302f2370437c818b031a136426e8d871a6e192425b83ef007e139c33c839306c226e41858e1d04021ab471146f986e605e41b2895b06d237841c9820103f642141858e110d9a388c15b8f5c81af010c0f583730d66035c26c86490df2139a06bc04303d607bc1b9818b1d5a124c06b475b948a287c29dc6610a75008e021837302e21c5c1b2895b06d23aec1c685530046420a39cca4514521d6c5024503a05a027628280ad0ca6010c1b9851b013a25fc39c89d502e20f6c3af87a70f72140c27347b9815a194c021809d12fe1ce44ea839306e6146c0b587ef0cc91ce61b980ad0ca6010c04e897f0a361414268873902e20f6c3dc875e8f43197c5aa475f943e28a42a78a1f14523e14502473986e6010c1b2895b072a03561c980230cc9028e38b88250a850276056865306e625ec1b980430f42268439c80ad06ca0d8c0b581fb0146139c32484db07ce035410582830f7a068c024809d0ebd1ef60f787210ebd028e0518f3103451e8605684d10e72010c28d850506e60d940b883db0f421ee63d386a68e4f0dcc35987268f4f08744dd832b13891e865228985047a27ea39cc3730d6602b4021851b0ca61a142fe83950df30e4c02e867990da219c3d0823d0fe9131e263818b0af1199624b849f0ffd195e1388fb104d518d62e78b988a0b1414056460d88762b9a263c46909b912c602181f106e60e2487944a786a640fa056d041015911861f28324889b0f8c30643a98c0232821a7c9d9043a291211ec5d90223180c4cf40d78d660d944ad8369065e084406b40ad822204f41b9834f015a12c411e832b15cd0d3e1b98b11015a0cac58e40ad86e605c44ad89e301590446021811109320d3a1c6c37302d61d5a1a7c34f071a0dcc1d483db96b20cac5bb43a9869e0ea41ed8b5b1622243c55743a9871a2c7459f844d094e28a21a7c373069e2d64540832b16ee0ea44c689d700860dcc0b8895b06d20a0c13a863503d611840cf434f808612641a743db86e60caa1d4c5f300860dcc0b883a90046256a1a7c373069e15f42c683db098e0cac5ad44c78c0624ec4dd84c714d516361b98b3f16f21984301868b07020d8c13a87aa898f25cc2638595133d15f61b9817106ca0da41698298869f2c4459a8661069e2c7429dc54f112d0ea61b98171146e0d941b48ebb0aa61554841434f80860dcc0b8836506d209d416986350aaa1d2c21a901085330e5431a4111869e044214ac4930ac1044614a811106e60a641d4832b15550a661958b0c82230dcc3f08295022214ec1d4832b15590446333853b121e14a4327837302220584301900f1276292c4c88895133e165414c453b86e61f8429d832b161d14ee301893b134e267c2ec8a94852b0dcc3f0853b071a19e432b8665052a2ad459d8b7516de1764203857d0c0e) (ReplayFast.packedGroup 6 0x15e462984cf1f8224bc62684e5187a1e0461f831d212e0d5c49840bb839e3a2c04787fd002e158c05d87810a6e13ac28d8571020a050c61e8c5309ca41044ab4143820a10a43c0814310f605960a88d54828710a43c08fc103fe3552082c7811f8231346a78037054902ee7e081cf01ca3a2c04787fd002e0e5c2b180bb034e079436a86cb020a05942bc831d1b2e13ac28d84470286364a0b2c2e9210a353a082c39701ca005c2b18e8b0176069c0f286d50d96059c6a4810502ca14a422382ed0ae2207c6674167872e039400b85631d1602ec0d381e50daa1b2c174831d088e059c176c2ed0852314c1abc52b189d0bb66d0852b1b390ba62b881cb09b212e40a441438a5641044af40bb9f82204a00bc1cf02f205f40c083b7002e3f0405d81430a6e35842138d5c828702ec1db80171f8205f40c085630ae21b740c08781028609ee0d681a91aa5050e0c0814283ff36842728d9882871e047e083970286350c6a74143806e039436c40bb802e3f040e780e51d160eac0bc817d03020e5c2b18653189a30fc3c081c5187a06a429b851b0ae2314c23c84e501761e840f386d70da61b0c0ff81430aa203fc294817681773f04626857118a611e4275806500fe0e5c1d083a70d0a311c23480bb1dc2024c8208ae681770ad41b08c44802f0eac745817902fa0edc0e783970ac6194c26084d50af2120c0e683a306da43b41c583bb0f9a0cc413d808902120d840bb9013080a14a47e080bb05d20bb400b8c6a85db15141c080e5072e446c0a986d70daa1b6c78e871d0e2a1bfc1ab851709c60bb465745179d9e145a1abccbb195632e423983bf0f2a138c2098cc10b5a3ed2174c0e500fe31bc66f8ce7197a32c403081a908e60a2c15a8ee081770cc402c8357006e0394174815d084e446c03881e71b7636dc35180bb051644e2174c03701ca181403881e70d4602ec0d486ff1b7a36e414582e88c0b05440998dbd1b720c843778db486af00dc19880e50dae1b6c34f86ff00e205740a88db91b7a0bb614582b505d109ee19887cd039a03942b188530cee01840d481e70dae1b5436d86d30d3e3ca437f8fdd08d2120c63c827b18ee022c809866d0c3231fc1ab8c8484f701fc14582b504f61cac17686050c3e186464248539b4e31642188da88cef237c64081511b4d0e8e1d1843c8757073c1d583b586da0ed229bc5790a6e13621d5ce8b02f20edc0e786530cee15e426784d51f82214c4c883ab1fca146423480dd01b611fc29e8177005a006c01783f906c617e41424991839e1dd236cc1510db1214e0be8181102730fc36ecd5d0852359236cc31f03cd19de0e7865309061dd428cc3ab087b1a142348852876f073c4d28683076e10f433b83b7134a11a434181cf09aa15e4241817d1d16158c32987cd0db2214c1dd83550a320e5c1aa8331133a22ea36cc381039e15e42a28ece8a330e042a2808f01120d847e783bb13220c84153451586aa19f21dbc9a50d06073c33b84d50af2134c02c817d01ca3a2c1cb856309821454409899f076e0eec19889a718b2369c4cc86a10dba14640e68469090615142b086d91296150a4d3c67700b205e467749919d9e26424cfc67709aa26942348683039e15e4241865310a73f6407e84a4902705e4677899e8a2b19dc26a805902f23a2c1cb8563098233bc28a423d894a08f440946d98d0617c42528ecf01fa214a28ac1a9027e01640be80e5133e1b640f386d70d3e1c744cc851509c63f0463e49a58ca643b24cfc17d02f204cc083899d91be1b624ccc03700e5237e0ae815318b11b660728c811b4e00dc0d4815111be079a33bc65321da1b6426c84eb208219da4cbc0c701b61292409cfd9076d1b660e780e51d1606040be8179011e0e5c2b184cf097215e429b8c3f1ac200dc0ae80730d421b6488d81e7217a06940a446779026146c33b499389c622ba409c469030205f40bc81cf13262a4c049899b15a219b4409857909b241b429b8ab90876357a409caaf099e15c42fc8ac715a22b4c409854f0c062ae477384350a79204e4098ad0932717d42f989919336024c549481390262b4a485c09311191e863d087811ab51f7e48587df188d1e860e787a68ddf081414486ee820304040d4814b030200fc3d081e6924f06a47a2814090fb258c43e81dd124d012e025813883fb03d40fe46098b62441437587290bc1004e806840f001b00340098ee48a9b18242a6868891072694820899d027a220c4d2498d80b608fa441c4ff1105035e11b8587064a1a0c2d2409d81ae02724c3c65520f5260e73d84d692e70dd44b9497f86ea08dc4b9497b868e0c9a4b9c347064922f62bf88bd0b3124fe1bb8301076d1ad615b86b4927b017c7b0492381ee019c0e68f80923f040c0d38164874b0e94342490f836e3eea1f7c0f70ae20fba485c15702a2352a481c11520d1238e1b9836483c303a40f088df9e6a01ca461c14d0296325a45ec7ab042a09d415448a58bea0c0431844a786ea129a451c5f7207122861b783268f0b041c3c24437810a10da44bc1ab1ffd22564cb839e911701647588134911308cc0cc478786f61e1a443c37b0d09221607d890886cf09fc1b34879810e02342374875811202342a1486d842e45d2433c2db0c610fc62f883f113b52156044808b1fc521362c388378cd2094447548258b12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x420c67f820718663aa477f82890d3633ec1e4845f1a0e4004613875184ca340a3a6c3311a050006000800b1fdd12360e0848d0e8b15d42af4743836a1e0467a473f99ea422477a473d84ae340a020c0411a111c762da83bd08f6104a192c325064e015c09a4101820243120aacdf1191605546d5415b82aa056c0ae8d468cb70dc432d46d9984a30642da8bf28d5f016c1fe405580aa194432990728bcb0b1435742af8bca0aba369c6d30b6216cc60d46d397ea16bc5f846bd80aa0f3a355c1730d55196e75381c506c5038e21480e28a2321b443b450d8a1a250c284892e8a1b13f4279892c854f0c1413940cd825e03320efc25104e103361be89a081771af406680bb0db1066e11b823c81cb17dc3b540cf83a6060a066c0cd0eae033c35e80bb0e8a039485f88f50f61033e06780bb019a009c00c86bd02661edc3bb87ad0f8e10ec15340cf81760334072866b010e009c00c8089093217cc06787450eee04cc3dd85110246066c3df876b0a4d066e05d80e50bb61ea2067c0e50932066c28680cf0e92360c3bc40cf81ca12640cd850d019a19ac2ea85db019e1e0c6c18760819f17cc24c8087004e0064044876b026a149c09180cf0f11048e0ef8122833703943f185d50bb6212442180cf846e281a05dc73d062203340728027003202ec85f80cf02f204cc153819b0cb617cc3b587610bb61d220cdc0cf0232039439e80bb0032009c1888179026603341538959217e03940cd82010cb71d643a6843b0ecd0a9e0468087011234ac3c58ddb0302347a0cdc4990a05033e06680e5019e1d5c39f84ff0efd033e39e80cd01ca021c04480cf054e066c73c865b042a281c3c440cf8e7a03340438089019e066c153c1150e39033e072808701161e0c3a18e790ee6085415340bb862200640138139019e0334043808903361d4407287530f22373c18d86d30175033e3a980e5019a1cf41888019004e04e4043808903361d443d080cf0e7e142c3be47a1a1922052067c78b1a4a034406780870112179c66a831b042a281c30e475381ca03343a9478b811a021c0448d2b1abd1d4e1888019004e04e4043808903361d444ac473d81ca1cf42ee878b10aa1d4c4ac47918ec2142c407478b81ca1cf42ee82010e911dae1f688788eaf0dcc85b473d81ca1dac3ab80cd0e3a021c044811503361cf238ec95901c91b6607287c90bba1ea2066c6d9019a030c38e475789fe20a23a9c74902321de239ec76b02321e2a38ec85503e9179600c80290bc91b7628990408d4b0dd44bd45e585fe08fa2a3c5470acd119e06880cd011a022423340e581ca0344015841481c700dc2f280e30e521a9236dc47321951b660448e088dab17c474585aa81cb04f4072886b10c6022c044836b07023b5a369c08b01123a9a072c8fd01c91aa670785b31c59172e00c80c300f50c2e67d85951a0d039609e885b01ca21c42e588630cd21b4a072c86b01ca1b52153c2ff054d03961cb885b01a203340468019011600a40448fe30d7a1e4475387a501ca08fc36c86a9100e1264428855f061607643598de68d53023404380931a62185421d86a910351b6606680c303e91b560448e090fad1b4e12880d1019e44da361c37720311af6045808906de0da2354d0bf107d19de2fb885e83270fb40c988a28cdb162c11588a28c0b17643114551861e045c18b453781ea3ec229ac64f0ca6148a28dc52b1451146610182448a2f18ec18a44cf83e215e2216c42d18291306079846b201110f633f8630880b193c3298098879f19443298fa6876f253c08e892087570bdc1268270868b19a41a243a986a624121d3c78106890e8e16e88bc87430f3c29a844e87170cfc1a181c909ce05221abc2811d4d0c8e11985f90b490c7e1f684d685db071c3ab42e98ba60ea215fc30d062d0a961cc82b91e2509ee341819e84d7016426b41e98c0617aa082c5f9111104060f481010209091e2fb85aa847b0d2419241ff81160b5444241e9830204120f2cb5511e613cc59741e38586091a0f0c5b305863c6a0bfc47b0ea5038e071807482fb120420d416784a209aa0a1c0fb0af1048e6868d6102fa35ca082cd2702f6346a080c17f1bad039642d87a5043a1f4205dc7b10f260874407409785b6186204ad13302ba05446e040178ca643b40e7801709aa15e424186530d0610f477e403f88be19b200bce8b039e02ec04b8159002e15e41748726802f15c426780bb012e03947458017007e13042b18397020204140e7807f0ca63f040918c7118d61e9c0d6806508f2079436a86d30d961aa43958095028631640b38c6106c2319c16382b918ea1f7c242851882cf0afc1458c67074e1f7a0a1cc7102c2247c84b81e282471e04704409781ca3a2c00b808f0ffa02ec01f84c10ac60e5c0808105039e194c0f486d70daa1af435481230646025c07f84510286133c2b88167029207244cb834d20c1059e39f873d039e31640b3866d0a79059e0bb80c701b60db411e41438af214dc1748c58820b158c1cb80e5017600fc00b8157063e07a205dce8b011e1ff400b80bb020a00dc0a18167034e06b413d87811ac5059e0728e8b002e023c3fe80bb020a00dc1cb856303ca3ecc36b4143872e050c0e7857105d214dc6a88d4502ba069c0f04143835205440f04105839e04142b882e918a230f40a98876820b) (ReplayFast.packedGroup 6 0x3fc0178757083705a423984118a52113c685440f8c3a0b02199c7fb1a150c2e38c8d0885df00bc08782c1021a33dc0d8808103861c8c67e8063058e03040138021002611c406f830b1a1e1bf43738381005a03ec7c18cf91a020e64177861f0c2e16b461982c286172ee423c8d09079a1c62163c021004e004c07089088583008401380131a260b0407080df09060b1a161d10b19fd0b06689872319fa0b042d88d108583043467b81b107021c8c67e81c3005a442c67f8757005e11ec7448d08844716bc68841e38026243c0a081471a1e138c2af8d0d0ae61c1467c41c581f603dc67c8c2702a210a403c41c3838a177c68082b9038507160108cfd058a344c00984850efd06f60db81b319ea33dc08681a580260522069c2c509ca16d43d04073859e2422038c0e902ba01ca003c6eb1dfe1c4434d840f000e01da01acee91865004e01a8d0100261dac6134035818e01c467e82b71a22004c61380d91d1601ec7d8830b003a007c01a8cfb0406034c12186e30d2a088c1438289050a33fa069c5ad0b663a3468440b588363422009cd1100e233f400980e919f206f40dd81bf19ea33dc68280b5066620343638e9f000a3ba435084870b5a078a05ac01301d233e40758d0101b6031c05a80d31a2615dc31684a8802717840388cfd034a0b0468485b30852004c1618d05082207147798078858301c467e85e1034a3a646858085058202d468984111a0a0b0c34b85ad1ecd10460df81c919f2054467a42c19d32342c2708d0f0bc2036c1608f4f08210b06042807119fa1a6c34f86bf103a0b0468245e1816e138468784791a1211d438744e180e233f40d281cb039a070467a8d050d7633e2038c1a500e2138467c800f037607040df8c2719ee343c68280b50102344c681825b04ae34446808cfb01d60ae401d85e089c3138430445e19ea2342421484791279138603883ef82a20fba0edc0ed01d633e40078c26838b06940e481c5039a33d484081db1a1d137e15d84de80e31cf4038448780ee10bc2148d07082e3422038ccfb00e21b92199c1bd037633d47808cf680e30784613803b01d601c434d86bf0582340c1998d1119ea1b7c2f0876719ed0b060df81c9038a33e42f78cf483871d8468240d39a1a42240ae81bd19f102d63908d11016a33f40698cf502a233e40e081bf1a1e1a1c68240d3858a06940de8cf901d21c3424340b580be01bc0d280d3016a0b0467a8d05038606f467b8cf9010203a43958d030dee1382390c47b08ee3424387ce991a151c36214842f1a120af67e08d0681a70af40df8cf901a61c160a8860983c2309a15ec1e1184e0af40408cf7037633e40a88608857b309c68282bd02a233e40e082c78d0e343a15ecc271a0a0b1c3048cf90376070467b8d0f08fa1c1401d8cfb04aa0af40758d008e0b0704687847d058e01840d28edd01d61b962ef8d008c13178468840d383c20734687847d038a33dc04081a501b6309c07480b501a517862ef85e08bdf3d9467b45e18bc2344c61380e91a0a069406d80d91a020ae41cc8f150dfe0bbc30f86188bc3309c0748d050bbe340431087b30df61cf434f8f5919f5177e12d8d0289c3096c680839909bf188417742bd8102069415e8f528583069406d81bf039207140e68cf919ea33dc68780e902a20204069c5ef09be342205ac0db018e034c61380b505820b1c15d8cff1a0a340487281c9038a33e467a8cf702a209547f48cfa89bf02047a9803d08233efc68343c980da02ec06f908305660b5c1668cff19fa340410387a7048603ac37587051f96179c1e48d0a857b00ec3c4424581f23e320fecd07077a1782007c00f03c3097c681400f8bbe003c3908d08801f078468681fd1a1e3e6c68385df19fa344405d80670b6610841de8479081e1c3c7748c3319fe0b540078cf5037a2212007ccfd1a2216cc0f08d0d1f36341c21083bd03fa343c23c840f0e1e3ba43868e9f048a003c48741e18bbe33f468880bb01ea019c7458d07085612143048d09077a0af467f90e505aa34148028d0f08f2078215eccfd1a22182468485b30bbe3a2c683842b017603d403382bd01b20b6c68284e1186633d437587110822137c3c08d0f19ee3f9c1cb86e489c33dd4375871109c6104215eccfd040e0af42428885200a3e340dd8cf51a1e33dc2708f550f41182639085df9d16344467e8d131a0e1ec42ef8d0d08561d4430445df9a261ec46888cfd0b6214dc67d830b220a1bac39485770bbe19ac29247b19a2218843b9460999f60c2c30447ad885e1ea620e83c11a0d1c86390801f11cd1e9e05d85b30b6234247978d12801706d4030800b1e423ccc79b800f0485002e004800b225d1e9615982cb19fa081c3d0c2430d8a43f219bc1a919ea06ac19b8d048f233bc403a478b885234423c4cd0304ae33ea3c1c75119f51dfe15b82bd1a023dcc67f477d890a368a2adc06b17723d640388cfb006a082401e80331f22341a1f7cd03066633d20fec0f5038215cc7ca81fd06f20fbc2ad87e10a491de62d98d108bcb11e42f28d0e8eef0ec468147739a021dae1338d0285d70a2417547238666340a2f0c5af1a0e0c2c2108f0d0e4617821d0c48907411d9e0dd8cf88ec30cbc68147599d3234223abc08319e51d4e05d8d108bcb11cc685808d1245121e2d880010bc90f26243806d0b62)) (q (ReplayFast.packedGroup 6 0x2c0068d130182124406f80fb1f1e03dc67c8d01184e05441eb400d834e34240308cfd0b6a034c687800b021e06cc0208cf503860084013800d0352401467c400b8366018467e81a71a12010467a81c302c600d40db8d130b6a002c68282d319fe30cc3758711214a1c7468584471a0d00d60d9806119fa069c684804119ea03fc05981db1a020b3c16481471a2633fc36385b5006906de0d9804119ea070c07f82db05aa341467f81b51ef9058e0d980d31a1e018c67b804119ea070c07f85391a1602140b181b71a260b6c68281b51e6506de0b1806319ee034c68785391a1614a40d9806119fa069c684804119ea070c2da800b088234142f382d319fd058e0d980d31a1e010467a80ff0166076c68082cf0592051c6898cff0d821c540b141b380c233f40698d0f034e34240208cf50026138c68681b303b6043c68080dd0ae20b3c16485591a2633fc2da8c331e0a058a0d9c1a71a12010467a84e31a1a034c6878021004e06cc0d48cf9200a037438141b3834e34240308cfd0366344c06087790386018434b8cfc8367018467e81a71a12070c2da869701a6343c0318cf7005e021468581138912044a0d7cd0b022714e4227406181a6343c08982d119fe0b64689808303860b2c68081db008233d403082d71a0a06d435c871b02c60374009856082c7018c67b81a71a1214a429c87951a15044e0698d0f021e018c67b81a71a12010467a8061038600840138013200a120c67c80df035203dc61381510226138c68685710ab214e468580850e561a6c0e28d108227034c687806319ee069c684804119ea070c07f870b071a02142118d0b1a0e14e4223410f8042009c00980e11f01034e0698cfd021e0b5c0208cf5036e069c68484e500c633dc0e180ff02263ccc041836119fd044e0d38d09058e044a087c0d319fa069c6848021004e004c08780e103b6340403982cb0227344c1118112821f34140d38d0901fe010467a81b709ca070c79980c10d0e344a069c1631a02069c68481af1a2616d406981a71a12010467a80ff059233fc087890e81a7044c06941af82c634040208cf5036e069c68484e5038603fc16782c71e6603060318cf7005e02140608d0a82d316d4006416383b6034e0208cf5036e069c68484e503861de400640c1891605d4227400da01a0034209406380c6034c6898021004e004c1678f7701a6121468940639a02018c0608cfd034e34240208cf50042009c00981631a0a06bc23885e502d2037a0d7cd0103b6034c689804119ea06bc04081a71a12070c07f80131e6613942718d0f0efa34320b1c06303b6030467e8163008233d40108027002611c406f80f702d303ec613873119f1018e0ed80d31a26030467e804119ea06bc0d38d09038603fc01780dd05b60b546828cff00c6106c12040d381a634040ed81b281a7078c06e81a71a12030467e85b5008233d40d780ff00260b2467f82070f4a034c27182491a1e343437186cb08da05a20d9c1a71a1211ec0208cf5035e070c04080c1036633f20f1c1a71a1211ec0608cfd0b6a010467a81af0102070c34b8113834e34240208cf501fe0084013801301c2037c241847f1a1e204468540c1834e34240208cf501fe00840138013018203840ed8d0105963dbc0398f8308fe344c6878d0b1a2216bc40840c182c2044c0208cf5035e02040d38d09038603046898d0304be344461385af1e3d0306040804119ea06bc0e1806102c2044c0608e9f034e342407f890f1a1e12440f14113834e34240208021004e004c238847b08f2344c68782d901be044c25e86ac82c7069c684804119ea02040d780ff03863ccc2718d0d09ca343c03086b70dd21ac43658897070e058c67c839702f23b8a120c1a71a12010467a8081035e03fc0e18f3309c634342728d0f00c21adc37486b10d963f4c7cf8179112e0e5c7718cf883c3078467e41a789023f32000c0010d2d043e3628c32821b177c67e40638d9a3cdc1038240808300bc0208d13021e0c2c16080411a260b6467e82d519fe081c0e180630ef2090a031c2c10082344c16c8cfd00c6043467b82cf1a02076c0d380dd0102070c07f802f0dc63cdc365841b1e41043e16080411a260b6467e82d519fe081c1678d0103b60b6c68280dd021a33dc08781c3177216b41e68d09090e1b4412140418582093c68082c9059633fc67e82590dc601042d68c328083096437182c1049e34041658cfd059233fc103804105820374017841c84b3043467b82c1049e34041648cff059633f410381a701ba070c07f802f1e521b2c13e81690bce1042127c2591a120b0c67e82c101ba00bc127841c84b30b0c67e8259184e017c0868cf705820b5c68282d119fe076c0d380c90102070c07f801308f61adc41186ff02f20bbc1cb839903ea33e2177c1db09be344212cc2c1058633f416b82d119fe34140078cf90732076c377825919f50b0e39081db034e043467b808103860b0406e802f082a34240d9c5b50d2d069e16080dd0192043467b81c30042009c05980bd0366069c0d88d0f19f23414749800f05ae344c6138cfd058634243c5817e8587004c1e48d1085830b043a68d048583043467b80ff05820bbc78182c30922122c1998d0e85870bbc78182c1058e043467b83810e4633f4087802d1772103c2d683cd1a120b0c243c1b10386) (ReplayFast.packedGroup 6 0x3cf41d94063805e007c099406180c2251408c8a0880c3046c08e8916808325dc08c8a44806b1a0c1d9402790e62d8a010c6490681004e1bc9048801f0c041d9400d812a0552005c655110d00261be9024800f0b6c84d400583020a92001c4330fb212ac56940018006000408640039a02000c15c8d05056e1d8467e40038006001467e8001808233d4000800f184e03ec07e8cf90e623402002c0051a1202f40208cf5000203840078c270e7a33ec07d80fd19f205440058f1500c2420437f8d11000e3d446894007800203f468080fb19f218843d983611a0900160208cf50002003c23d847901f6344c0108d0e8007000c67e87610011000e0208cf50002003c6138007008233d40008013000a06a40014005801a34040208cf500020384065800f184e017c3958f211dba0f6c34d8f37000a01e412184070b5a02d2009c04119ea0004070800f184e02e477a400d808233d400080e1001e309c07c917b19f100260048d04801705047798f588013000400480fd1a0100260058009008233d40da8001001e309c07d8cf902a2050436386e92005002e00080e1001e309c02f80fb01fa33e444b8d00800f0544001c0fb19f1000600580071a1201b4000800319fa0adc0078c2703b6017c0098481001a344405d80df05aa33fc04180271e421d5c34f85ad2002105c6834027801a001c684806d0902004c68880bb01be0b6c68281b10e8633da006c0071a12018c0068d0b1a26001c6848481002601b401a8027210633fc2f3800319fa081c00082b71ebe30ca01ac00d1a16021401a80071a12018e2d6817c806b002c000800319fa0adc0ed8696804f34142408013037206ac687874519f1003600387588017001c684800b1a2611dc387400b801a002c687400d8002000c67e82b703b6003c6138041001a00d468280071a1201b4009847d08ea344c68582db1e2100360208cf508e2001c684806d0002003c61380130e42344c0138d0f08ea342c788879b001a18447cb8cf8804f1c84689800b808233d40038d09001e123401040078016004c01380bd0292001a013c00f184e00040ed800319fa0adc3bc80671a21001e000800319fa0adc0078c2703b6004c67a80070b5a009c6898d11090a019c23c8d0f0e8a0082013c00f184e00040018cfd19ea0adc0ed801302fe11ec0b4842709ca34342dd8d0e800f00040018cfd056e076c0038d130b6a11ec1ff8696800f33d4000800319fa0adc0078c270026344424285b308520ffc35a8f4d1e32342c68780210aea001c67f8c331dfe1a6c8008d0708be128a003c7e903fd000e00382d119fe0b64689800103b6003c6138d110c421cf467d82790006179c37d8d0b0d3e00fc8008d06800f01ac0098f111a16009c0038d08804f01ac0098481004d001e0358013000e343c24180278ea6037a003c06b1a2200040078c27002602ec06f84851a2616bc15d81bd1e99000e15a82ea80033404688810d000202ec00985b10b66344c68482cf05550006000800f184e01b4684842900d633f40348007000633ec1308d028007146401d87908003009c68980bb001e309c009807100e633f42e182c500c63c2c06f8cff00060b340418c331a0a3cdc03b804119ea06d4390800080ef003c613842f1a0e3f0c390881d1a1d01ce1288071821a009c68980bb001e309c00982c500c63c2c06f8cff000630cc77f869b00e2342423d806680e3003c61387ad001e309c03a803d0f51018e16280bb001e309c00980dd08e2018c03387331a11019e214862a80c7003c6138041000d009e05d8013004d003e3b987511a2201c468980bb00ce03dc00980630902037c67d81e11a22188415981db001e33e42d8820304863aa479b82890df633fc3d982d31a0901c668880bb00ce03dc00980630902037c0ed800f19f20b5416d8cff1a0a0e643a886ef19f5018e07b8d110176003c67c80670026342403180711a26121406f82d905aa0b6c67e8cff1a0a30cc79b86fb0d261e0a038cd091a2218843a88e8b03f9018e07b8d110176019c00985b30b5e33f468982d91211018668087611a0a0184044836a80c30fbc19b81db0016400c38086e90d3e3c542ad833b19e900d667a81b50e7d001e0038cf50176076c680801300de000c3998d09085203a467c80e1006a3f9c68784e5115d00d60ed8d0101d21ddc67c400781d233e40ed8d01002642243bb8f308007309c0748cf903b6340405b80e10016004c06e82cf05960b246898cfd19fe16c461986eb0e22000c6848429006a001c1df83bd1a16341c0a4845f211215dc2514003984e000c020c00b0349000e0748cf903b634040098cf51a060ec40018f312111000e0ed8d01059633f41678d130b620b2467f8c331dfe1a6c3738e9f016605040018077085e0af201ac4291e19009e07e8072804333e46138151016e02f405f802100d63bd467e40218ea6004c01082cf1f05008667c8c271a0200340a880b7017a11c4009873119fa00846828399004e158c2b89013124e079c686861b00061b5c2de869f1a12207c038402788e2004c2af402199f2309c3988cfd08e2004c006855f19f2309c0a880130ae2404c6868fb50b7a342440f8992801b0b643988cfc801700bc0d38d0900c633dc005847108f211cc0d78d0e8017018c67b804119ea070c07f8021004e004c0698d0f0366))) (q (q (ReplayFast.packedGroup 6 0x35e1b0848900d20e8c2e885dd09e227b41a480d71d022c2a278c8f506c10e8e03484f700d2123424484ff147a17544fc4361891a0d841d188cd0ba223221d1c36100d2122427885d11132130446b8349046e0ca42578ca286c3122424680690cd209444b29111091e0d841d18a110bba27b21d1c3a3091a01a44b2866904a244442478361113a122624485d10a0a13048204505891a01a427fc6690b0e09444b2911120ee20dc24783c110fe12921d1c5dd0745122627f848d091213c227fc52d09e31234466848d208213c446d44f7869208dc74e44e9869a0bec16b44df847208a4019448d80d213942f8848d07e613a44b48499093e02ac17f815517b90fce00d83f30382137a274c069091a13942f888250eba02ec4bc83b3109a196401984e9204e1362274c49709d2127c05d810909e7122c1b544e9850a3e2c16486308383209432880bb0b46192c32381c089cb19ac32c80ad0ce1138e43e81d303b22392270c1070266015c26fc0bb0b5616941f983fe899f332c6c381571be1003e1f6885d063d001e4528007001d133624e849501bd01a626680690cd6133c2ea8412899f2b0445f8b48899b176c2e680690cb22aa473f88b68983130458584ff1191130628584f111ad04ee1b68389027512fe0918510894710cc1a142a9818e28d2140c28105511246341863089170e4c1ca80de88670cc40a48107064d10462af81c70a8509ae13584d883b73a2c13641c183b6136a034c66b038201a4248904109f610ca0e0c31108221234335904109d60704056806d09b2135c031805909320fe20e0c4eb04a202ec056806d09b2135c0e0848a80d30d24034449193de176c50c448d8a064102245c83707821f02208c4110bae176c55684110bae176c74088b889133a045874411882212220f9c1f3069a0c0c1dc43b587120ed2208c5dd0821094e12987c0891323b47408b4c890f049c008420f87120d3426141e3870209d415e40699d3a08d4034836f0caa02ec33482510686078c12c820f14a1120e3e083cb106d11fe084813488ef0d4c3c343f787ee27ea1d4c37507510cee00484d883e3180c19d401383e235a400984ce85770aec496446d83b243ba230c4b50d91113e1bb8ff8889b22540c4444795a622e417ece8115590bc617882fd01bd11064a584be886727ec44784ff13dd106e56388b509fe2a9a20ac78112c101b6325806c8487192c1214413958e104645a8e81154d103e08d88fe857724e4278892e8023004415d40898022022215bc011056d0ad600882b483b700440ed400980220022112c0110449070600881c0800f004400340138022004a183c011060d03e600880f8817f004405f420f8022083a05ac01101690ffe008903687df00444c143e5802222121edc0110a090176008805c87af004433243d3802219da1e8c01121290f360089082879300443e943bf802240a21dec0111d250ede0088fce81bf004406f4033802200ca1d9c0111cf50b2e32a82ca8763065401143a3990e22ba08dc1210236223a1c6c1d3073d0e1e21d8ee686f7200406a43618caa032a1a3c21d021d0cee1d1862481630f8c2cb40518162434402884da866f2a842268ac686670dcc833425980221182124c25904910c2e0088741208a0a0415a4301802204ac26642e98b020ba2177c5f720a50bae2f98ff885af0de4793414b82a2052c5cf414f98b6053c62040e989e63aca008c011027a1fba008c01101d10b4609784dc859f0dfc05385fb05610b36097837d064d002e2fa800a85970dbc7ea41a180b206820a2c5f7028902260448c42858f194c04c8c1e858b17dc0cc42c380fe021468f42c192be153c4ab42bd86e20d8a15dce7b09b50ade32682b5897a12ec01942b38a4a252a155c4d5026d0a965478adb07c22bda13ec025206909e607e84a884b3140c55f84f91175093e1a987fe801312dc25c83e50011092628188dd155e143c5a34243819617220aac2ff06fe1a0c11981551855090611982ff14020556260815482a7054c61e42318006390a112c225046200ca030c061118a0484449423d828607d42bc422f845e0edc08d8119142508be46788810242227a111cd77118636ca103c2331401080e259854f09d1001e07d800683cf00b40f340d58b260352011c5930045070e32181c283ff17ec00541fd891620b20f3c01b0af9078e00d882083c3053c38941db80ae3b120e2c0e70ff1070e3238070838304b4093820e837b010c0dbc5fb220106d630386228367070437941af835e3962009c3791072004a0d7ca1b0cba19c427f889a8353161c45141a78ca244fa003c485000d003e1bb800e834b050c252419d8242060a0bfc1771732182c5cd41778c06181c5cb416981260a5a0b1c01f1d1105561b882b0828f0f4431f8a99118e13f4583413980b21354758813882830dcc0b8895a821f145c2cc410d886a40d207fc303077503e609684d507a503a63a3904109fe1f72069c4f50a8d032e1e58414818303247f040bf805a00c44f3867707f502f619090868173067c028819c816f021436d40b5930e13da059c377012b17d47fc4079821205da03bcd2f08a637e2039c0511acd01c61e584188007000c2e380710bb617545c640718b8e2e542c985c70c6901b625b883680d70dd44b9805712f501a61bd822f0479019e1ba8973068e) (ReplayFast.packedGroup 6 0xe2443081fb00d504a627c89ce824b026c51c40cd87fe0ada05ac8e108762302058ca59150210ec53940799376024c573400d83920d2c03c82cb001901e61b78349025205fc0c7819b09f5003609e834902521e1c74e8237001a22840928115044e0854166837d0012010c0a082ef016a04c40588079013a06440f282e3052209d41b1876d07022db46c88b4e80f303345978b2b0eda2cd2006c36f06923a743c38ead046a228423f83491d3a01e41b78787046e0c9c4508115025200247b5833b03f204f418082b30a4a003481a82a909710cee1a48e9d0f0e01e41b78ead02ea02d41c98327046e04a41eb818f0bfa3ef40bf84fa80f30d2474e82270f0e22841b78078867319e434643379d1609ca196c209066d0ca6203851286030c0445440b181622a0a180c88d1182220423688e8849f275c87389d0816329f453f8a590162298a100cfa5106904a627b81c9025104c61c983d68253410427284eb0402093c0348129044e08d41d981308253410427284eb049e01a409486490263135c1ea90db21ce0c04564412989ca0d24194812920821be4275824b06920ca4100813080d701ac1b24327872a1aaa181c02b07f621e2127c66b0982106a098c129026219540198f91049d02d61b78e9d044e0bbc05a83ea83bb3e8c237416582ca0c0c0ee896680f3256c1778078860722a40b2892a85df03641428dca85a32b44549843b15710a965958b4f219e25b213cc8f70c0623e2097c8f91cfa22a2065c12f110100be01780cb18a9096624f8fb0845b082411685d50549093e09883ee845b17542ed8b2484471fd434642178c062cd2104c20916560f741f08afa84130f7c1f08ade82cb07540e98a78825f23a40ec88a882572e142a58b5482170f4c2ee85db11d903fe2ec8628819b215c26440b5849a08b2033c4d5111500be111815702c9004e43682171b9a14b2004c6a506a60024033837502563cb407f807a80133b3400485150216019c104824f06a6004c01783e910960332017c37500ce08241a9812f002609244b9805b02160fec015802f078a02d4118412f825e0c9a127c20900ce25fc19d83f484130dd40cd80670a16019c16880ad02160dd41a98279090221b425180030659042e085806700120d54166824f0a3d0026033852300121492085c06706a6004c003804280cf0d4c03340cb918631ca033c10b06ea019c25c830301ea0eea035c7810679001e003914080cf25cc065810b04b20dd432a86a500d6019c2698499129a0fe41d48305078e193419c827080cf042c10484d70c920e240334209819609642bb84a6834b2b9c2a78aec8197032c0d285a120a50696065847720a611a42fe40cb821609641e584d70c9219ec25b864b0fd60dd419381290262085432a838b00ce08241c883b301963a6c2b081a505de09540ef83e70fce1fc43b687ec87cf21b4100851887a723e42ec88ee879709642bb83b4854f23742a788e084b3042c1ba825905d6129c7518f8684b3042c1e5825884930a9c12443cb9d9a1492196c249031e39bc192cacb0ad90a9e28183e682170dd41e5810b054e129c1a98f2d06590a9e08583cb06a60a9a085c3cb06ea042c1328537207d042e1a983cb06ea19541d48305046e08d413886a5064a077c19c8ebd0215001e6ea800687970f4c33580ad0a4601a41a98e428193032406c81f680bb01742fe40cb87963a6c065452d842e1e6228cc77109fa20c2289ce651cb6179c710450f969e153c5b644b99f6201ec098832c87cf0f9c28784f511b90f9e47484fd168d0966250884b06ea12e426b84d907ce04a412c402790e6009a1e9c3d309d6145405643d386a63b3429183d309470dd433480670722094425144fb8006391a13cc27918d20eea013cb450a9e009a268ce3f1c2616cc72343d382fe0f4a100c2010eaa13ec3a444c18a2613ec46a440f896a103c1e18542886701a476a42af83260fb4336823b00210a062fa808b010e0abc156422580620bfc11285f506e20a02207c4b50b1a0c721fec65d0a310f6e74b8024825b04b409383fe87a7063c72243438236103c488433fa2160daa185d0cd0615080e3308202817f00a405f4319826a0f4a0f3c02f03cd04d62c481348587020416142e9896e0c6207cc4d101f102de03280b6816b195405a40bf803a02fa0f2c4c103c90b5e33182e8819b0f6c7f84009825e1da406683530012093c16b42438c92090a180c51309f6236202cc05907f9002600483190601071603f81c4839319a41a48251067e0d0c0e4836f08650cee066833a89730d4c1ba84b9096e096228cc0690cdd144630187068a170d4c00942d786a60b5c17d85fd20a5003e2fb800e8a0b10d482744ff80ae1372278c17305da1502246c1730a8512260128540867704bc19d43019fe2089c1be8301064d0fae1b78e9d203e0d8a1d1c93706d105161f68144848317d412042a587ba0a921b0c5fb1ff10cbe08c88ac82c7058c03d403f807e150a09ac3e910fd042e085813485fb014c02b81a28383161c88883c111d5035e139832f04d901a603481c10bba17442828e81155101a60e085dd0ba2035c03482fd07d6213445b42fd838217742e888b700d2035c036905d1d6d07061b0848d0382175417e41c1891a0d842828e8116a505162fb8145048e049c0e043618a0a123447885d51171)) (q (ReplayFast.packedGroup 6 0x29419b8a00814b0eb44a6409f8be218c45038969093e036c0fa403f9182242c4404013813e004c01f817106e63ab201fc0cd0152004c04f85f3019200fc00f81130886029406c849d09e503661058a9a8153033404f803f002617cc064801f0932125405484b504910336009809f0be6032401f801f004a09f4054c5f3102e0aa4237403f807e433464e81c0807f17cc04f801304522a6c11c803f056a1264233403f8be621d40e081750a860dac22181cd060e219c26640138026194439c8a0107e2192c323858b10ea03340ba803e814b17cc00c90bf0605004e05280130932119c05482f7099a12540b981011fea1502054c09f0be6004c05480a50932119c31880d90202133416c826d01de076c237410182e60daa06cc49d077a0b6c2a08173099902a60b8802d2201029600985f30192009429c836b039a0292016c68106d1004e2f980a9005a004a064c655223900b61af85390d0a195401240138932027c02180a90be6111406483a115360a0c221808b08c6117c26682ed0d023a24856866915360a0c108802d003a07ec0458f8b002618c2064c53f004a191488e40138a8a0bb41d083d1076e072c340836f06da19340999069002603242758675020203642b3894712a204ac4b140d98ace24ca064c67d04ce051c06484be8027026428e8123067a099c009814910ed02a62f981270d0a0d6c1af8543096a12ec054846f093212541fd801d01b102a604f85f3024e4404342835f06b61274054801d0932125406cc541221603642af41278c8a14f424680a5893216e204fc31906e225340ff828109e2029409382ff06e20a042f982ad057a027c1de86308633029429c844306e20bb48848369093a0f32093c27f0999029618c8c9d219a14f432284bb064e0294093432786e213c42f98fd904e6133218cc00d00490c060b887e504ea0da2025c04900950bf609e889e859b192c2cf84da803f00c400f823e856704f459180690cde197458342498822155a115c107045508ee5e98684812f0d3404b4135826a137c18c41a786e2069a095c4ef228502e61248a7f017225c40f2812b165e05fc5c281d9001a0bf451f417f84760794159812b01720b344b88b2f03ca30bc5cb817f0c6e092c0f1868a85fb3afc0ce82f587020584884412b83ca0dc41b0812a849b1a1c2b5412b849a2e141248a7f017225c40ec812b0ad509365cb8afd03ca0acc5cc860303ca2d5433c86130eca1a245b983810a8a0af481a82750a0907961248a7f13a60bf41718b99001a28fc05c8971049a0bd424c81e508990bd64e9800d147e092453f824d017225c457e809305ea0622126c0b904990046392801085fb092453f80b912e20e7c17ac1d311e502e612480b9170a29fc5aa88b111e509a627583b0817308ec05c838106e60d940b0904d04d22dca05cc24914fe0dcc17a8b7302e20bf45cc8e7d13a60e740e791250172045418583170c6e234a17ec2f516e60dcc1248a7f056625344e98b8f043a0e740e7872522490b7621d826e859f0e741cd81cf05ba211c2ae82ce85eb2d542a7833885df0e6431342b38bea0dc47fc849905dd09ce13f82ac83ab04640ea8188849b09344b842698e9e2d52126c11911e5092e62585ea84930034431805c8477003451f411b8476244408d89ec84770d0c197892c846300340d7422b89aa1ee20fbc16b221107ce294855683db013439c41e184ea1f920d9c66f0cba03720c5c54f01b9056609e844682a7424456640dd827a10cc5574057847608ac01940538c8e3cec283404b8346067c084804a809b04f40218373129a054c00f805b009a015c02982fd03f6407c06e82d50aee137424c833306e625343e2815908662ae45508ac713362a4c4598ad082b3106400940fb81f610842178c8e82a7082c006823e829f0f8c6ec40398072401a0a4c72702b605240f0815918b505260ad8153188103ee6fa842919190326393818b02b614340e9814e80bb0d3400d830100d500d6219822e804310cc0bf401b87120d341da834d098603240f680fb03e63b341a6805d1e5a01ec00d8149067a0084126825d09b2037c01a80ad090a418c118405d819207b407d834d0d863b340d983050006302c7f582f5060a01720d9c34d0d8607cc0d9833d04d20524016801b047d06ce1a6824b049a037c24b8231015a09cc11f898d09fd03ee07d834d076903ee2bb80c99d9a149412480c906f20e241a6820f120a08c2064cecd049214941a6820f04620c14064838f072203ec0fb84cd0565032671983b901923a8c0d98e410d0e1874722408d81a200ac20e80bb011a022c435886310620ca43fb43018bf2194475242ef959a2d545978a2315f907062f8897907e204d401941678cd235fc12881c0812f161c4b282510f82123c04b82f50c31025e12885870cd219444b284e70f82123c0b384df0782168c04b803485d325d40908b32859b2cbc0908970859726cc090890c858f243408c888c856f018c17442b3860a103483141f78d060eea07dc0fb03ed0aa60298fa2846f3a647e0846e824f049c019423580320c0a06dc0d901b61872113c4ad09b1089610e8290800f0d3400341278052089207cc12701f107e6270813683cb0e5c27141c98c9e0b1a030c17900c1066e1bf81a683231e147a5857882630e9c1b2412d8c9604b426d406b86da) (ReplayFast.packedGroup 6 0x1f609e807d0f46064405987d500fe020c811886f002e216422b817e80fb04f4040807f010602140b8886900fa34645dd82c3032a21bc0fe86031a4501f6042819106e201f4050809b0616154c2aa80df04fe246a042c13d107a04f404080850315064609e884f032204f4825838101661f544278ec30edd065e307844881673b34059418b831614ca059c8690166406c42c801710de0214041904e831712cc41740b38166062c7668191907a021473a882e83173b3442740b39d9a02cc2f1878e816702cc0bfc00d0f9d02ce040807f01661e8c8108819030e05fc48140b39b9220640428083016621bc827886882ff0f54042807f0106115c42c8d7907da20120bdc403087d01ae1a6806a82e710cc05c416586e20d82008c01113f505764a08a5903b22bd2019c3570065032e0b280ca82b7042c0894155979e1a120a9c2c71309053600680a282930034071414791de04644b641439b5a32340a68d6c82830f7c09cc5170b35049e08e8734822704f408988ba815705c405587ea824b1914121412386fe049208dc58f04a5041e07282ae81471ed45224071820e0642033c28f197d0046077813d002201c41ea806707da10cc49c8dd9154101c609e806700e2044c4b48123157224ec06e407183360504825821305060a62033c0670866066c5498ad10236279c051807082372b440a080719572184c06e406787aa10cc033899b12722a4c5688d79086a0b446ec8aa1206a12d42a289e50fb602e2033c10506e210cc568896f017100460778067027a194403891450b4e168c19182290d061d6c06e811b0022050419283fd12762ae208dc66904a2120a008c5a7045208e410a80110622046c18d4071827a1944325857b0c8e161c2c58127064a01c42d58433222a1a0c56880b913362a4c3e1865f02c2247455c81411272024c06d90211541049e18889691402085418d8115059a046a033c0ef0622049c2c4813912d20fc403382070bee077209cc0ef024e17dc2d580718b0e063c1928647027a1944119813900e2391c712806904aa02e40e184d080e3098412b8e3100d202e403886a88273063c192815902720d34219812a8273391c39780690257294c171899a824f21fc07741238bfe25940a9411380d206ca086c37306c504060908c2d0e6a08541ea824681f71cd41ea8907063503be09e841281c7285c1fe813d1465036e3448545021a17a206cc37105e609ca066c21d087102c617d837712a502ae25a854308ca103a03cc07912ad02a65da80a59832108c60a409f911a261408e89b28113225465f407782321132039c8e1016a39d2033c01307b5014e17e806911f62242017c37112dd005e00b85f1093200bc43a84330ca21a140aa813d13ca079424b8e290a7a123432f8545060e1594318402f896a416200bc13d12d210cc006849900e602d406c80170232065a00bc499086601cc168849f005e17c403b83f30156014c04f88251d1215e400680a9002e019c62082ab01f5019e017807300ee014c04f85f1104a3a2424f849907e602ac00b85790866036405a81d30162022403380cc81131264219807305a2027c03b860d093e00bc2f883f30156209474480a90ca235fc0bf84071d4a30d40528ce0802f126421982d1013e014c2bc80b5001a02a42f8801703f204e4217842901f605446e2401780a6027c24c843301b202d42f886510b26187c00080170162074c6ba82410149005e00b80e31add005e0448017085e10a46c64077893210cc03980d9016a0034054809f00a604dc117807701b6148c6b984cf0292074c63d83310162048c49f869c81b703240ad815d18f635d42958d5680ef10cc006822f026e126403980d9016a02a402980db188101ce2f884991c5210cc0068073045e02b403b4073815217c424c8e29013e01cc6748053192200bc24f84330ca220941f985791d1202ac66e8c37011210846698067189e06041604089917624e454981d30126294c752899a80e700bc2f884991c5210cc006809f00a601cc7008089104a3a246fd8429015f062c55c4089826e08bc6b840738932027c0068433005e17c4714807300a6055c0ae80af1272074c0448a52815f10bc2148077104a15e47448e4d00ce364a03bc1370a46366a039c8bb11ee2304470842f122900be2f884991c5200bc4b4809f1cd2127c2198241015e02946a0402f92d202a404f807719e2014c64b8499086602d42f8865101b2074c058802f18aa01cc75280a5187500be64b811502f600bc63d8c8280ef126421980b5001a02a404f805300ee04540ab802f1c0a25a463d80d91bbe046428d407792d2014c0778d770866003404f849900e615e41558d7f00ee37e40be8a93084637fa077c499086602d44b480d901b7074c04480b081b325d44af843b128102d605a88f6819b005c00040c991c22c742848ab8818300344fd40a984b21b52052c2c11db2024c0d2409f92d217c47b681cd038e25e4120808d95360daa044c5f10ef5014e2bb85750be219444a68053074a06fc880823c80a702342f884970286014c7d88089075e18c41d581df0c3902260298143092e17c4328910105ca030406c8088811b125c0a185f1075a25e40aa896915360304044c08906d5014e09e80a5013e281c2f884970c5a10cc2d28969011a03041e4824500a50296182809f813e)))) (q (q (q (ReplayFast.packedGroup 6 0x193c0578c0a805703f40b1402980520a1c04380c3000e194432186410c9e194c060802b182210bc2158baf182e097428e85c50006126411640c3810e3064060c2c91d1200c414240bf8a46307a043c007010e10a4211802b1829021e04380bb976a022e1338c0a810f001c21284210802023c32886430c821a0432786530caa03f40158bad17d2304c12e851d1eae15dc2e28bef17a2068c5ef85b303021b82015c2c90ca602fc1424029811e001c32886430c82193c329867f010e0fd411b8029005610a4045825d0b8a02be0018069017218b4369408b97520a345d24087811e001c33f80c1010e08dc01484210055021e328864f0ca60cb4034802b97da0a345fe402997d60a345fd40198ca2194c32a802901160064015808707f602bc11f80bb018603045e240c38ca6194433f82350c9e10cc19640c197d20a345fc40bb815e194c32880bb000e1e5c3ce90e90f2502be06886530ca219fc11a80c31f11029e219803e812b1a0433f8655176a2f8c60f815702a208ec1158bda80170254217800a812b050c5d6815717a100465d38baf0b6a2eda005cba102962e8a003c13d086603040038159012a002c0cc80ef15a20b4486c400b802224e4005800702b2029c095904b0702041a053c01112720dfc0cc80ef000e05641808ad0812b0c440b680070016294c0ac801112720dcc0778095133604ac10e86ed06360a5c0e78115011e068a04ac0ef000e056400889390016294c167838115a2078415e404d91460fb411c8229090e137a008c00702b200443018ad080232b44003800b14a60664077801113360dc40ac87f30f563b9c13a83630702041c347868b073a0b9c23a863703a209dc10d83148023002c529800702b203340a7400b80160024008400b801227ec00381590162266c1a3820f0955001e09d800d13f6002c00b80ef009a266c10e80071272036c18d4007800e02bc0058373009a266c00b80ef001a27ec0038ab9012a2a841758a9315a218e474240958016005c077800d13f601344cd821d07ee0c6a026c00b002e00344fd8371012a2a8424c832d024e00fa005ca53157e002c49c800715721524016c1d90ad5002e02185f5000e2ae455f800d14a627ec3fb854900160b4416780a7070203640fb84cc8017001c55c8a6701b9001e06080071336002c0cc80ef043a05c4009819d065a0fd40d2804d0059069605683b0833b004c32982690881002e00581998b26053e1888010801724e4003899b01de39b42308aa0800f0304188800b02e2001c244400b862203140778013152624e40a78aa104fa001e00383710a8a002c55f819906ca412c0b08939001a294c0ec89fb033a2f5452f89131541002e0d2800b13f506661c08198834b03742fa83711ff22a8425780170cc203bc2a281a500262a4c1968deb0d1a376482682ba834b17d41b88ff9154203742a28ab91b220884846406780ce0c6a0cccabf1e7203720c8c13d02e5062e21a85ec82ff10cc09e8a6282db164c008407d80fa3bda0adc07d1ea504be03e871e822701f477c410d80fa24f200ac07d0029041e1cd8a528203003c00b852481b7046401f40d396ca24d453940b5945201a409e800d145202d432e8a14816b003409e866f145102ce059828d051e2fda059cbe505162f9a039c5350669017605e83211195014e4bb860312e900fe01f88a9001a1dc402e404d809a2fa201fc03f11c2014c474811301a62372029c05311f201cc24c88c080e723dc01f88e101662372029c00d00a601cc47780b501b6223406680d5110102d603988ef0c3e23dc01f80b504f23b9a06dc8f70bf601cc477861f06e2056c0f84073801a014c03980db11ee040418b86370c7607a40f187648203066c08a8107045d036e03988f7007e02d486a80ca80e72234171861f001a014c1cb80db11820404097831b05220e0413a86ed052e060403941018bee23dc10a81990172044c30085d3149d036e44688f7007e238421d90d50172036c10a816d0b21036e30f8397025e0e041718e7102d209d4039c10d110100fe006805300e623e401f88ef02022204066888d06e223dc06d85fb02fe233c1178c2d0e6a16540f8417f81b601cc0068053007e23bc47c8101110203340b2888c81b700fc47788f70afe01cc13c81011102003402988c1029e233c46e866101b5040601f88ef00e623e447b8373060100fe039803f04f22374330904d0d1500fe01f837111ee25bc065c105017100fe440807311f22234171839b07020404460803f02d20a4c10a827506c61a0c0cc80ca820301cc47c800d00a622040bf8101119d05fe25a89e50197237408980b905ae23da039c00d072e004c4608073002e23a40bf888d0316220401f80cb130206240b0822f096a08320c5c017008505fe03980c592d20902039c0131182003402988ef02fe22341b880731102053c04a88ce80e70dc4009800d00a61dc40b881e700e6122417280950aa600b4062827f077d05fe00988ef001a014c10e88c111ee185446784b50d4d02ae27580aa81670a9c7c2407391d2230447780730166233a039c31111d223742928073096a41b43f5840f04d604240b88132816713b446e4085940a2484049898481070d8409b80a70f7901f6219807c8103074c029407f89f2014a03ec13d01661f5403e878f010201fc0c281d30edd) (ReplayFast.packedGroup 6 0x2bb40c48093138a17e4819402b856e0fb42fb8193034e0802014c00d027a1b745144027827a003405a801f001a018409e84330192211458e401f827a1b744af4019827a002c00c843314e5006600c843316c9006600c801f0866257c0068a29001603144e2802701a5007e006843312be002c5b68b7701a628a400f89c5004f036c033401f92be3afc1c0857f03b20af413a824d0bd500662198019027a257a00cc019001610cc00f802914e6262c013838114de002c301868b0cc22992014c4330032007c0158b65137a199c014801900560e045b088330c060e74137839b0d16075c0e882df0cc21a3c23a812e805700ac2198019003e002c0ec80391d7e0e041c2838322120af40b08275004e20ec5bb86030bd6060c06986330b06161408f811705ce15340894027a21231ec3338026807304f44e2402b801600344f080e3086628a43338019003e25f475f83810053442463d802786a20d0200fc00b027a29cc4948b648033002c5388b6312ba07640138b3d11a2001a008c0031001002e766843300160e245bb800d1452257c09d8b79057a09d430187ab04962db409085f9089e2c72005c00b02762de2005c9c50c3e20fc0068a2900162db45bb809701720db44b7400b843a1db410780b8800b174c2ee80b88007002c00286510c9e194c00c80290006013c7d385bf04be10cc00f80b88007006400580050ca2190c320864f002200ac00140118032001400380110016190c3208c15083e30640be802b84be170200cc0070022006460284251815006600380110032300c2158c0a8053002c01540118a6a001407b8163183e002c6108c170b7e16bc0c8400b801610cc01c800500221a0432786530caa0994024804b045e00a412f81db0075002e2198039000a0044340864f0ca619fc32a80f504ca3cb403d85cb0092013c158803b013e08bc005869905aa06ec1f2403b8cfe004434082b10ca2193c11d8bcb179a2f440008595051e274201cc64f0ca600e42908405181100e600280391d16300a01cc64f007219446058003000a03dc0038011084230142de86568073194432786530932001c60583f5180601a4104402b802210f2002c0050ca2193c329802b000e14d401c880b07ea126404c8c170852072201cc535000e00ac7e080dd01a100de2198b108057193c32980fd0c9e194c05640198ca619441fa867f003100a63298655026d006635e8236800b0014328864f0032000a005c01101662f045de8289177d001600580050022035a002c0050033002c008825104d900160058011003200ac5da8c0117da303c61180eb057200ec0dc8007000a307c01b80dd082e3062002c57702fa2f8c5da800b17da00ec60c8005005100de2138479021900ae250800b00221a0433f802b056203cc235800709521204054402b88a21a0401583630c5e00640058011095203840798bb518022fb46078c231792309402f803b057206e414789f48057114400c800b002211c42408007010e2ed46008bed181e308c01b80e7051e017c15c81b91e0d00667488bb500162fb4607801900562f8c7e480298356004460082b901d630640148075021a1a8c23d84730dfe309460e86930d222ff2015c03d175a011c5d24019882e002c5f68c0f18323a44002cbb50076004460082b90ca21a04329867f17c606ac00c8473183a01541e1845f17920164002823a80332ed40088c0101d604340ad84270129002e00c800b04ae1904321805b079e171432784330172063c00fc6d30db1002e00380c10032001c0058bb501ba034412b8bf300223004327865300e62f6c29385770e622f8a005c01f09020064003842f08562ecc039800700321944340864f0ca6195408585270aee002c05e805d026e020c08481230949007e00c80070ca2193c3298bad182a0374609807317ae042c29381510aee2f7a00cc0191756300c02d801f18160f3c602802b0b5a16bc606848505b2185a015cc0300b60f3c602801117fe03ac32886810ca619fc32a802b0d5e0f0c60380391a2e0552015c01117fe03ac601845f014a42cc603401f802209c200ccbab181610bc00340118c9e194c00c802b000e01bc00f8011091e3efc0838bac803f007c03780110ca2190c320864f0b8a18b4001401f8032007a037c0190175004600c8011003f097412d8baa802301bc0be806f003e001c328864f0022000c36982ff0172176c4e640118116004400c80691769004603780190c9e02e40be801080df190c32085c10b7e19fc00c86510c9e194c12e8255176e2ed45d2806900de08dc1fa832d175901be03480191d322ec4328864f0d7a1cb45d68ba90b2a179c5c9401980de19fc0578237017e006424082f1053a196a05fc06f0cfe02bc11b808f01dd02be328865307ea0362052cc0308d62f0a037c0070c9e194c0378c19084e02fa037c653000e193c21884290a46305a014c06f015e029200fc0070ca2190c32086530caa0a1c014801f04c6205c12a88eb08320302014c287005200ac0618fc101de2eb4003864f0ca62ed4083c42b01fb148c5d940ef81863f0406c40dd886210b206cc0070c9e194c056852301a3304c2178c1e807b00f401d8be8818700ac0038087810e131c060c0a9015f02bc1518bae815f10842148bac810f2f245e38429173900ae12e82670056190432185c50ca2)) (q (ReplayFast.packedGroup 6 0x153c056c7170015004e03580d7000a018c03e80130157074c053403d800a0dc406586610d1a1a241c080270275004e1b8839d0702009c0b984ab0369001603580d7017e004c03e80ab01ba001400080cd0461001605580dd007a03dc05f806b01ae004c03e82e3000e05a483a8629042a0f542c88004815702fc03580d7002601f4171839b0702412c005837306ca05843a780ca807b00f406e8019000e02fc03580d7002601f417180ff0002051473b403d817e01ac06b801300fa029c0e986ec8027004c01e800709321cec27a80ca80a30d1c000403d846200f406e80bf002613ac07b80510e76024c0ea80a680a3006400b8001031a08c2009c03d01ba01ac06b80130e7607646ee80ca802700f406e80bf002e000400380cb002603dc1ef90748027001c30f806b01ae1144028801300150146330854f1b221a241c18050807b00f4005801912d2000405f807309d606340d780f1019500f600c8969000201cc055805e8033003405680bf00d600f406b80dd035e052c00c80a6815b034c035803d01ae037400681af015a3764736821507aa0004500859100fa008448c403d807a0564005804320960e040ae8230807b01ac0ac800b001a06bc0bc80d301ae0344825838102c6158c037807d019619841cd839d0d1a1c2434580ed05be06b401e416382c6034a0acc0d302b2058e39d80a7115608c2044c1d901110566118815902c605940004163817e087428b816282cb01ac06b80d302b202fc0ae801700fa1bb40b280dd015a376410a83d50b22008449d80ca82cb0e044718161211a1a1c1774163817e034c10e8e2f015a166c262802282bb01ac06b80bf073a39f40e7807d002e000410e80ad062a008c31b84eb0445056e082817282b30dc419580ca81e3153c6c880f11d8100062198000810b10cc04241538866054a029c43300a5055e219815c80f310cc03c415588660d3a0a8c433058d053e21982ca829710cc17441478866093a0a1c4330d6505062198216827710cc0bb40418866010209bc433135504c621987ca825f10cc3cf412b886620aa091c4331035047e2198b5a823310cc5a341178866287a086c43314f1042e2198a82821310cc56f41078866281207ec43315cd03de2198b0081eb10cc52c40f388662c0a077c43315e903ae219894081cf10cc4b340e1886625da06fc43312190376219897481b710cc4f540d98866284a06bc4331501034e2198b3281a310cc43240cb88662d62064c4331365031621989d8818710cc4e540c18866263a05fc43313ad02f62198b8a817710cc49540b9886626ea05ac433130902ce2198920816310cc4ab40af8866253a035c0b100d502b62198b33185a25d2054c43301aa255400040a58b9e001a04fc093000e0f7c22e409986ce037a04bc43313b2180c4eb40398072028a04ac41506d5023e0b7800a811712d4005405b80b60e72043c53d001501de18e800a802b0054378405b8702009a028c4b304063b2c0bd8a66807f0f74003401b89de001a000c051169e006c53e8b930002002c287803f00b625b404a804280b712cc7428afb0cc2006c53e90cf0d122cac301808e80a300045c98b4f00a2002a00dc087003625b402d89d111de019e0e9807680b72d3c04f800b1726014628784b31d0a022c57d401b813e002c5a784b30a1e0dcc5c98e8515f6019c29d8b94801321040034001813e29f40568009147602641b68059012e25b400d8161000240d40288afb00b602948344051830e060c04981cf0712218405489d0800302b45a7866100022e542a286890c062e4a00dc09f1c1229f2000c063096a025c009805113a225b457d8093012e003400d8a3b01320002056c03f012e0a92054c29f0ee9027e04b896d013e074c477409f810e025c4b68099013d029604b81650035027e1ce8381030606240b088952212274204cc147012f2d3c330904d0d1a15143a584350e8209d40b8800d17261224636401b93a225b401f811510b6006c53e81d3012e43bc57d409780261bb45ca4095872e29f427484b114f9023e4d18b9481170dc40338b95172614ec5a74087801a28ea041c433166901f62198b9a80f704f42198a6a80eb0f5439a400380063922039c003076101be001819480d3000c0db406780063f52031c00305c90186001898880bf000c880405d800640ca02dc00321310166001868480ab000c0de404f8d92038a025c0630ebd00f623e807c8073180c0d740298ba6001a005c13d0015009e12886690261002e219804b000e002c01c8b6d004e2de2005c02915da00e45b683df042a002c01e837f0bea0bfc158808f08b9012e0148aed00722db40068a29009305040034047843a04e201ec003001600e45b6803d16f20ec401f800709fa2cfa01ec00d145200e45b689c500522bb400383df0b3900ee1ef8006807300e45bb802f019500e600584b100722de45bb8603138a2464539403992d2002a015c5d9000d00a6001800b06f625545b6400b801610cc09e803e803f0f84003401983a60e7417a80ce8017001c001813d0dba002c5b6801f00322bb417283df16f217648738b7680331b7409e801916f2002c5b6802796ee176469640198932006200fc13d0dba002c5b6801f0052046471789c48017007c01481191872000c005813d0dba007c53981d300520464013800d0056) (ReplayFast.packedGroup 6 0x3341c0854f04ea000409a814b06d5005600f8005007e00540a080030192003406c803500e9005602b801f000a000c00a87650cc201a200ac057000a180c1c1800d007e00540128039005d005600f800308a200fc0398161002a12bc03c90210161005648c803f025e037c0a790210636132c2a882bf0496024483e83d9002901ce1c0803f003e000c48c814f011e0daa02bc03f0176028403d403f807e01cc03b807b0cc2015a041ca2d000901de0028a2d00e7007c0a6801f010602640534057800a180c02a837301ea01ec309868b028a112c02b401f801a01dc039801f013a00be07180b303b205ea00fc09d00ee01cc00f802f056602bc0428036805f376401780e680e701cc054800b019102a6039800d01b2005c000801f008d01ce0068073002e007408240a1a19e029a03bc00d01b605fc039c073003f003400f80db02fe01dc03d401f803e02761b9809c81131264061401f8016028400f83d50152022406589250171022600680a90156022401740ab816600940ec8545104e15a200fc01f014102a600680e301ce030c7368c2d0002085450040a18016003406480af01a2036200fc017003d02764a6801c8113048404440778e12029a031c1610a8a01da02dc0e70e0e02c2017c96b0161002e0318003800602740008005001a180c2bf8371050e03fc77387ab04ea037415e86370cc20e0418a807b02561a3c1cd839d040a11d4173800a8007001401781730216000c0708371014e074c02d409d800a00bc0ad409b81560e7204cc11d000a0dcc00e812706360f5410a896f0b2205ca03ace2f00020c6c10a83170c6e092c1468275052a0dac1b181610d06061c2d58075015d023e13a824a80870034021403981b2151408b86610d12023c22880810071023e07480a680e7049c05340699cfa02e2021c6c901450076001804300aa0072011c0c703d605ac86f401d8006008c02f85fd028a0dcc1b2836912b60b4c00e9071033e07ac1eb4023800201a407e8003004605c405340698002001401f8373087601a410e9011062a09d431e83a280d30174034406f801a036a034c00d022d01763098004807f000c01f8005017212cc02e800101aa2024441405d807e000c05c80050066005c29d80c4807f05141b98005007e05cc305865f06b2112c345403f8006017c02a8033028a00fc00085fd00e613ac04e8059811601dc0b184d702b2200a01fc00300aa220c0a2800d016a0dcc2c3803f0192022c4f2403f807e03ec1ae845c80ab000c05440338006010a008c3730ec63aec1e68364801706b413b4003800a003407f800300220e040058d910289000e008838100160514001806f09d201ec08f82dd059e03f2008c37306c6002c0a2806f0336000413a80050afe0044019400b86e6002c2fd80588017066c005806f00023a9c00282750afe00ce2f590b90319002e034803302ca37440054033800621541b98033033e238c0f780548067000c42a83730142026c019815900ba055c04c405d80062154050803302b2026c2454033811e002c0a1803280ab0564245400380aa034c0a28e0901a605141b9805d06ca034c0a2837301ae0a840cf81bf000614040b24003800a10d471381730cd2000c0cb40d7828a3f8a069c06303360004002857f00aa034c06b80f30876265475340d380aa066c00080050c06034c1c380ee81a7001418480d301f9035e0b080d700aa049407740d781ae0584092c1250009035e031805501ae03f2092c43b0a62252408c4021804217a202bc7ab000217ac2c081730bda10d42bd8373028a062c0b1814302761d6c09285f90066015c0d085a8824b0dcc0a2836906ca0b4c02181ed03f6056430c81248317062c0b2c14502c9006e00d8cc8803f007c000418d8c0603ca0c4c6030009061629d800482f305e422a80be8307422c00241798272041c0b6c0b520ea02ca098c08b09b1040e0028155211502960b980a50001021e0838347110502162a5816d14bd020608380170076000203fc0170932000404f8106808b022c04340258166020401281790145009607f807f010a041c01280b5016604c400b8001030606140c4839d02c2040c1c081b107060dac1cf827505c2280c0228219007635e421a843702c9060e04080b280ff01fc0c0c0a3016602040bcc0ff0dda02d203fc499004b02cc07181d900fe2f5408a8181029a00942a4906f13be14bc275822701b100960718025010e05e42b7418181c602cc07f8929016901fe05980e303b2058403f807702f7038c17c856e80ff02cc071811700fe29ea0bcc08b05f1001e210800682ef107c00341758856001a0b8c4fd000d05be203800682db13d4003400b8a7e002a0b2c5410015058e2a1800a82bb111400541598aa6002a0abc5550015052e0ba800a828b05c400541438976002a09dc4bd0015040609e810081ff03fc03180a2820b02cc05390cf022d03fe30f80ff000200e4302800681ff018c051810502e6001408b82d7000d03de0718117014e13e482340f18f560a441ac8001042a0b140b940ed862605ca06ec1e9205e1d9206bc0f301a7144400240d180ce029a065c0df03b2030205fc107043a220a03ed0e7000900f62a2827d028500660ab80ef01fa004e2a5856a800b004c0d380048027004c03e80630009004e000801301ba032c00c803d0a8a))) (q (q (ReplayFast.packedGroup 5 0xe402080130d9202e2020c00100060074017808b00d6002c01a80390d92032a01cc0030d92030a01ac02f003a01ac07180b301b6021408b402f80d6002c006801d00d6000c00380a7005e037c05a80c10172054c0b88317019e45841018062805f00bc053801d0002087424c8347063600ac020402f80d6029c00e80b301b602d403f80388013043439b9046800f007402b8009000201ac0018045000e00bc023807b0176042c07a800d01b60d1c10e803502d2188449d4047801a0e04000803f01c202cc1718347044a12ac13a8094807f029c01cc1d30dda019c051402f80d6001c02283810002000c06080b9018a037c1c18385005e003405a8551007209441a280a702a604fc0e9812906360afc0af80c3043e02dc2758071129204c201cc06502e612ac2058409007d001e022800900d6000400380c107060e14006806b01be220c060861f016a012401d80751106019422e817908e60712003c045001200040018007016203ac00680b3043a00d418a80471292153c309830f061a114c3d786cf08ad001e0048001009e001c0068038800f0024000800d000e021a027c09f00010116004804300d60004001804f00f602ec07a86611b22024c34685450076011421a845a809f0004001809b01623644006808b0d9202ca021c06b0182026c06f40158006010c08f8d910029010e03580031cfa01ec6c8808b0d9201ba00ac08b00850026000800300ae0024027805b000a01a408f8015029a364401a40698056044202dc0b90cc2025c345404f801201ac02b804f0182037c75f8088809f0024000805b0006003424c8d911e72022c027405b80d601ec0588ebf09320462004c05b001205dc034400980e6016c02b800100ee0d1c05c8009011101de006806b0166036c14d849901c501d61c680a680e7016c02b800100e603141a3814c80e7016c696800480d301f4000405b80ae1004000802b000e016c006810280b702941c0805b05ee046c20a833e80b70294013878d082a1bd4248405780d6002a01fc10f0436087c0178551022500de2928130803f000c01b803f0c06016c3448545026e007c727804480a7002403c845c807f047c00480bc8073041c05f8138806f03f400480ee806b022c353401f8186152c05c401b82e600a40da400380d6000a00ac00d02a9000e00a801f0005005600f803f002a03840a680c501a2042a00ac0150036015a017c2e703ae0e7a00dc01f007e000c00d80df00a6246200dc00d002a00140c4803f003e060401f801f0006048400d80750171005600a80050212007c0a08003006e19840bf80c905c600fc0578123001a0364345868901e2) (ReplayFast.packedGroup 4 0xc005808b20ca126c453400b8002002c007802b002e25a40f98025004e000400b806b003a0062013c00112d20344058401d8002005c09b893b003a009a015c00b001e020c08f805d01e500a608c80b11252047a013c173123a001200ec001000a3e140b3818c801f02e402e8882801700040018313002a002c00180b9000205cc0b7800f09d6080a00ac00100270404001400b8016015401f80e0801739dc003c003000200a407640018002002c02b801d000e004c00a80c3043a0522003c06b003a002c0038018802b000401d81828027000401d800700a5002e006806b001600740038013002a041c040816c802b000400a800300a2029403686c8802b01ac005801d000e0004441804300760e040a3800300d6002c00980a5004e01b403084150d060232009c06b001600740068013016a054401540138026000402380148057001c00080c5110600ac01d906a802701ac005801d001a01ac06080db00020874001806b0176001c07a8a0304ea1b24035800300f6022c6c8854f1bd23b02003c00700d600bc009802d00f61cdc101402d80ae007401680b1006a037a016c057005e004c09b802d006a02140614035801a00d40178013026e001c000821d068e04e418a817522c100b60168118802700340358003001600d4045802f0002)) (q (ReplayFast.packedGroup 3 0x5840c281628017002c000800f002e005406f808301c1002e000800f002e000c005808b003203144f2801a803300040078017007d003e07b800b000600dc0078001022a0c6c10a8a0702e6000c002803d0fb5003e0078019000a0054330801e8033005401480b8802b002c00780118006022c02f8033015a0514011805902b215cc0b1827b00223f8a007c003001600041f680e5001e04b40268001000603941f6812d0116419418f803102ba0c4c0be80f8801f002c000800301160c7c292800b002a00042fb800307da00140459065063e012c007846f092615c421a8673029604cc48090f9035215ec010400f8002) (q (ReplayFast.packedGroup 2 0x15c006800100d6000c005807b001203d4007810b000e001418981730cc605bc30085810b6d003e000806b0016002400980f4801301ac005807b0002003c00b8008801f0014005806b0182003c05d807b08a2184c008400f80d6042c03d8093000641d422c83d5086a003c0c2808a801f000c26d8115030e) (ReplayFast.packedGroup 0 0x27a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28414 : (runProg 6 (evenMask 217) (s28414,get4 s28414 0) p28414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h91 h93 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28414 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4535,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5368,Z811,Z811⟩,⟨Z1765,(R Z6526 u116 116),Z1765,Z1765⟩,⟨Z2826,Z7476,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5648 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6775,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z389 1),Z4926,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R Z5748 u117 117),Z1223,Z1223⟩,⟨Z2253,Z6890,Z2253,Z2253⟩,Z3609⟩,⟨⟨Z663,Z5202,Z663,Z663⟩,⟨Z1553,(R Z5843 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z7121,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4598 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z5390,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,Z6698,Z1821,Z1821⟩,⟨Z2885,(R Z7671 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z290,(R (R Z4826 u76 76) u100 100),Z290,Z290⟩,⟨Z1112,(R Z5670 u100 100),Z1112,Z1112⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z6808 u28 28),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3355⟩,⟨⟨Z459,Z4950,Z459,Z459⟩,⟨Z1328,(R Z5770 u117 117),Z1328,Z1328⟩,⟨(R (R Z2291 u76 76) u107 107),Z6928,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3750⟩,⟨⟨(R Z703 u110 110),Z5263,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,Z5962,Z1633,Z1633⟩,⟨Z2605,(R Z7170 u116 116),Z2605,Z2605⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4650,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5412 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1897,Z6733,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7763 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4857 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5693 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6838,Z2136,Z2136⟩,Z3424⟩,⟨⟨(R Z514 u27 27),Z5010,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5796 u107 107),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7025 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5288 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z7253 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4294⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4703,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5613 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1953 104),Z6752,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7829,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z334,(R Z4881 u76 76),Z334,Z334⟩,⟨Z1196,(R Z5717 u107 107),Z1196,Z1196⟩,⟨Z2196,Z6866,Z2196,Z2196⟩,Z3498⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨(R u93 Z1487 93),(R Z5819 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7064,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4028 u76 76)⟩,⟨⟨Z779,Z5344,Z779,Z779⟩,⟨Z1726,Z6322,Z1726,Z1726⟩,⟨(R Z2689 u20 20),(R Z7358 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4554 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z5374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z6554 u28 28),Z1779,Z1779⟩,⟨(R u63 Z2833 63),Z7549,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5655 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6782,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R Z5755 u107 107),Z1228,Z1228⟩,⟨Z2257,Z6894,Z2257,Z2257⟩,Z3644⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5237,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5848 u117 117),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u121 Z2541 121),Z7138,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4612 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z5395,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1828,Z6714,Z1828,Z1828⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7714,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z294,(R Z4836 u76 76),Z294,Z294⟩,⟨Z1124,(R (R Z5675 u100 100) u107 107),Z1124,Z1124⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6816 u116 116),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3373⟩,⟨⟨Z476,(R Z4987 u117 117),Z476,Z476⟩,⟨(R Z1338 u89 89),Z5776,(R Z1338 u89 89),(R Z1338 u89 89)⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,Z3799⟩,⟨⟨(R u7 Z710 7),Z5269,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5982,Z1638,Z1638⟩,⟨Z2611,(R Z7186 u116 116),Z2611,Z2611⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z943 u27 27),(R Z5588 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1920 u117 117),(R Z6738 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),Z7778,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4863 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5698 u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6842 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5015,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5802 u107 107),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u63 Z2404 63),Z7040,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5294 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z6094 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7270 u116 116),Z2665,Z2665⟩,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5621 u107 107) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1962 104),Z6756,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7840 u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4887 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),Z5725,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u171 171),Z6871,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3505⟩,⟨⟨(R Z625 u29 29),Z5042,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z5824 u117 117),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7070,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4038 u76 76)⟩,⟨⟨Z784,(R Z5348 u117 117),Z784,Z784⟩,⟨Z1744,Z6370,Z1744,Z1744⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7416,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z6602,Z1789,Z1789⟩,⟨Z2858,(R Z7593 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z265,(R (R Z4790 u76 76) u107 107),Z265,Z265⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5659 u100 100) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6787,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨(R u65 Z431 65),(R Z4940 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5759 u107 107),Z1288,Z1288⟩,⟨Z2261,(R Z6899 u116 116),Z2261,Z2261⟩,Z3651⟩,⟨⟨Z683,(R (R Z5249 u100 100) u107 107),Z683,Z683⟩,⟨(R u91 Z1585 91),(R Z5857 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2556 u117 117),(R Z7150 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4616 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z5400,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,(R Z6721 u28 28),Z1838,Z1838⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7732 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4841 u76 76) u100 100),Z298,Z298⟩,⟨Z1128,(R Z5680 u100 100),Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z6825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z486,(R Z4994 u100 100),Z486,Z486⟩,⟨(R u91 Z1373 91),(R Z5783 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6953,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3825⟩,⟨⟨(R u7 Z719 7),(R Z5273 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z6006,Z1649,Z1649⟩,⟨Z2620,Z7198,Z2620,Z2620⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5594 u100 100) u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1924,Z6744,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7800,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4868 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5703 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z6856,Z2166,Z2166⟩,Z3447⟩,⟨⟨Z551,(R Z5022 u107 107),Z551,Z551⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z5807 u107 107) u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2423,Z7049,Z2423,Z2423⟩,(R Z4012 u76 76)⟩,⟨⟨Z761,Z5301,Z761,Z761⟩,⟨(R u65 Z1704 65),Z6138,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R Z7288 u116 116),Z2671,Z2671⟩,Z4308⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4724,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5629,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,Z6761,Z1977,Z1977⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z362 71),(R Z4895 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z5734 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2245,(R Z6881 u116 116),Z2245,Z2245⟩,Z3521⟩,⟨⟨(R u93 Z635 93),Z5049,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5829,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u104 Z2485 104),Z7076,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4044 u76 76)⟩,⟨⟨Z800,(R Z5355 u100 100),Z800,Z800⟩,⟨Z1757,Z6422,Z1757,Z1757⟩,⟨(R u126 Z2809 126),(R Z7449 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4504 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z871,(R Z5384 u107 107),Z871,Z871⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6646 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7616 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z270,(R Z4794 u76 76),Z270,Z270⟩,⟨Z1103,(R Z5665 u100 100),Z1103,Z1103⟩,⟨(R u104 Z2070 104),(R Z6796 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3326⟩,⟨⟨Z452,Z4945,Z452,Z452⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5764 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2268,Z6920,Z2268,Z2268⟩,Z3668⟩,⟨⟨Z695,(R Z5255 u100 100),Z695,Z695⟩,⟨Z1614,Z5866,Z1614,Z1614⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7156 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4631,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z5405,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,Z6727,Z1876,Z1876⟩,⟨(R u57 Z2945 57),(R Z7750 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4846 u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5685 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6832,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨(R Z490 u76 76),(R Z5000 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u91 Z1385 91),(R Z5791 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z7009,Z2336,Z2336⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z725 7),(R (R Z5281 u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z6030,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2651,Z7234,Z2651,Z2651⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4687,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5606,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6748,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7819,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z5711,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u110 110),(R Z6861 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3472⟩,⟨⟨Z559,Z5030,Z559,Z559⟩,⟨(R u84 Z1438 84),(R (R Z5812 u107 107) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2449 u107 107),Z7056,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4020 u76 76)⟩,⟨⟨Z774,Z5310,Z774,Z774⟩,⟨Z1717,Z6206,Z1717,Z1717⟩,⟨Z2678,Z7300,Z2678,Z2678⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4740 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1046,Z5636,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6768,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z368 71),(R Z4901 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R Z5739 u117 117),Z1217,Z1217⟩,⟨Z2249,Z6886,Z2249,Z2249⟩,Z3546⟩,⟨⟨Z652,Z5197,Z652,Z652⟩,⟨(R u126 Z1542 126),Z5835,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7081,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z807 u76 76),(R Z5360 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1761 u100 100),Z6462,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),(R Z7466 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5369 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1767,(R Z6538 u28 28),Z1767,Z1767⟩,⟨(R u63 Z2827 63),(R Z7484 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),Z5650,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6777 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),Z5750,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,Z3611⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5204 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z5844,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2524 57),(R Z7126 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4602 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z5391,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z6702 u116 116),Z1822,Z1822⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7693 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z291,(R Z4828 u76 76),Z291,Z291⟩,⟨Z1116,(R (R Z5672 u100 100) u107 107),Z1116,Z1116⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6810,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3357⟩,⟨⟨Z462,(R Z4979 u100 100),Z462,Z462⟩,⟨Z1331,Z5772,Z1331,Z1331⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6931,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3754⟩,⟨⟨(R Z704 u110 110),(R Z5264 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,Z5970,Z1634,Z1634⟩,⟨(R Z2607 u116 116),(R Z7172 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4652,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5413 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z6735,Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4859 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5694 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2140,(R Z6839 u28 28),Z2140,Z2140⟩,Z3425⟩,⟨⟨Z515,(R Z5012 u107 107),Z515,Z515⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5798 u107 107) u117 117),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7032 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5289,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z7258,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4704,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),Z5615,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1954 104),Z6753,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3032 57),(R Z7830 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4883 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5718 u107 107),Z1197,Z1197⟩,⟨Z2198,(R Z6867 u116 116),Z2198,Z2198⟩,Z3500⟩,⟨⟨(R Z620 u29 29),Z5037,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5820,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2454,Z7065,Z2454,Z2454⟩,(R Z4030 u76 76)⟩,⟨⟨Z780,Z5345,Z780,Z780⟩,⟨Z1729,(R Z6342 u116 116),Z1729,Z1729⟩,⟨(R Z2691 u20 20),Z7400,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4488 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4562,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5375,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,(R (R Z6562 u28 28) u116 116),Z1782,Z1782⟩,⟨(R u63 Z2836 63),(R Z7550 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4780 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5656 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z6783 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z422 65),(R Z4933 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,(R Z5756 u107 107),Z1232,Z1232⟩,⟨Z2258,Z6895,Z2258,Z2258⟩,Z3645⟩,⟨⟨Z679,Z5239,Z679,Z679⟩,⟨(R u93 Z1581 93),Z5850,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2542 121),(R Z7143 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4613 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z5397,Z897,Z897⟩,⟨Z1832,Z6715,Z1832,Z1832⟩,⟨(R u104 Z2907 104),(R Z7716 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z295,(R (R Z4838 u76 76) u100 100),Z295,Z295⟩,⟨Z1125,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1125,Z1125⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6818,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3375⟩,⟨⟨Z483,Z4989,Z483,Z483⟩,⟨(R Z1339 u89 89),Z5777,(R Z1339 u89 89),(R Z1339 u89 89)⟩,⟨Z2310,Z6940,Z2310,Z2310⟩,Z3800⟩,⟨⟨(R u7 Z713 7),Z5270,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5990 u28 28),Z1643,Z1643⟩,⟨(R Z2612 u116 116),(R Z7192 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4658 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R (R Z5589 u100 100) u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1921 u117 117),Z6740,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7780 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4864 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5699 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6844 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨Z547,Z5016,Z547,Z547⟩,⟨(R u91 Z1424 91),(R (R Z5803 u107 107) u117 117),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u63 Z2407 63),Z7042,(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7274,Z2667,Z2667⟩,Z4305⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5623 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6757,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3071,Z7841,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4890 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5728 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2242,Z6878,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R u93 Z628 93),(R Z5043 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5825,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7072 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4040 u76 76)⟩,⟨⟨Z788,Z5350,Z788,Z788⟩,⟨Z1746,Z6374,Z1746,Z1746⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7427,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4571,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z859 u89 89),Z5380,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1791,Z6614,Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7596 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4791 u76 76),Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5661 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2058 104),Z6789,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3319⟩,⟨⟨(R Z436 u89 89),Z4941,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1296,Z5761,Z1296,Z1296⟩,⟨Z2262,Z6900,Z2262,Z2262⟩,Z3661⟩,⟨⟨Z684,(R Z5250 u100 100),Z684,Z684⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5858 u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2560,Z7152,Z2560,Z2560⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4621,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),Z5401,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1840 u40 40) u164 164),Z6723,(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R u57 Z2939 57),(R Z7737 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4842 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5682 u100 100),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6827 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R Z487 u76 76),(R Z4995 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1375 91),(R Z5784 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6964,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),Z6014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2623,(R Z7200 u116 116),Z2623,Z2623⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z958 91),(R Z5596 u100 100),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6745,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7801 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4869 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5705 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6857,Z2171,Z2171⟩,Z3469⟩,⟨⟨Z553,(R Z5023 u107 107),Z553,Z553⟩,⟨(R u84 Z1431 84),(R Z5808 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,Z7050,Z2429,Z2429⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z770,Z5305,Z770,Z770⟩,⟨Z1706,(R Z6162 u116 116),Z1706,Z1706⟩,⟨Z2672,(R Z7290 u116 116),Z2672,Z2672⟩,Z4450⟩⟩,⟨⟨⟨Z163,(R Z4734 u76 76),Z163,Z163⟩,⟨(R (R u84 Z1022 84) u116 116),Z5630,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6762 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4896 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1212,Z5735,Z1212,Z1212⟩,⟨Z2246,(R Z6883 u116 116),Z2246,Z2246⟩,Z3522⟩,⟨⟨(R u93 Z641 93),(R Z5051 u117 117),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5830,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2487,Z7078,Z2487,Z2487⟩,Z4056⟩,⟨⟨Z804,(R Z5356 u100 100),Z804,Z804⟩,⟨Z1758,(R Z6442 u116 116),Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z7454,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5386 u107 107) u117 117),Z873,Z873⟩,⟨(R (R Z1816 u100 100) u107 107),Z6650,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2876 u127 127),(R Z7628 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z287,(R (R Z4795 u76 76) u117 117),Z287,Z287⟩,⟨Z1104,(R Z5666 u100 100),Z1104,Z1104⟩,⟨(R u104 Z2071 104),Z6799,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3351⟩,⟨⟨Z453,Z4946,Z453,Z453⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5765,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2280,(R Z6922 u28 28),Z2280,Z2280⟩,Z3670⟩,⟨⟨(R Z700 u110 110),(R Z5256 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5869 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7159,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z5406,Z909,Z909⟩,⟨Z1879,(R Z6729 u116 116),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7751 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4847 u76 76) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5689 u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413⟩,⟨⟨Z491,Z5006,Z491,Z491⟩,⟨(R u91 Z1387 91),(R (R Z5792 u107 107) u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,(R Z7014 u116 116),Z2339,Z2339⟩,Z3955⟩,⟨⟨(R u71 Z733 71),(R Z5283 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z6038,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2656,Z7241,Z2656,Z2656⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4688,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5608 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6749,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z7821 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4873 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5712,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z6862,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3473⟩,⟨⟨Z561,(R Z5032 u117 117),Z561,Z561⟩,⟨(R u93 Z1475 93),(R Z5814 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7058 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4022 u76 76)⟩,⟨⟨Z776,(R Z5340 u100 100),Z776,Z776⟩,⟨Z1720,(R Z6226 u116 116),Z1720,Z1720⟩,⟨Z2680,Z7301,Z2680,Z2680⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4742 u76 76) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1047 u29 29),(R Z5639 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1996 7),(R Z6769 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4921,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),Z5741,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2250,Z6887,Z2250,Z2250⟩,Z3547⟩,⟨⟨Z653,Z5198,Z653,Z653⟩,⟨(R u126 Z1544 126),Z5838,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z7087,Z2507,Z2507⟩,Z4082⟩,⟨⟨Z808,(R Z5361 u100 100),Z808,Z808⟩,⟨(R Z1762 u100 100),Z6466,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),Z7468,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4518 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5371,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z6542 u28 28),Z1770,Z1770⟩,⟨Z2828,(R Z7486 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5653 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6778,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4930,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),(R Z5753 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2255,Z6892,Z2255,Z2255⟩,Z3613⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5206,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),Z5845,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2525 57),(R Z7130 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4603 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R Z5393 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1826,(R Z6710 u116 116),Z1826,Z1826⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7696 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z292,(R (R Z4829 u76 76) u107 107),Z292,Z292⟩,⟨Z1119,(R (R Z5673 u100 100) u107 107),Z1119,Z1119⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6811,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3359⟩,⟨⟨Z472,Z4985,Z472,Z472⟩,⟨(R Z1336 u89 89),Z5774,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6934,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3756⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1635,Z5974,Z1635,Z1635⟩,⟨(R Z2608 u116 116),Z7181,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5415,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1902,Z6736,Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z7765 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4860 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5695 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z6840 u28 28),Z2151,Z2151⟩,Z3427⟩,⟨⟨(R Z518 u27 27),Z5013,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5799 u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2401,Z7037,Z2401,Z2401⟩,(R Z3988 u76 76)⟩,⟨⟨(R u71 Z745 71),Z5290,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z7265,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4298 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4713 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5617 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1956,(R Z6754 u28 28),Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z7832 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4884 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,(R (R Z5721 u107 107) u117 117),Z1198,Z1198⟩,⟨Z2207,Z6868,Z2207,Z2207⟩,Z3501⟩,⟨⟨Z621,(R Z5038 u117 117),Z621,Z621⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5821,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2461,(R Z7066 u116 116),Z2461,Z2461⟩,(R Z4031 u76 76)⟩,⟨⟨Z782,Z5346,Z782,Z782⟩,⟨Z1732,Z6354,Z1732,Z1732⟩,⟨(R Z2692 u20 20),Z7404,(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z5376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R Z6566 u28 28),Z1787,Z1787⟩,⟨(R u63 Z2839 63),(R Z7562 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5657 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6785,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),(R (R Z5757 u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,Z3647⟩,⟨⟨Z680,(R Z5243 u117 117),Z680,Z680⟩,⟨(R u93 Z1582 93),Z5854,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2547 121),Z7145,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4614 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z5398,Z899,Z899⟩,⟨Z1833,Z6716,Z1833,Z1833⟩,⟨(R u104 Z2914 104),Z7717,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z296,(R (R Z4839 u76 76) u100 100),Z296,Z296⟩,⟨Z1126,(R (R Z5677 u100 100) u107 107),Z1126,Z1126⟩,⟨Z2083,(R Z6819 u28 28),Z2083,Z2083⟩,Z3378⟩,⟨⟨Z484,(R Z4992 u100 100),Z484,Z484⟩,⟨Z1340,(R Z5779 u117 117),Z1340,Z1340⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6942,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3823⟩,⟨⟨(R u7 Z714 7),Z5271,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z5998,Z1644,Z1644⟩,⟨Z2613,Z7194,Z2613,Z2613⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5590 u100 100),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1922 u117 117),Z6741,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7797,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4865 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5700 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6845 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨Z548,(R Z5017 u117 117),Z548,Z548⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5804 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u63 Z2409 63),(R Z7043 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4008 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5298,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6126,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7275,Z2668,Z2668⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5626,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1966 104),Z6758,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7849 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4891 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,Z5730,Z1206,Z1206⟩,⟨Z2243,(R Z6879 u116 116),Z2243,Z2243⟩,Z3517⟩,⟨⟨(R u93 Z631 93),Z5045,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5826,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7074,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R Z4042 u76 76)⟩,⟨⟨Z794,(R Z5353 u100 100),Z794,Z794⟩,⟨Z1755,(R Z6394 u116 116),Z1755,Z1755⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7437,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4496 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4576 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5382 u107 107),Z864,Z864⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6622 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7610 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z268,(R Z4792 u76 76),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5663 u100 100) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),Z6790,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3321⟩,⟨⟨Z440,Z4942,Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2264,Z6910,Z2264,Z2264⟩,Z3663⟩,⟨⟨Z686,(R Z5252 u100 100),Z686,Z686⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5860,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2576,Z7154,Z2576,Z2576⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z35,Z4622,Z35,Z35⟩,⟨(R u84 Z904 84),Z5403,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6724,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4843 u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5683 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z6829 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R Z488 u76 76),(R Z4996 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1377 91),Z5786,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2332,Z6975,Z2332,Z2332⟩,Z3866⟩,⟨⟨(R u7 Z722 7),(R Z5277 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),(R Z6022 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,Z7211,Z2632,Z2632⟩,Z4282⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z5598,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6746 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7813 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4870 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5709,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6859,Z2177,Z2177⟩,Z3470⟩,⟨⟨Z555,(R (R Z5025 u107 107) u117 117),Z555,Z555⟩,⟨Z1433,(R Z5809 u107 107),Z1433,Z1433⟩,⟨Z2431,(R Z7051 u116 116),Z2431,Z2431⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z771,(R Z5307 u117 117),Z771,Z771⟩,⟨Z1712,(R Z6194 u28 28),Z1712,Z1712⟩,⟨Z2674,Z7295,Z2674,Z2674⟩,Z4463⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4735 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,Z5633,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3107⟩,⟨⟨(R u71 Z365 71),(R (R Z4898 u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),Z5736,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,Z3524⟩,⟨⟨(R u93 Z644 93),(R Z5052 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1539 126),(R Z5832 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u104 Z2489 104),Z7079,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4058⟩,⟨⟨(R Z805 u76 76),(R Z5357 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1759 u100 100),Z6446,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2813 126),Z7461,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4590 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z5387 u107 107),Z882,Z882⟩,⟨(R Z1817 u107 107),(R Z6666 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7648 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R Z4796 u76 76),Z288,Z288⟩,⟨Z1105,(R (R Z5668 u100 100) u117 117),Z1105,Z1105⟩,⟨(R u104 Z2072 104),Z6802,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3352⟩,⟨⟨Z456,Z4947,Z456,Z456⟩,⟨Z1325,Z5766,Z1325,Z1325⟩,⟨(R (R Z2289 u100 100) u107 107),Z6925,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3727⟩,⟨⟨(R Z701 u110 110),(R Z5259 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5954,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7161 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4643,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5409,Z910,Z910⟩,⟨Z1893,Z6731,Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4849 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5690 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6835,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415⟩,⟨⟨(R Z492 u76 76),Z5007,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5793 u107 107),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7018,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5285,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z7244,Z2658,Z2658⟩,Z4290⟩⟩,⟨⟨⟨Z88,(R Z4695 u117 117),Z88,Z88⟩,⟨(R u84 Z1002 84),Z5609,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6750,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3021 57),Z7827,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4874 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5713 u117 117),Z1182,Z1182⟩,⟨(R Z2188 u110 110),Z6863,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3489⟩,⟨⟨Z564,Z5033,Z564,Z564⟩,⟨(R u93 Z1476 93),Z5817,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2451 u127 127),Z7061,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4024 u76 76)⟩,⟨⟨Z777,Z5342,Z777,Z777⟩,⟨Z1723,Z6266,Z1723,Z1723⟩,⟨Z2683,Z7303,Z2683,Z2683⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4746 u76 76),Z194,Z194⟩,⟨(R Z1049 u29 29),Z5641,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),Z6772,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4924,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),Z5745,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2251,Z6888,Z2251,Z2251⟩,Z3548⟩,⟨⟨Z654,Z5200,Z654,Z654⟩,⟨(R u126 Z1545 126),(R Z5839 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),(R Z7105 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4084⟩,⟨⟨(R Z809 u76 76),Z5363,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,(R Z6486 u116 116),Z1763,Z1763⟩,⟨(R Z2821 u117 117),Z7470,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5373 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z6546 u28 28),Z1773,Z1773⟩,⟨(R u63 Z2830 63),Z7548,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4775 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5654 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6780,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5754 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2256,Z6893,Z2256,Z2256⟩,Z3642⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5236,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5847 u117 117),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R u121 Z2535 121),(R Z7133 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4610 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z5394,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7710 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z293,(R (R Z4834 u76 76) u117 117),Z293,Z293⟩,⟨Z1123,(R (R Z5674 u100 100) u107 107),Z1123,Z1123⟩,⟨(R u104 Z2080 104),Z6814,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3372⟩,⟨⟨Z473,Z4986,Z473,Z473⟩,⟨(R Z1337 u89 89),(R Z5775 u117 117),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6936 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3794⟩,⟨⟨(R u7 Z707 7),(R Z5268 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5978,Z1637,Z1637⟩,⟨(R Z2610 u116 116),Z7184,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4655,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5587 u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1919,Z6737,Z1919,Z1919⟩,⟨(R u121 Z2955 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4861 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5696 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6841 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨(R Z519 u27 27),Z5014,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1421 91),(R Z5800 u107 107),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2402,Z7038,Z2402,Z2402⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z746 71),Z5293,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6074,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z7269,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5618 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,Z6755,Z1957,Z1957⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7838 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4885 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,(R Z5723 u107 107),Z1202,Z1202⟩,⟨Z2209,Z6870,Z2209,Z2209⟩,Z3503⟩,⟨⟨(R Z623 u29 29),Z5040,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5823,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7067,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z783,Z5347,Z783,Z783⟩,⟨Z1743,Z6358,Z1743,Z1743⟩,⟨Z2735,Z7408,Z2735,Z2735⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5378 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z6594 u116 116),Z1788,Z1788⟩,⟨Z2848,Z7587,Z2848,Z2848⟩⟩,⟨⟨Z247,(R (R Z4787 u76 76) u100 100),Z247,Z247⟩,⟨Z1088,(R Z5658 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6786,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z428 65),Z4939,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z5758 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,Z6898,Z2260,Z2260⟩,Z3649⟩,⟨⟨Z681,Z5245,Z681,Z681⟩,⟨(R u91 Z1584 91),Z5855,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2548 121),Z7149,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4615 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z5399 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨(R u104 Z2920 104),(R Z7728 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z297,(R (R (R Z4840 u76 76) u100 100) u107 107),Z297,Z297⟩,⟨Z1127,(R (R Z5678 u100 100) u107 107),Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z6822,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z485,(R (R Z4993 u100 100) u107 107),Z485,Z485⟩,⟨(R u91 Z1372 91),Z5781,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6944 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3824⟩,⟨⟨(R u7 Z716 7),Z5272,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z6002,Z1646,Z1646⟩,⟨Z2619,Z7195,Z2619,Z2619⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4667,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R Z5591 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u117 117),Z6742,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7799,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4866 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5702 u100 100) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R (R Z6846 u28 28) u116 116),Z2164,Z2164⟩,Z3446⟩,⟨⟨Z550,Z5019,Z550,Z550⟩,⟨(R u91 Z1427 91),(R Z5805 u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u63 Z2413 63),Z7046,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4010 u76 76)⟩,⟨⟨Z758,(R Z5299 u117 117),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z6130 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,(R Z7276 u116 116),Z2669,Z2669⟩,Z4307⟩⟩,⟨⟨⟨Z141,Z4723,Z141,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5628 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1975 u110 110),Z6760,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7851 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4892 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),Z5733,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2244,Z6880,Z2244,Z2244⟩,Z3519⟩,⟨⟨Z632,(R Z5047 u117 117),Z632,Z632⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5828 u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7075,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4043 u76 76)⟩,⟨⟨Z799,(R (R Z5354 u100 100) u107 107),Z799,Z799⟩,⟨Z1756,Z6418,Z1756,Z1756⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7446 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,(R Z5383 u107 107),Z869,Z869⟩,⟨(R Z1814 u100 100),Z6638,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2874 u117 117),Z7614,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,(R Z4793 u76 76),Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5664 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2064 104),(R Z6791 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3322⟩,⟨⟨Z446,Z4944,Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5763,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2265,(R Z6915 u116 116),Z2265,Z2265⟩,Z3666⟩,⟨⟨Z690,(R (R Z5254 u100 100) u117 117),Z690,Z690⟩,⟨Z1606,(R Z5864 u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7155,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4624,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z5404 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,Z6725,Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4844 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5684 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6831,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨(R Z489 u76 76),(R (R Z4998 u100 100) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u91 Z1384 91),(R Z5789 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,(R Z6997 u28 28),Z2334,Z2334⟩,Z3868⟩,⟨⟨(R u7 Z723 7),(R Z5278 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),Z6026,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2634 u179 179),Z7231,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R Z5604 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),Z6747,(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨Z3018,(R Z7815 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4871 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z5710,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u110 110),Z6860,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3471⟩,⟨⟨Z557,(R Z5027 u107 107),Z557,Z557⟩,⟨(R u84 Z1435 84),(R (R Z5811 u107 107) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7053,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4018 u76 76)⟩,⟨⟨Z772,(R Z5308 u117 117),Z772,Z772⟩,⟨Z1713,Z6202,Z1713,Z1713⟩,⟨Z2677,(R Z7297 u28 28),Z2677,Z2677⟩,Z4464⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4739 u76 76) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1044 u29 29),(R Z5634 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z6767,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4899 u76 76) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1215 84),Z5738,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2248,Z6885,Z2248,Z2248⟩,Z3545⟩,⟨⟨Z647,Z5054,Z647,Z647⟩,⟨(R u126 Z1541 126),(R Z5833 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2498 104),(R Z7080 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4060⟩,⟨⟨(R Z806 u76 76),(R (R Z5359 u100 100) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1760 u100 100),Z6450,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),Z7465,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5388 u107 107),Z884,Z884⟩,⟨Z1820,(R Z6694 u116 116),Z1820,Z1820⟩,⟨Z2878,Z7669,Z2878,Z2878⟩⟩,⟨⟨Z289,(R Z4797 u76 76),Z289,Z289⟩,⟨Z1106,(R Z5669 u100 100),Z1106,Z1106⟩,⟨(R u104 Z2076 104),(R Z6804 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3353⟩,⟨⟨Z457,(R Z4948 u117 117),Z457,Z457⟩,⟨Z1326,Z5768,Z1326,Z1326⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6926,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3729⟩,⟨⟨(R Z702 u110 110),Z5262,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5958,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R Z7168 u116 116),Z2596,Z2596⟩,Z4245⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5410,Z915,Z915⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7753 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4855 u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5691 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z6837 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3422⟩,⟨⟨Z493,(R Z5008 u117 117),Z493,Z493⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5794 u107 107),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7020 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5287,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z6054,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),(R Z7250 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),Z5611,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1951 104),Z6751,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7828 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4879 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1191,Z5715,Z1191,Z1191⟩,⟨Z2194,Z6865,Z2194,Z2194⟩,Z3491⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5034,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u93 Z1481 93),Z5818,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7062,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4026 u76 76)⟩,⟨⟨Z778,(R Z5343 u107 107),Z778,Z778⟩,⟨Z1724,Z6318,Z1724,Z1724⟩,⟨(R Z2688 u20 20),(R Z7305 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1051 93),Z5645,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6773,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z387,(R Z4925 u100 100),Z387,Z387⟩,⟨(R u84 Z1221 84),(R Z5747 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z6889,Z2252,Z2252⟩,Z3550⟩,⟨⟨Z657,Z5201,Z657,Z657⟩,⟨(R u126 Z1546 126),Z5841,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z7116 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z810 u76 76),Z5367,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u100 100),(R Z6494 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2825,(R Z7472 u116 116),Z2825,Z2825⟩,Z4530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28414 ok28414)
