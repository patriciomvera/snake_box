import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s38920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 936857586492899398) (lf 57349)) (node (lf 3422855203) (lf 9150666010240467468316) (lf 3422855203) (lf 3422855203)) (node (lf 15235326147) (lf 1080992560946430024) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 1026915279751708683) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 9150404814656219037748) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9150666049822886068324) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 107764488110100) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 9060401224) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 981884780365283382) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 134704671424600) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 7305703371390492999706) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 1117021358502264839) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12282388647) (lf 9150666026733141884986) (lf 12282388647) (lf 12282388647)) (node (lf 4353854988144777773126) (lf 828753600028393480) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3318163) (lf 7969885242734605287460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3178833) (lf 8191264204709729747014) (lf 1597573)) (node (lf 10773132750418740527108) (lf 837764093523214380) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336097181701) (lf 9150611993433217990732) (lf 42336097181701) (lf 42336097181701)) (node (lf 56631493189671) (lf 7674593209172499939340) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 86321394720901) (lf 1080962874132037643) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204227498147) (lf 981883680853655604) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 1103500665089097736) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833839) (lf 828747003898052630) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 112159246434380) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 8855392018564662329398) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 7231754255613330292744) (lf 7583965257) (lf 7583965257)) (node (lf 8121147447) (lf 6272631663363885400096) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 8633886960198017777692) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515701) (lf 8855392024062220468288) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 7969786148149640167432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436549) (lf 1116987273641525292) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 8634103163766457532500) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 7453367388276404027404) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 864793392365174842) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 9150539922645040398388) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099844) (lf 1103492969447112726) (lf 43985633099844) (lf 43985633099844)) (node (lf 16040943791) (lf 828755799991205910) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981059645083369476) (lf 1053958870097805396) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691405331) (lf 9150666024534118629430) (lf 3691405331) (lf 3691405331)) (node (lf 5704933395) (lf 972852292208459784) (lf 5704933395) (lf 5704933395)) (node (lf 17249018073) (lf 7453277327278972731424) (lf 17249018073) (lf 17249018073))) (node (node (lf 6375612447) (lf 9150449837458353291292) (lf 6375612447) (lf 6375612447)) (node (lf 102816283967642) (lf 954875276826345544) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087639) (lf 8191246156226359771144) (lf 6376087639) (lf 6376087639)) (node (lf 3195163) (lf 936849888971980842) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 85771235803164) (lf 319495) (lf 319495)) (node (lf 1368229) (lf 9150566939844758159404) (lf 1368229) (lf 1368229)) (node (lf 98530627489893313900199942) (lf 1053968763756265558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 60480320978986) (lf 891800691847462932) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695883) (lf 918839886428602432) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8634112153373526245428) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 1103490771497566246) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177905) (lf 8191246163922941165590) (lf 16175177905) (lf 16175177905))) (node (node (lf 14564139159) (lf 1117012562409111559) (lf 14564139159) (lf 14564139159)) (node (lf 3557064724) (lf 8412670162993851039802) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547348) (lf 6051252706886319079432) (lf 48384216547348) (lf 48384216547348)) (node (lf 1958111) (lf 7305658340891777351716) (lf 1958111) (lf 1958111))) (node (node (lf 2214846493) (lf 8855392004271011168284) (lf 2214846493) (lf 2214846493)) (node (lf 12953526449) (lf 125351037157448) (lf 12953526449) (lf 12953526449)) (node (lf 6308888608) (lf 792710503452540940) (lf 6308888608) (lf 6308888608)) (node (lf 3309863) (lf 7453367408067613327408) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 936859785516154954) (lf 548869)) (node (lf 15235063971) (lf 8412526040109193527340) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 8412670172889455689804) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 828750301761896460) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 1116987273641295879) (lf 1269899) (lf 1269899)) (node (lf 58826892337187) (lf 8633913994989921583156) (lf 58826892337187) (lf 58826892337187)) (node (lf 50033081294923) (lf 9150666053121420951658) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 891820483057057812) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 125351037042695) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 1080963973643829302) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 1103500669249847366) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 936849887898239002) (lf 2023603) (lf 2023603))) (node (node (lf 102814874558611) (lf 1117024657037197323) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 981890277923422272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 7674593206973476683784) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 8191264186018032074788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3342673) (lf 8191327257303536304202) (lf 1204363)) (node (lf 15369281699) (lf 7822284272944942678060) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150469) (lf 981901273039814740) (lf 55530505150469) (lf 55530505150469)) (node (lf 531485236082262086) (lf 7674611223571009454092) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 112711552868493) (lf 1116991672963498036) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 1080962874132201524) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 1103472078054785036) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143398363182) (lf 7305631311597431685142) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 1053954470104891403) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 1053942375477067830) (lf 12953460881) (lf 12953460881)) (node (lf 132505178595533) (lf 7969624018563054534664) (lf 132505178595533) (lf 132505178595533)) (node (lf 2040055) (lf 7453223284083444187168) (lf 2040055) (lf 2040055))) (node (node (lf 17594132414476) (lf 7527091322972686172188) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711688377) (lf 1053947873035206720) (lf 16711688377) (lf 16711688377)) (node (lf 51683154018330) (lf 936849886690279432) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195157) (lf 8781532975879558823974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 9060286475) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 954857684774584364) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276495052932) (lf 8855473099850629562452) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 7969885229540465754124) (lf 16712081639) (lf 16712081639))) (node (node (lf 385031) (lf 102263910105146) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 1053941275965440052) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1103478676735262756) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 10256777031044682629126) (lf 1117009264881107028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 918836583665827898) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 7231799291609604079624) (lf 6107586627) (lf 6107586627)) (node (lf 2105589) (lf 909828290536620064) (lf 2105589) (lf 2105589))) (node (node (lf 10805829787) (lf 981870486714122268) (lf 10805829787) (lf 10805829787)) (node (lf 1581215) (lf 1035940071326974024) (lf 1581215) (lf 1581215)) (node (lf 6376054815) (lf 8191264170624869285896) (lf 6376054815) (lf 6376054815)) (node (lf 3178785) (lf 7453367404769078444074) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 9150620983040286703660) (lf 1368201) (lf 1368201)) (node (lf 1035941177349128326) (lf 1117024657037197398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 936838887815544852) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433759) (lf 1026926274868150283) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 9150666023434607001652) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1103500667370799146) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 8781623039076013375510) (lf 16174948529) (lf 16174948529))) (node (node (lf 14564139145) (lf 1053967664244621323) (lf 14564139145) (lf 14564139145)) (node (lf 134152768102564) (lf 9150539925943575281722) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098997070630109380) (lf 828750301493461000) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105537) (lf 828759099465662500) (lf 2105537) (lf 2105537))) (node (node (lf 4362346525) (lf 1116978477548617756) (lf 4362346525) (lf 4362346525)) (node (lf 17248559265) (lf 136347495612488) (lf 17248559265) (lf 17248559265)) (node (lf 6913040483) (lf 909804095509004300) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 7969885249331675054128) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 972891881070067792) (lf 286739)) (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 42336097181763) (lf 1026932871938097228) (lf 42336097181763) (lf 42336097181763)) (node (lf 55531914428452) (lf 7674566187574735667212) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42334217707533) (lf 98965375221812) (lf 42334217707533) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 8043645206227906461748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829174300739) (lf 1103472077786349576) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906480301) (lf 972886377069330452) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 128651921014856) (lf 11879456905) (lf 11879456905)) (node (lf 11216124826914795126800) (lf 8412634131997808754742) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8781650092566125297862) (lf 1103500669920936016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1108019663920054450) (lf 7674728324857902694426) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073901723) (lf 8486276978811053899804) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297269) (lf 7822338327135587500096) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882121) (lf 7305676339897124077576) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 918828887084433452) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 1080980466318360660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 7453277316283856453644) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 954863185621057590) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913991695816810634) (lf 8633995059783214399540) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 1103500665357533196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 7453223278585886048278) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 945853788618670227) (lf 1117004865827602443) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497320592) (lf 8634058111277509328950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080978823360118928) (lf 720650709317615624) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023607) (lf 7305658338692754096160) (lf 2023607) (lf 2023607))) (node (node (lf 87971467575436) (lf 9150404801462079504412) (lf 87971467575436) (lf 87971467575436)) (node (lf 32439015923739) (lf 9150566950839874437184) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 7305793433487435923464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 7674755353052736733222) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 8634031084182186917932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 47833655337027) (lf 9150666041026793046100) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974501) (lf 8781587004781436207116) (lf 1974501) (lf 1974501))) (node (node (lf 81605370723245044590002182) (lf 1053944576715079738) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1103492970386636836) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129789599792) (lf 936849887629803542) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12282159251) (lf 119856096297046) (lf 12282159251) (lf 12282159251)) (node (lf 12550824099) (lf 1026922976333332538) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 7969669054559328321544) (lf 14698569923) (lf 14698569923)) (node (lf 17249001711) (lf 7453376406470775062560) (lf 17249001711) (lf 17249001711))) (node (node (lf 10671579287) (lf 1080949679992668188) (lf 10671579287) (lf 10671579287)) (node (lf 1499311) (lf 116554004594760) (lf 1499311) (lf 1499311)) (node (lf 14967070879) (lf 8781587002582412951560) (lf 14967070879) (lf 14967070879)) (node (lf 3293473) (lf 7674755355251759988778) (lf 3293473) (lf 3293473)))) (node (node (node (lf 9740205138888510980100) (lf 864785695783780396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 819754093060210740) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 9150621008329054142554) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 909818389160312852) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 1116998269764829248) (lf 1187857) (lf 1187857)) (node (lf 1450159) (lf 7527136373262611120182) (lf 1450159) (lf 1450159)) (node (lf 5302214727) (lf 1103492971191943216) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7453205266386399789082) (lf 974931) (lf 974931))) (node (node (lf 118759605059720) (lf 1117018059967332363) (lf 118759605059720) (lf 118759605059720)) (node (lf 64874877435942) (lf 1116994970223034426) (lf 64874877435942) (lf 64874877435942)) (node (lf 48934106587207) (lf 7674566185375712411656) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371))) (node (node (lf 12953329823) (lf 8486529180390187106332) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 1080983764853276744) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1071933684510261260) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 8191264192615101841456) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7674737355146901635140) (lf 1106053)) (node (lf 29140078338083) (lf 819749695953223724) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505150531) (lf 8855419052257054507084) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369543845) (lf 828753600296828940) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 98965106901044) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 9150449850652492824628) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 972888576092618772) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202705) (lf 136348502523976) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 954863182332723254) (lf 16174686383) (lf 16174686383)) (node (lf 5436448841) (lf 5903588682303826657288) (lf 5436448841) (lf 5436448841)) (node (lf 2007221) (lf 7674755346455666966554) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539944263818) (lf 810733699665920028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 8043735284817523802176) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 7231916385199915925512) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 1026915279751938092) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182403) (lf 8634058127770183745620) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 936849886958714892) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 981884783653765174) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8412670159695316156468) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 1103472078725873686) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 7305658333195195957270) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 981901276328181844) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 9150611981338590085174) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 882780298318872584) (lf 1728595) (lf 1728595)) (node (lf 991350) (lf 7305676353091263610912) (lf 991350) (lf 991350))) (node (node (lf 10738704524) (lf 9150422815860589019164) (lf 10738704524) (lf 10738704524)) (node (lf 12550824107) (lf 9150611986836148224064) (lf 12550824107) (lf 12550824107)) (node (lf 122060489179290) (lf 8191237149027105013768) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277079) (lf 7453277332776530870314) (lf 3277079) (lf 3277079)))) (node (node (node (lf 882795696314450053) (lf 85771235688476) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15503646887) (lf 1035922479141011500) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 1035953265466703958) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 101165404733460) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 8486529193584326639668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 1103512761596231716) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 7969876227838769135638) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416458903) (lf 136347495612423) (lf 12416458903) (lf 12416458903)) (node (lf 29140480991253) (lf 1116994970222919738) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 7305604282303086018568) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105567) (lf 7674755349754201849888) (lf 2105567) (lf 2105567))) (node (node (lf 14966579351) (lf 954848888681562140) (lf 14966579351) (lf 14966579351)) (node (lf 532528) (lf 1053958868151468104) (lf 532528) (lf 532528)) (node (lf 6376005665) (lf 720652908340871180) (lf 6376005665) (lf 6376005665)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122437) (lf 918828887084204043) (lf 1122437) (lf 1122437)) (node (lf 1515697) (lf 8043600170231632674868) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 8855473108646722584676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 882802288551657492) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5435957261) (lf 116553870278663) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 9150449851752004452406) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7305658335394219212826) (lf 679987) (lf 679987))) (node (node (lf 32437673615379) (lf 1117019160485757030) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416639143) (lf 8855464078357723643962) (lf 12416639143) (lf 12416639143)) (node (lf 48934106488855) (lf 828752500516749320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 999900283352629284) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649808) (lf 8634112140179386712092) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 3615931174303144902723) (lf 1080989262411497544) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15772459235) (lf 7969669056758351577100) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 909834889216999492) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 972886383511928902) (lf 90117)) (node (lf 2886000675) (lf 6715425585324827770924) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1117021358502264904) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 6051252709085342334988) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 1053936877918584843) (lf 352267) (lf 352267)) (node (lf 25841543503907) (lf 837768491569725492) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933703852041) (lf 8855491124144743727206) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 108863999754260) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436088337) (lf 9328836680) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 1026920777310076982) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 134706147819630) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7453277323980437848090) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 1117021358502264843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282388631) (lf 918839882200711232) (lf 12282388631) (lf 12282388631)) (node (lf 4353854988144777773078) (lf 7231871349203642138632) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3178761) (lf 8191246171619522560036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3211601) (lf 7969930297422576746566) (lf 1204359)) (node (lf 10773348923200854310916) (lf 8412553061706957799468) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 9150621000632472748108) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780423) (lf 828755799320117260) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112709673787525) (lf 1116991671687872519) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 1026919677798449204) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 1103503963624030216) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666995246) (lf 7305604289999667413014) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1812127763) (lf 112159514869836) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 9150539923744552026166) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 7305541231908302716936) (lf 5436416017) (lf 5436416017)) (node (lf 7986798679) (lf 6493992592248802672672) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 8855247889082935050268) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9150539929242110165056) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 882806691161735176) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1071957877524906022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 7822338316140471222316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 8855464092651374805076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870067985174806694) (lf 7674728317161321299980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 102259413696519) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 981883680853770292) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633099788) (lf 1103478676466827296) (lf 43985633099788) (lf 43985633099788)) (node (lf 16040911055) (lf 7453250300183650320406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1053958870366240852) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 864793387868880954) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1071931485487005704) (lf 6107619411) (lf 6107619411)) (node (lf 17249018041) (lf 7674638256163890004000) (lf 17249018041) (lf 17249018041))) (node (node (lf 2080595991) (lf 918820090991411228) (lf 2080595991) (lf 2080595991)) (node (lf 1581243) (lf 112155958018120) (lf 1581243) (lf 1581243)) (node (lf 6376087631) (lf 8781541966586139164680) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 972878685991010346) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 1026906486007955484) (lf 581639) (lf 581639)) (node (lf 1450151) (lf 8486529189186280128556) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 1080990361923141718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320782378) (lf 1071944679626637332) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 9150620987438333214772) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 1103496269055787046) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057660081) (lf 7674755344256643710998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458889) (lf 1117012562409111563) (lf 12416458889) (lf 12416458889)) (node (lf 1098979476296319140) (lf 8486457139288823463994) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 6125039683181291503624) (lf 46734747664404) (lf 46734747664404)) (node (lf 140753999085790) (lf 7453232293481722200100) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 4362346527) (lf 9150539909450900865052) (lf 4362346527) (lf 4362346527)) (node (lf 12953526433) (lf 126450683002952) (lf 12953526433) (lf 12953526433)) (node (lf 51682952740896) (lf 101164465160204) (lf 51682952740896) (lf 51682952740896)) (node (lf 3326247) (lf 7674728336952530599984) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 972888582535184458) (lf 155659)) (node (lf 11476983971) (lf 8486313016404165951532) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 8634031101774372962380) (lf 15235375299) (lf 15235375299)) (node (lf 55531981545509) (lf 7231844329804901122060) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9150422829054728552500) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 1103458883646619656) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 909834881834975252) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 125353386082376) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 1116992771199664182) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 1103496271471706186) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 999900282681540634) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1117024658312331376) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 1026926274868215872) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 8781559996377811468324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3211615) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042021381) (lf 1026937269984608340) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911075) (lf 828759097855049740) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293049477) (lf 837769595577647158) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 1116991671688036404) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 1103473177566429196) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 7453205264187376533526) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 1080976069815566412) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 1080963973643943990) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579089) (lf 8190984947447971807240) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 7674584212968361459744) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944663597068) (lf 819740899860201500) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711688377) (lf 1116998268757917760) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 972878683709308936) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227925) (lf 7674737338654227218470) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 112159246352395) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 8043735273822407524396) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 9150621005030519259220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974503) (lf 8191246158425383026700) (lf 1974503) (lf 1974503))) (node (node (lf 385055) (lf 918836583665713163) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1080962874132316212) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 134702523777060) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856716849) (lf 7969786155846221561878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044238822162438) (lf 1117009263874179083) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550856883) (lf 954865381221662778) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 2105581) (lf 936849888300892192) (lf 2105581) (lf 2105581))) (node (node (lf 10805829783) (lf 1026906483658915868) (lf 10805829783) (lf 10805829783)) (node (lf 1532087) (lf 1053954470104891464) (lf 1532087) (lf 1532087)) (node (lf 52232909938719) (lf 8781559980984648679432) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211553) (lf 7674728333653995716650) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 8855491092258906521644) (lf 12416589989) (lf 12416589989)) (node (lf 126457193447558) (lf 8486529214475047567450) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307900334283) (lf 101166210138132) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695903) (lf 1053947874981527616) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 837769591081353270) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 134702523875376) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 6051252716781923729434) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101165808402568) (lf 1080989262411497483) (lf 101165808402568) (lf 101165808402568)) (node (lf 1499191) (lf 1026922976333447226) (lf 1499191) (lf 1499191)) (node (lf 134154915848402) (lf 7231844327605877866504) (lf 134154915848402) (lf 134154915848402)) (node (lf 17249018097) (lf 7231916400593078714404) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 8412697168098940895260) (lf 4362346513) (lf 4362346513)) (node (lf 141300197695649) (lf 1026940568519524424) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 936825693675880460) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 8191246178216592326704) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 999913478834339920) (lf 548883)) (node (lf 15235113123) (lf 819749695013699628) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 1053954470104973388) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778552356) (lf 828752500785184780) (lf 6778552356) (lf 6778552356))) (node (node (lf 42333143932933) (lf 918833285130780683) (lf 42333143932933) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 8412580087702768582708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103473177297993736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855504637150434525356) (lf 999907975236206612) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940553) (lf 131950455947336) (lf 14026940553) (lf 14026940553)) (node (lf 11216124835161333678096) (lf 8486421108292781178934) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712209) (lf 1103512765085892696) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7453376403172240179226) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 8633850931400998748188) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 8412634137495366893632) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 7453250292487068925960) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 7231916401692590342182) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 954857684640268332) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904068) (lf 1117009263874195540) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911047) (lf 882806691430170636) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 954863185889493046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913990596238000266) (lf 9150503893848021368884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 134700912082964) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 7674584207470803320854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465171) (lf 1117004867103031372) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 9150566945342316298294) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118928) (lf 747672307484491784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577781943) (lf 7453232291282698944544) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738704538) (lf 8412553052910864777244) (lf 10738704538) (lf 10738704538)) (node (lf 3959832618) (lf 8486529200181396406336) (lf 3959832618) (lf 3959832618)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 8191291208715307974694) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 11074117765) (lf 11074117765)) (node (lf 12282290339) (lf 8855392013067104190508) (lf 12282290339) (lf 12282290339)) (node (lf 56629748359235) (lf 1026940568519524438) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040037) (lf 882787994900283412) (lf 2040037) (lf 2040037))) (node (node (lf 1187979) (lf 1080966174479351866) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 8634058110177997701172) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1103496268921569316) (lf 130305886871693) (lf 130305886871693)) (node (lf 7583957040) (lf 999900282413105174) (lf 7583957040) (lf 7583957040))) (node (node (lf 12282224791) (lf 126450683002891) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 1035930175722291258) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 8191029983444245594120) (lf 14698569875) (lf 14698569875)) (node (lf 2105591) (lf 7674737335355692335136) (lf 2105591) (lf 2105591))) (node (node (lf 1302683) (lf 1116978477548503068) (lf 1302683) (lf 1302683)) (node (lf 1499295) (lf 981901273039798344) (lf 1499295) (lf 1499295)) (node (lf 122610177917086) (lf 8191327221019652587528) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195173) (lf 8191264189316566958122) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 94562832187399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515685) (lf 7527091336166825705524) (lf 1515685) (lf 1515685)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 936839987327189012) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 1116998268757737483) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 7822284278442500816950) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1103496269726875696) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7305649328194964455450) (lf 974899) (lf 974899))) (node (node (lf 118759605141640) (lf 1117018061242564708) (lf 118759605141640) (lf 118759605141640)) (node (lf 64874877435926) (lf 8634058113476532584506) (lf 64874877435926) (lf 64874877435926)) (node (lf 52232775721031) (lf 7969714090555602108424) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 8634103132980131954716) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 1117012562409111624) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 7305586270103599759372) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 8781560002974881234992) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 7969885260326791331908) (lf 1138821)) (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 9150566957436944203852) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 7231871351402665394188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000833945388945089052676) (lf 1026919677798285323) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 918833285130944564) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 1103490769484300296) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929839) (lf 999910174259494932) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7674638256168252833928) (lf 136347495497739) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 8412670160794827784246) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 6124949611188743929864) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 8191264180520473935898) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 7822230220953321111580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 8412670166292385923136) (lf 12953526453) (lf 12953526453)) (node (lf 16711885013) (lf 7305703361494888349704) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 1035922479140896812) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 8855419056655101018196) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526567) (lf 972878683977744396) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046286980775231620) (lf 1116992772206690358) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 7453232285785140805654) (lf 16040943847) (lf 16040943847))) (node (node (lf 46732801122309) (lf 1026937272333533268) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 9150620988537844842550) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 891787497707831304) (lf 5839167571) (lf 5839167571)) (node (lf 8121139288) (lf 7453250305681208459296) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302559) (lf 864776895194464284) (lf 1302559) (lf 1302559)) (node (lf 12550824091) (lf 9150620994035402981440) (lf 12550824091) (lf 12550824091)) (node (lf 120410617757850) (lf 7453376393276635529224) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293463) (lf 882806693443436586) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 918820095219302428) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1053936877918928940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151012419) (lf 1053967664244621398) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076801099) (lf 891797393312530452) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 105557948628999) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 8634103146174271488052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027697860) (lf 1103478676869480486) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419363537) (lf 7453376400973216923670) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563942551) (lf 136348502523990) (lf 14563942551) (lf 14563942551)) (node (lf 3557179428) (lf 8412634134196832010298) (lf 3557179428) (lf 3557179428)) (node (lf 46734814781461) (lf 7453178234893030866952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577847519) (lf 8191264183819008819232) (lf 16577847519) (lf 16577847519))) (node (node (lf 1826975) (lf 8412670146501176623132) (lf 1826975) (lf 1826975)) (node (lf 532512) (lf 1080980466318344264) (lf 532512) (lf 532512)) (node (lf 5973352481) (lf 738667307118788620) (lf 5973352481) (lf 5973352481)) (node (lf 3211559) (lf 909828291610361904) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187977) (lf 918828891312324652) (lf 1187977) (lf 1187977)) (node (lf 1450121) (lf 8412535051706494795828) (lf 1450121) (lf 1450121)) (node (lf 48933166964745) (lf 9150621013826612281444) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062978719843958954) (lf 891809487940616212) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731785) (lf 116557292929096) (lf 2214731785) (lf 2214731785)) (node (lf 1433767) (lf 918834384642572342) (lf 1433767) (lf 1433767)) (node (lf 7449862223) (lf 134703463465030) (lf 7449862223) (lf 7449862223)) (node (lf 64877763379250) (lf 7453232287984164061210) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639127) (lf 9150611983537613340730) (lf 12416639127) (lf 12416639127)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 7453367401470543560740) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1117018059967332424) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 999907981276201030) (lf 155653)) (node (lf 11476967587) (lf 810742495758942252) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1117024657037197384) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 6125039685380314759180) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 1080958476085461003) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 7822257255745224917044) (lf 32438747504683) (lf 32438747504683)) (node (lf 396360752573235268) (lf 9150639029324633423974) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 15906726061) (lf 111063023042580) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 119855827861576) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446959) (lf 1035927976699035702) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893198023) (lf 1103490773510832196) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 891813891624452122) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 1117021359777448042) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282290327) (lf 954868679756546112) (lf 12282290327) (lf 12282290327)) (node (lf 1777753) (lf 7305658325498614562824) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 7674755351953225105444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8191327255104513048646) (lf 1335431)) (node (lf 11611185315) (lf 9150422824656682041388) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 9150639015030982262860) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 7305676342096147333132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 1116991672695062580) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 1035926877187407924) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314784459) (lf 1103512759717183496) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 7453178242589612261398) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 1026932871938015243) (lf 5570224147) (lf 5570224147)) (node (lf 132504104607917) (lf 1026920777310191670) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965201) (lf 7453115184498247565320) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 7231862355198526914592) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 9150395794262824747036) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 981890277923536960) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083914) (lf 891813890416492552) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326223) (lf 7305793449980110340134) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 85771235328007) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8412634126500250615852) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 9150611997831264501844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175128805) (lf 7453376395475658784780) (lf 16175128805) (lf 16175128805))) (node (node (lf 253963) (lf 102263641669690) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 1026919677798563892) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336164282380) (lf 1103489671583268896) (lf 42336164282380) (lf 42336164282380)) (node (lf 16040911023) (lf 7305703369191469744150) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 1080980467862077524) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550840499) (lf 8633941019886220738618) (lf 12550840499) (lf 12550840499)) (node (lf 5839151171) (lf 5903633718300100444168) (lf 5839151171) (lf 5839151171)) (node (lf 16711884985) (lf 882806692772347936) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375596059) (lf 954848888547246108) (lf 6375596059) (lf 6375596059)) (node (lf 1581239) (lf 981896874993221704) (lf 1581239) (lf 1581239)) (node (lf 6376087583) (lf 7674755336560062316552) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 999900283755282474) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 1053928083772227612) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 1117019159478976598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830449360938) (lf 891802890870751252) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1433735) (lf 981890281211904064) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8855491096656953032756) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 1103500667102363686) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248952529) (lf 7969930271034297679894) (lf 17248952529) (lf 17248952529))) (node (node (lf 14563942537) (lf 1117012563684425818) (lf 14563942537) (lf 14563942537)) (node (lf 134152768102578) (lf 8634031091878768312378) (lf 134152768102578) (lf 134152768102578)) (node (lf 48384216432660) (lf 6272613635771236352008) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105593) (lf 828755800930730020) (lf 2105593) (lf 2105593))) (node (node (lf 35736342732817) (lf 1026906483659030556) (lf 35736342732817) (lf 35736342732817)) (node (lf 17248559289) (lf 128649974693960) (lf 17248559289) (lf 17248559289)) (node (lf 5906235424) (lf 882782497342128140) (lf 5906235424) (lf 5906235424)) (node (lf 3162411) (lf 7453376415266868084784) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3227975) (lf 999910180299456586) (lf 286731)) (node (lf 12013854883) (lf 8633886968994110799916) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8855392030659290234956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778798148) (lf 7305631306099873546252) (lf 6778798148) (lf 6778798148))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 864790089333997620) (lf 58827831894059) (lf 58827831894059)) (node (lf 50032947060803) (lf 1103464381204840456) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 909835981346619412) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 125351037042699) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446929) (lf 7822338321638029361206) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 1103500669518282826) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 774704902646890524) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 1053947873035092032) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 8191102041038283653128) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 828755801064947750) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3244383) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 8633941012189639344172) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 1035944469373567060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 7231916387398939181068) (lf 15504007367) (lf 15504007367))) (node (node (lf 112710479093893) (lf 100060390408199) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 8412634130898297126964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 134702523580428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090855) (lf 7674566193072293806102) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013756563) (lf 1080976068271767563) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 1116992771199778870) (lf 16174686353) (lf 16174686353)) (node (lf 131955422773452) (lf 8781280757807751200776) (lf 131955422773452) (lf 131955422773452)) (node (lf 16712130743) (lf 6494001599448057430048) (lf 16712130743) (lf 16712130743))) (node (node (lf 17594132365324) (lf 8412535038512355262492) (lf 17594132365324) (lf 17594132365324)) (node (lf 2039993) (lf 8412697187890150195264) (lf 2039993) (lf 2039993)) (node (lf 122610245066955) (lf 999900281473581064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 7969885243834116915238) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 9060401163) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8412670155297269645356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026937276964839556) (lf 8855491114249139077204) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2040039) (lf 7969903243938975268876) (lf 2040039) (lf 2040039))) (node (node (lf 647199) (lf 1026922976333217803) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1116991671688151092) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584202832) (lf 891813891356016662) (lf 7584202832) (lf 7584202832))) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388643) (lf 102260353335354) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 7453160220494521352200) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7305793446681575456800) (lf 2007277) (lf 2007277))) (node (node (lf 1319071) (lf 1035913683047874588) (lf 1319071) (lf 1319071)) (node (lf 1532079) (lf 1080976068271767624) (lf 1532079) (lf 1532079)) (node (lf 12913148743045081579550) (lf 7969930263337716285448) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244321) (lf 7453376411968333201450) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 810742494416699403) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 9150638997438796218412) (lf 11879620745) (lf 11879620745)) (node (lf 126457663250566) (lf 8855464095949909688410) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411962059) (lf 882796790993436692) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 9150422830154240180278) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103489672657010736) (lf 6376005711) (lf 6376005711)) (node (lf 9445818464107209818288) (lf 828750302701420570) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 118757994446984) (lf 1117018059967332359) (lf 118757994446984) (lf 118757994446984)) (node (lf 30239992635415) (lf 1053944574500323386) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154714497220) (lf 7305631303900850290696) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 7305703376888051138596) (lf 17249018049) (lf 17249018049))) (node (node (lf 10625612834976808796176) (lf 8634058096983858167836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 1035947767908483144) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806339) (lf 972854491231715340) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 7674755358550294872112) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 1071971072872398928) (lf 548899)) (node (lf 8338730055520019054755) (lf 7527091331768779194412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 1080976068271849548) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789637) (lf 7453223273088327909388) (lf 15369789637) (lf 15369789637))) (node (node (lf 42334217674757) (lf 918833289358835764) (lf 42334217674757) (lf 42334217674757)) (node (lf 90068884532267570048622602) (lf 8486367063997741006900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1103478674856214536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1071965570347876372) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 131950724382792) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 8855355989767643299894) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 630578715964833800) (lf 5436465225) (lf 5436465225)) (node (lf 2007269) (lf 7674737332057157451802) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 8855211860285916020764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515703) (lf 9150503900445091135552) (lf 1515703) (lf 1515703)) (node (lf 8120901717) (lf 7674611221371986198536) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 7453277330577507614758) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 94563771940908) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 8412697198885266473044) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 891813890684928012) (lf 16040911015) (lf 16040911015))) (node (node (lf 7526974222789667537028) (lf 100064618528822) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633913991695749628042) (lf 954862082821095476) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 134701985955860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 7969732112650693017622) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801122323) (lf 116557292945492) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 8486529194683838267446) (lf 3691421747) (lf 3691421747)) (node (lf 131955422773392) (lf 792708304429285384) (lf 131955422773392) (lf 131955422773392)) (node (lf 2039929) (lf 7674593220167616217120) (lf 2039929) (lf 2039929))) (node (node (lf 87971467575436) (lf 8633913981795782049820) (lf 87971467575436) (lf 87971467575436)) (node (lf 3959832602) (lf 8634103152771341254720) (lf 3959832602) (lf 3959832602)) (node (lf 122060489244874) (lf 7674728314962298044424) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211543) (lf 828759099868315690) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 819740903416971292) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 9150539918246993887276) (lf 15503515811) (lf 15503515811)) (node (lf 47834058006599) (lf 1080983764853276758) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040049) (lf 909809593067159572) (lf 2040049) (lf 2040049))) (node (node (lf 1187975) (lf 1116994970222804999) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 8855419039062914973748) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1103500666968145956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194349) (lf 7305793441184017317910) (lf 16175194349) (lf 16175194349))) (node (node (lf 819742003734659206) (lf 128652189450326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 6863008549520194945170) (lf 1053944574500208698) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981901281160872082) (lf 5903651732698609958920) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17248936159) (lf 7969885240535582031904) (lf 17248936159) (lf 17248936159))) (node (node (lf 14966579355) (lf 8486421093999130017820) (lf 14966579355) (lf 14966579355)) (node (lf 864793395251757214) (lf 1026937269984591944) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6376071249) (lf 675616911396077580) (lf 6376071249) (lf 6376071249)) (node (lf 3227941) (lf 8781559999676346351658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188989884648439812) (lf 94567060275244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1351817) (lf 7822239241346715402292) (lf 1351817) (lf 1351817)) (node (lf 40136939708425) (lf 9150666044325327929434) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 1071947978161569812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214731789) (lf 112159246352456) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 864791189785149494) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1103500667773452336) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7453223280784909303834) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1053968763756265483) (lf 1269787) (lf 1269787)) (node (lf 12416639155) (lf 9150566947541339553850) (lf 12416639155) (lf 12416639155)) (node (lf 52232775720983) (lf 8191075019440519381000) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 909828290805055524) (lf 3195139) (lf 3195139))) (node (node (lf 12953329821) (lf 8855464061865049227292) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 1035953265466703944) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 7453160222693544607756) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 8781623053369664536624) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8191246189211708604484) (lf 1204357)) (node (lf 55528894341157) (lf 8633895976193365557292) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8634103159368411021388) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 7305658327697637818380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017446539126980612) (lf 1035926879402246196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129204361732267) (lf 954862082686779444) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 1103492968507588616) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 1071967769371164692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1204243) (lf 136348770959432) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8486457137089800208438) (lf 12953460909) (lf 12953460909)) (node (lf 7583965261) (lf 6493884492663606050824) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 8781559990880253329434) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 8412526031313100505116) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8486457142587358347328) (lf 12953526453) (lf 12953526453)) (node (lf 16644776148) (lf 7453277314084833198088) (lf 16644776148) (lf 16644776148)) (node (lf 3211535) (lf 936849888703545382) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1053936877918814252) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 999900281742016524) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 1116992771199516683) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1103489670912180246) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 7674593214670058078230) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 1026937272601968724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 8855491097756464660534) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 909801896485748744) (lf 6107603027) (lf 6107603027)) (node (lf 991320) (lf 828759099197227040) (lf 991320) (lf 991320))) (node (node (lf 2214846491) (lf 8412580074508629049372) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 9150639008433912496192) (lf 12550758555) (lf 12550758555)) (node (lf 999919527894007962) (lf 7674737322161552801800) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 891813892698193962) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 954848892238331932) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 1080958476085805100) (lf 11879637157) (lf 11879637157)) (node (lf 56630687883331) (lf 1080989262411497558) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 909811792090447892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 105562176553024) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 8855464075059188760628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 936861435992506508) (lf 134702523793446) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507191877809) (lf 7674737329858134196246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416376969) (lf 136348770959446) (lf 12416376969) (lf 12416376969)) (node (lf 3557179412) (lf 9150503897146556252218) (lf 3557179412) (lf 3557179412)) (node (lf 48933972254741) (lf 7674539163777948139528) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023663) (lf 8781559994178788212768) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 8486457122796149047324) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 1117009263874179144) (lf 4362469408) (lf 4362469408)) (node (lf 6308954192) (lf 747674506507747340) (lf 6308954192) (lf 6308954192)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 94567328825388) (lf 1138699) (lf 1138699)) (node (lf 1515657) (lf 8486322028001467220020) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 8855491123045232099428) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 909823886718533652) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473609) (lf 116553870278667) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 954863182198407222) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 134703731900490) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 828755800259641370) (lf 2023669) (lf 2023669))) (node (node (lf 50031738707987) (lf 1117019160754192486) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 9150620990736868098106) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 7453223270889304653832) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 7453376408669798318116) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1053968763756265544) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1071964475802632260) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 1071965575314260038) (lf 286725)) (node (lf 12013838499) (lf 7822230229749414133804) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 954875276960628812) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 6493974566855176880140) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 1080958477897957420) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 8412553066105004310580) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 9150666050922397696102) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 114361557975060) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 119856096297032) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605713) (lf 1053942375476953142) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 1103500669115629636) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 909828290133966874) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1117024658043895920) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577388695) (lf 105558888218688) (lf 16577388695) (lf 16577388695)) (node (lf 5973401685) (lf 7453232278088559411208) (lf 5973401685) (lf 5973401685)) (node (lf 3227913) (lf 7969903257133114802212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293521) (lf 8781623065464292442182) (lf 1597575)) (node (lf 12148056227) (lf 864785691287486508) (lf 12148056227) (lf 12148056227)) (node (lf 46734412128261) (lf 9150666036628746534988) (lf 46734412128261) (lf 46734412128261)) (node (lf 65427854647335) (lf 7453250294686092181516) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112710479126669) (lf 1116991671687872523) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 1053941275965325364) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509461699) (lf 134699569807372) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143666798638) (lf 828750302432985110) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 1035940071326973963) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 1035927976699150390) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 7674476113383164837896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 7305649331493499338784) (lf 7986667575) (lf 7986667575))) (node (node (lf 17594132414484) (lf 819740898920677404) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581241) (lf 1026926274868330560) (lf 1581241) (lf 1581241)) (node (lf 51683154083866) (lf 909828288926007304) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178773) (lf 7674728331454972461094) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 105562176487435) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 9150503889449974857772) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 8634112170965712289876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 7674737324360576057356) (lf 1892581) (lf 1892581))) (node (node (lf 385035) (lf 102259413696523) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 1035926877187522612) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633050636) (lf 1103473179177041956) (lf 43985633050636) (lf 43985633050636)) (node (lf 8855513644349823500462) (lf 7453277321781414592534) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256632915856606773254) (lf 1117009263874179079) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 9150449853951027707962) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 828744803935240200) (lf 5839151123) (lf 5839151123)) (node (lf 9445854497302812229816) (lf 891813892027105312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375596055) (lf 85767678918684) (lf 6375596055) (lf 6375596055)) (node (lf 1581231) (lf 1026932871938015304) (lf 1581231) (lf 1581231)) (node (lf 6376054863) (lf 7969903241739952013320) (lf 6376054863) (lf 6376054863)) (node (lf 3326235) (lf 1071957877793341482) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 8634112148975479734316) (lf 1515687) (lf 1515687)) (node (lf 113263053914246) (lf 1117021358502264918) (lf 113263053914246) (lf 113263053914246)) (node (lf 495454789460115498) (lf 909817289648668692) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 1695879) (lf 1026926277217255488) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 9150639001836842729524) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1103512761730449446) (lf 1695823) (lf 1695823)) (node (lf 17248952497) (lf 8191291199919214952470) (lf 17248952497) (lf 17248952497))) (node (node (lf 14564139169) (lf 1035953265466703883) (lf 14564139169) (lf 14564139169)) (node (lf 134152566751396) (lf 8855392020763685584954) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311307530437) (lf 6493974564656153624584) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105585) (lf 7305676355290286866468) (lf 2105585) (lf 2105585))) (node (node (lf 2214830097) (lf 1053928081825906716) (lf 2214830097) (lf 2214830097)) (node (lf 12953460897) (lf 131948912230472) (lf 12953460897) (lf 12953460897)) (node (lf 1859683) (lf 891789696731086860) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7674737344151785357360) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 1071967774337515594) (lf 548875)) (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 6778798116) (lf 7453205258689818394636) (lf 6778798116) (lf 6778798116))) (node (node (lf 1155085) (lf 98965106786356) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 7822284277342989189172) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 1103469878763061256) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 936857579513495572) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 126452897726536) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 918834385313693750) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 1103503968053215306) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7453367395972985421850) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 8412490002516081475612) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 1116998268757803072) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 8781397851398063046664) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 7453250308979743342630) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 9150449846254446313516) (lf 12148121765) (lf 12148121765)) (node (lf 97926681079912863791333380) (lf 1053958868151484500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 7305703363693911605260) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552835717) (lf 100060390408203) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8486421107193269551156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 1103490769752735756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 7305649325995941199894) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 1080976070084001868) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 8412697182392592056374) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912791199888) (lf 675614712372822024) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023655) (lf 828753601639006240) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 8633895967397272535068) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 8855419045659984740416) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 8191246172719034187814) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074084997) (lf 131950455947275) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 8486457131592242069548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 9150639019429028773972) (lf 1630279) (lf 1630279)) (node (lf 16712081637) (lf 8191291194421656813580) (lf 16712081637) (lf 16712081637))) (node (node (lf 647215) (lf 1026922978950807610) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 8412697181293080428596) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 1103490771363348516) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584202800) (lf 909828289865531414) (lf 7584202800) (lf 7584202800))) (node (node (lf 10671546515) (lf 119855827861590) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 981886979388538938) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 7674521149379438624776) (lf 14295916691) (lf 14295916691)) (node (lf 17181868268) (lf 7674728328156437577760) (lf 17181868268) (lf 17181868268))) (node (node (lf 14966595743) (lf 1053928081825792028) (lf 14966595743) (lf 14966595743)) (node (lf 1532063) (lf 1117004865827602504) (lf 1532063) (lf 1532063)) (node (lf 14967070927) (lf 8191291192222633558024) (lf 14967070927) (lf 14967070927)) (node (lf 3277089) (lf 7674737340853250474026) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188959098322862084) (lf 837764098019508268) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450149) (lf 9150666019036560490540) (lf 1450149) (lf 1450149)) (node (lf 1035941177349128326) (lf 9150612001129799385178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 891803990382395412) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 1080969472745799744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 864791188845625398) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1103490772168654896) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7305631313796454940698) (lf 974947) (lf 974947))) (node (node (lf 118759605141654) (lf 1117018060974129252) (lf 118759605141654) (lf 118759605141654)) (node (lf 65424633159703) (lf 1080966172667199546) (lf 65424633159703) (lf 65424633159703)) (node (lf 134154915848388) (lf 7453205256490795139080) (lf 134154915848388) (lf 134154915848388)) (node (lf 17248952513) (lf 7453277329477995986980) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805829789) (lf 9150566931048665137180) (lf 10805829789) (lf 10805829789)) (node (lf 1153027619828400288) (lf 1053962166686400584) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7181492323) (lf 999876089398591500) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7969903263730184568880) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 1071975470918910040) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 1117004865827684428) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676933) (lf 7674584201973245181964) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 954862086109429812) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 8633941016587685855284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 134702523547656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929895) (lf 936859778536783892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027071633) (lf 136347495497735) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 9150503894947532996662) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965263) (lf 5682227753418909384712) (lf 7583965263) (lf 7583965263)) (node (lf 2007253) (lf 8191246166121964421146) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622839) (lf 954868679890862144) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 828759097586614280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 981879282807144492) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 8486484175180238897236) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781959) (lf 909828289194442764) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 100064886964278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 134703730999316) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 828753600967917590) (lf 16175194319) (lf 16175194319))) (node (node (lf 29139004465157) (lf 116557561380948) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 8855464076158700388406) (lf 3959857203) (lf 3959857203)) (node (lf 131955422757008) (lf 101164196724744) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121139288) (lf 828755800662294560) (lf 8121139288) (lf 8121139288))) (node (node (lf 10537353356) (lf 8855274910680699322396) (lf 10537353356) (lf 10537353356)) (node (lf 32438948806682) (lf 8855464081656258527296) (lf 32438948806682) (lf 32438948806682)) (node (lf 122060489244826) (lf 7969876220142187741192) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 864776899690758172) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1026915279752052780) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 1117012562409111638) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355549855972) (lf 936831191234035732) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302673) (lf 1116994970222805003) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 9150566944242804670516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 1103503965503078436) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194321) (lf 7674728322658879438870) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805764233) (lf 131950455947350) (lf 10805764233) (lf 10805764233)) (node (lf 1482805) (lf 1080966172667084858) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 828747002958528520) (lf 1744981) (lf 1744981)) (node (lf 2105583) (lf 8191246169420499304480) (lf 2105583) (lf 2105583))) (node (node (lf 1302679) (lf 9150503880653881835548) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 1035944469373550664) (lf 1581121) (lf 1581121)) (node (lf 6376071201) (lf 693631310173995020) (lf 6376071201) (lf 6376071201)) (node (lf 3309861) (lf 882806693846089776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885118226438) (lf 94562832187403) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589961) (lf 819754093999734836) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 8634112179761805312100) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 909820588183601172) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288473613) (lf 112159514787912) (lf 3288473613) (lf 3288473613)) (node (lf 1433771) (lf 8412580088802280210486) (lf 1433771) (lf 1433771)) (node (lf 6375989319) (lf 1103512762401538096) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 828753601236353050) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 1080990361923141643) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957911) (lf 8486529196882861523002) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 8781370829800298774536) (lf 65426915254343) (lf 65426915254343)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 9150611967044938924060) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 1053967664244621384) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 7674521151578461880332) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 891820490707484740) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 7969930296323065118788) (lf 1335429)) (node (lf 55528894275589) (lf 9150404810258172526636) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 8855464088253328293964) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7453232280287582666764) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 1053941275965161483) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431523) (lf 98961818452020) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 1103496267042521096) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897071) (lf 972891874627551252) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 954875280517398604) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8634031089679745056822) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418129) (lf 828739306377019400) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 6125057710773940551712) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 8634031095177303195712) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1080958476085690412) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 1071957875780075532) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 1116992772475125814) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8855392017465150701620) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103490770423824406) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 7969741119849947774998) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046450943836164) (lf 1035944469373550603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405347) (lf 9150639002936354357302) (lf 3691405347) (lf 3691405347)) (node (lf 5704933443) (lf 936823494652624904) (lf 5704933443) (lf 5704933443)) (node (lf 16712130777) (lf 7305703374689027883040) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214846487) (lf 8486367050803601473564) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 9150666030031676768320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 909828291207708714) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 85770967367708) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 1116987273641639980) (lf 12416508069) (lf 12416508069)) (node (lf 56630687948871) (lf 1117018059967332438) (lf 56630687948871) (lf 56630687948871)) (node (lf 60480320979018) (lf 101165807435796) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433739) (lf 918839882200645643) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 9150611980239078457396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 1103489671985922086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177937) (lf 7969885235038023893014) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563860617) (lf 1080983766665396314) (lf 14563860617) (lf 14563860617)) (node (lf 29140413874196) (lf 954865381355978810) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547396) (lf 7969687068957837836296) (lf 48384216547396) (lf 48384216547396)) (node (lf 2023647) (lf 828753601907441700) (lf 2023647) (lf 2023647))) (node (node (lf 35736342749213) (lf 8634031075386093895708) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362469408) (lf 119852807929928) (lf 4362469408) (lf 4362469408)) (node (lf 6308954144) (lf 765688905285664780) (lf 6308954144) (lf 6308954144)) (node (lf 3260711) (lf 999900284157935664) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 828759099600830600) (lf 8633895980591412068404) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 9150639028225121796196) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 936845484885409812) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 116557561364552) (lf 5435957257) (lf 5435957257)) (node (lf 1958063) (lf 100061330079798) (lf 1958063) (lf 1958063)) (node (lf 14027448519) (lf 134704134553680) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7453250302382673575962) (lf 2007267) (lf 2007267))) (node (node (lf 85231410240267290920763402) (lf 1080992560946429963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802102669463) (lf 9150639005135377612858) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7674737337554715590692) (lf 3293443) (lf 3293443))) (node (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1117019159478976584) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 909835988728627270) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c15642af81160aba158c08b05614136045904c8567022c159456b8e2e15aa0aac06702a902d604380b48167021c05940b9810e02e230ec7150c3915be38b856e8ad31c5c2b4456d8e2e15b21b2c71906c90da638c836886c71c641b147478e261d1a822c0892089065e0448196832b02240ca446b80d611aa236c06b08d941de38c9076a0e3100c838503780d240da3f2c2ff223d1f663f282928f7f04040de820301020b940308121033e00ec887878310821dc43df87d9002e46340c090ff219a17c42a483b123231c9437d51318d1a1d3a037d13100dd1e1e3f4883f0f0e461a8c7cd3d034634928c6c0810242067c0bf518b8c0600d28c4c4d50a61461e07e910ea30b170c80651838d22136a8c0c27d1f3545e604091789ec709cc7b1517f80ba01ba8bec3f108b6187c273917b9fca11be035846ea2f3060c3e28296a2531a1416d47c5a2521f1240fc7fb103d45de42087bea2eb01fc07b82bf008602628b9c11f028d45c604481d522cd45be19b86faa09f022c827516d8b461bea3d0c50b0c85093e030824e81a31e84068516b823213fc07751698a761bea8b3c11922cb14040775163a20602728b0c31901dd457e09e87ad90721eb28aec47922b71b2c29351598fbe1e0a8abc7c1101545562f78660a1db43b4068515385d243328a8c1192299453e40588179086205a8a6c08b05de03ba258c08d0961452e19380eea1df03448778148896b023425a51498e4e1bea8a3c0390139451688887e8a287017423c8462a283208429347a58a5603ba3cdc7a501a101ce068879b10821e0c039513f80ba052289ec3b10df543463cd80d08af715ec37d47e1a1a2093a3cbc7970fc144de02e9136a27744443fa513981f601de02e8076a26f00f403750f980ba439286ec05d21f220bc3f0824d0022001c86e50f980ba1e2c3dd90f8a1db43b412851358f6e1f0a3bdc01701a21dec3ba47ed905e1fb2404c08b101144ce0768534900320fc40048138ff6204a881d10301a11e763ce80d0a263444c0f6512f80ba03cc04c8071225b44443c9512b8a8617042d3429181060a42894c8390fd5449e41487fb0f3144963f68797905e1e5a886c08702160b4488647a38f460342842c33706b91f963f29085061d448e19b83b68f531ea44218784a2430cdc1da511f8a0603ba874c10721d1447619b835aa23721043f2511983b603ba88bc3d70625445604180d121da43323eec83f0fb9444e3e69111907e1e1a887c061221d43d613982d88fcf1f9c87a8310a21f00ec037479190861e42864d0c90621443602980b2a217020c030820321fe0a4c3ed910990861f9a876d0ed0fb9441e03090fea20b06f40d080d10136440e3cd88410f1d440607b82bf062143a6043804d01651e0602681b68ee71f643f087730f021e0c40890e88f3f1e7c06850e9a1d201ca406c83f101943fe101824ea1fb0fdc2bf8464a1f7048c87550f980de00140a350f78f2243d642187f2a1e70234878c4fd01dd43ae87580d08f6f20fc3db50ef8f6e43b641f879ea1d71e8483d81468fef1e043fb50e98012118a3d9c8410f651dde02f8776a1cf017c01e80fb21cb01bc863c0d1218e1e0a871c8390f89436686c87d8a1c3070c0a350df90821f623e0c8430f81202610282b48fbf2104404477b90861e720ccc08903311dde09180d10f3a1e7c3bb877b0f821edc0c085c102911ee63dc88390fbd43760a3806f21b71ecc86cc8410f051f2e0f6813d0f96435e42187a8a19f022c867506f811a41ba86ac7810fc1434e2f5865ea1a31f8406887810f45433e17b82b0833702240cd50cd840609320cdc1270335432e18790c981a21fc4863c8410f3543162c28736a187144c26d50c18112066a107c71d0e710836106820f0e2142fe29085dca17b07dc19483eea177029c27250b98e3a1cda857c719215d42de18083d88e77163c39d50b5822e07e2859c53b0ac142c639184590b0142be1a1836487271cb4389876d07261d1a856d073006942ae3898345074a0d92854c1f30365429e2a185a6a14b07a41ed50a38742428638b834506c9409e2c68459204d427e3b6871307521d1a84ec52b0dd90c6e197831b01dd426e01780310c0d426617b82aca12f0bd415750958d1a10ec26d45378d06129426d452d8a5a036c29b50938b12424629d855ea11f00740188444a11b0f04045820505ee0aba82ec40320b9422e0468505080612d2844c71907360d8a843c7d9210b21043f8508381ae420606d85d2a0ff1da43a7446780d6119a000c009000a000427584770af211840a4907d901e41ee41c87b8a0f318b431b8710a0ef0d141b1507581c2039c01a5073840e0824388507180d61414233506f8a0e12d2836c50f01dd41ae2809069839e174a833c0d501c607e2832c7130e521d1a831c5010a69418607481f8a0bf1ca43978656a0bb023428284aca0af02341fe9056a0b713fc234c06b07f611a282cc4ff0a69415e26484fd0959415627f8466a0a71c043a75051891e1692827c2f90561413610582aca0971a443a75049891e16aa823c12f036541160978196a087163c2ca8c30a0831c8439d503f8a9a153c01a503d8e761bcc1ad503b86121b4a81cc33d076540de10582f504b540d62e090338a861692818c58f0b322e1a817c58f0b322bfa816cbab0b1a2e3a815c3090581) (ReplayFast.packedGroup 6 0x47428dac7f307a939363d6877c904334f40cf8121235a46d23ecc20300c20b8c04184ef0d961e8c41087ed096e0a4c3c3c2b7016d0c2e70f820301060c2c07e87871c9a1f628e9d17f007238da8e8c20321be446c8e7c24d052e47361b591c9875e0f52726c7870616387c8e480fd04060184171808302b2059c8e082bb1bd237d472681210076461c0e1878310661ecc86f877109ce052488383f10af2472e30f846f1c89470610182e310760a4c30f87e9222247028e4c20305c638dc74282bb230e451414951c78b3e06740c047878f0e0c2c7a4919704e63ca28e2c3af238705fc3e282969d3b0ebc0bf478786161e1c70f4e9ba22201c23c3ce9b0f0e014c8cb81091d39467607e848323393a7610182e31d0a04848c3803b0f061e1488d90d705260a5c15b80b3033a371a74dc78700a6042407e820305c60f8c0ac81671d361f6c86a91090f160a4c8c380771d160adc74c8483016e135474b4e9ba32e04240e680fd040601841718083049a441c1b5861f23821e0c3c2911b21ae0a4c14b82b7075e02cc1ea819d05fe3a6c090803b1b8d3a6e8bb8e551d3a070c0918833030213bc27d859f1d2e41ac74d51c181fa461c03b8e8b1d32120c23d8e9720b63a323c3d1971eea465c08480fd04060184171808302b246e43c38e671d62067415b8121230e00ec0e180b30f061dc4419802100aa437c2738f7b220e0fcc8dfc61f08de3df2745c0fd230e45fc01f8e8aa373080c17187870572399c090918700761e0c3c2911b21ae46ae14b8dc7a23a04f23c3c0fd04060b8c8ca82930f0e399a3f9c2ff0ec50c2e3f980f70616383c6e38d24a31b0fcc2314dc781ee058c71b430b8fe646ac08280f11c3e0c2c64e8dc52372014c8c682b7060e02dc26b84d50e9e369c1f48db31a7a059c6e3856f0aba2e7c8dec7570cf1463670f830b020a371405f820305c620ec149861f0fd21edc8c68da6a3771a9c6e5518d9a7a04840ac81671a9a371c0a485750af237246dd850120d6463423751b9840601846be82b9107634f41718d7d05720a4c3f487b70c3e04146e280bf010604840238da70ef20fc40ac8d4d029211746dd900d89fe11ba668c3af0db703b41ea430b809a0414078900d056e0ae4183830b016e1b6c13891ae8db7399c6688f8502ca135c26a8f870e9e3dec2b783e90aba2e845cf86db0cf1403670f827504060b8c14987e90f6e20ec30f8105017e0184041815702ca058c7428ecf20123dd48058121008e05242ba85790ef240347ff83f10a0211ba8dbc68505b11f6670782bb0fb11fce3f991aba35635ba3f3c2e30fce0a4a8d6c20305c60ae441d91ad052546ae13e8f488fe7387c8d58da71a7a1fcc15c91b584e635f2410c83301a2208483d85270b1a05228d9c6830e9d1fce090820300c20b8c041883b05261fa488487ed0f6e1fcc188815902ce35346e381c302921e8c2ba869d236337243b08dcaa35b080c3f487d50f561fb40308083235946ae8d891aaa35f0ae48d751b1857209f48d747b9a21e1ee487051aba356387a8d7c2751ee946b60238017044604fc2f8841b0c1946ae10180830fb1460630c84489e670ebc738c3d707a9387e70f8f33230239c46c351a98132469e8c98792a34306f40cf803b00dd39c68d08e70a34b043426a80b6a3470fec224519583fe00f48ca51a180ba04040de82e30106067c090803b22fe1e0c3c291771066435c0c0813f0a7a3d8e2e185a49d77026489282929c3f3aec7cd8e1f1ec603dc15d81dd010607fc3ecc3db0fb1467e20083ff0e210b5602982d509b202da86dd17f21b6438275dcebb1f35467636584ef0a4d466e3b290649d7746046c380fd232e39c41f18109039a056475d919b033a07e28cdc03b0242070c8bf87830f0a1ecc86b8147027a466619a835aa32f03f4171803d057207fc8cac2930fd2464e888917ea31b15442dd5173844245ae3ea87e8a2c7045c297515da18e461a8a3c51b0981450e29e913f883a157a3bbc1c50eed1f6617187d8a25f01fc8b147e180c21f82876c06121d9441607a9104a21704148ae477380c61dca873c1bf21cd43f627990fca06301fc897502da06240b2868c1bf22e5210e035916a908306fc89f483f89d6450a41ec07f228d20ee174910a80eb017403a407180ba01c20bfc08102fd0936030824c813b01fc04e409f80fe027a149c083052506060408180830702040c1446380c6118a04cc07f01311256042849488c3018c230446580c61192128c06104a1053602f814c8293017c0a4414b80be052a0a3c05f028d124e0428492892f021424b409b80fe026a41cc51d09810a5e04182968933021424c429581060a523bcc83f0ef11f5641f87d48f5720fc3d54833908243423b8c8410ee120c64208832902b210440a47fb8ff620f2417c7fb106120a63fd8828900f1fec40347ff905e20ea3ebc82f0fad1f3e41c87ce8eeb210c3ba47d390861ffa3bfc8430fa5005e3bf80168efb1df400b47798ef2005a3bac775002d1dc63b8801680df03ec02e806ea2a701740de80fd0076067c037510f80c2454a870c12300be438287fc1bd2319425e0459096a133022c84c505580d6415282cc11320b1433608b9062895b023425640bb810e02ea05bc087016d0d9e38c8366895f023425744b3811a12ca12dc06904b50ad604582b4855b)) (q (ReplayFast.packedGroup 6 0x1fb48e750db839a0f9c17882e90406070c09191c3075e0f541b587b8a0db41b46ad47bb80c243443dd90d5221d41b613b8f06a0b735bc0cf8d3ca01f12dc04d46e38dd61b8c3a74e1f81e6387a7f7c2eb0f3d3f96076852e9fc31a243a74fdb83b60f527b1c05d1ec620ca7eac3e705e2042c02982d1016e0cc47e9c6891fa31d9c3a74fc99f363ee613c80369f2b1a2c16e4f8f85e2076c8b34f8783b63aea7b7c1ff052645ac1114f418bfe19ea79dc3f308c1058e35880ee806f00dc0b18fda8fcb075c03387e482c700dc0b18fbe9e07467c224406f807206840374eff870e0e0c3884efb8a1611ba75dc2ff20d93a2e285846c9cfb17e433d47bf813204f422dc7ab0f250c2e33f867a82c700dc783830b08b600dc0b187bf1b4d39de1fd8e318a16119a3dfc7bf1d09058e7c38037806e058c7188f949ccf45dc0c04e319f723c0c718827d1b3a39f40d18121007203cc10182e922fe1e0c3c2911b21ae0a4c14b82bd1b8d058e01b845b05ca058c0808e771dfe380410182bb05261fa4888827d1ccd117608081a50082117273bcebb1d16389c01c81a1020245fc3c1878522ee435c73b81211fa53a2e17282031df600e47454efba32e09cc70a4ec789fe46c222fc20300c245fc3c187b321be20cc3b88841220e139c1f8845f23953aee75d827d1b253b0e25f809a9d773aec13e8d25008234f275dc20305ca3a2c13e8d249d1704040d0845d85763aea0b1c45b05ca00dc22e8eff1c023bc410182bb01ee0a4c3f4911102c6399e6ad8e1f807245fa22ec45b006e0c2c713845d1e7533c622284490d1a138222ec27d1b2603dc172845d02b23b0a22ec03922fe1e1486b87830f66020403081c30246436c0a4883306da3a2c7e88fc903fa39dc0d1835b0279116e77d8e1f1f1d00de13e845b1f2a3c0c7dc8d9d08ba3d046788fed01f606f404082e9040600dc8bf878321be446c8879107052e0cf439283730102048c7334037821a0ba41018061006e00fc7f084d5016e0adc149883b0fd2442430f91110f3a416c03b84571fc9399e174820300c245fc3c190df10661dc48be910699e303ec0de808719e23b1c0eb8e7d007603ec0de808105d246848bf83d70f06399c06c91d099e3048c0408cf1007a09cc7b74cf185d2080c030917f0f06437c4198771220e139c27583f119e111767818fb902b23b1c73e803b08b933460a4907b0ef9117604081c31faa048c1f181cd05d2080c03087b906d6334403a87830f66437c8e887710292441c07683f108ba33c630f917a99a30f8c0e68cf11fde06748e18cd11fe13fbe807816700aa3fba7f8c6e51fe1403e08480b502ce13547f7cfef09023f827f9c4ff0a5d3fc608485348dcb1b9436f874e9fab0f8c08481cd010e3fb4733c0ff05d201848bf878323a220cc0728ff088b709f422d8f8f1b26399c73b4fc989ce437c030824f0c3e117c7e6846f20b60fc47e4803f0ee1399e77f81210076399c79d819f230e1e0c3c2917721ae3f4e87f813d1d4b0cdc1d94e679cce3f440868eff024203f404082e500c2021c0e683e302b23b0c0e191870f0645dc4198ea51faa13ec7e9906b238e07e2752c4e705fe03bc03587611f9a13dc7e94e6781fa3bfc04082e500c2399c79d81bd230e1e0c4198e8b89de13b47ea87611fa5399e07e8eff01020b9403080870212399c0ac8ec303864572733d00f09d601ac7e6445b9fe609f4752845b021a399a1f2c3e50e9d116e13e845b230a356a22dd141021246b47f9845b22a646ac0de8e8aa2a7035c06c82e322a6461c1eb91b9a3a21e0a745c0f101b6018417180831d161e0c86f8833220e13ac30f91d49d1703c406d80771d1611e474691b187f6119a8d7c033088d46b61858ef0a2833fcc13e8e671d4b356c8a08e5c9ccf3a947f98e6708b546ae3df8e969d4b3fcc10182e304fa0c2c6ad8ef1232e05640b38ef51cba3a948e080530076461c08f82b70f061e14059911b21ae06748d55185a32e09cc77a514184060b8c8c3878321be446c1268297226b0cf41da4e6784e6465c8dc819f1ccd40a60a487b30f4d3fce70f8efa9fe313b47f981db1fe13fce27384ef01de0bfc7f9500f89da403c0ed8fd2a04320cc8a0500f89ce13bc07782ff1fa93e1e1858e1f235e3e1a7c5c55d027d3e1e08081bd04060184171808310760a4c3f387eb2212438c3ce8e850d3a067c090900f03021d848c2445b8616116c70f482189da13bc8d847d18eb21d3a22dc1bd04060b8c22d8107021a34f46e2819f024247143e8445b88b620822e3c5c70b86052489a81809ef706f43f5910921c61e740c084e70b3e170c6e48e9983b6174a3ecc7ff0d4d116e08081bd040601841718083009a05740b48e9905260adc15c80b3016e06741388e671d623e1c09087d91f0a13547bd80490aba04fc3d390df10661dc488384e707e2116c8df47d9857204042ec87d91f121d847c54e99820206f403082e301061fa43f591090f6e1f74871879d220e139c30f8e99033e04840c0859f0b8646b481081db04e23e22810c61f23ae40842e99028a3af09d47585021829215e42e9846d20413a6674c8e55024605242bc91d588da3a323e8c0d701b204040de806105c6020c88b83d507ae07b43e487d110661b2c27691b0a22f0dac1bd87b91a991f4606b80d905c61f443e487f7222e) (q (ReplayFast.packedGroup 6 0x1ce45be51e3873a0d928f0c76d0e9d0e961d28364a3bf19fc3a751dd880611ba8edc76b0e9d476603f8083089b087416244438886008422651d78612475629086d2a3a70e8c1b451d18e1a18728e7c3ad0e8d472e2a5856aa38f0d141e051c58a9615b28e1c34506cd47061ce8368a37f02c48ddc18d036d46e621d856ca35b165439b51ab846e0da28d0c2290069465621d861ca31f0a8c1e0518b8b1615828c2c5f90ce945ae25285b4a2cf103c2b45165831a16da8a5c76f06560fba86dc76f0e9d41b62b0905b8de21cda4bdc22f06cd254e2fe85fb0069249e493876512f6254c7eac71f0e753f260ee85130bc93ee62a585b4862f0c5c8a54f898ec63e1637e874e9efb1ae40774f7b8cd21d8a7bac30905853d8e389874e835704e40d54f5d8d2a198a7adc6690e9d24fe1518676924f249c3a787170e2624fc4bd89531deb16544bbc71f0e6d25d638b874e864b0c943764927924e3bd44bb4967840a0aba493cf49124e1a0c34689751e52259a7a4c08500fe3c62794c08501063bc278dc71b0e6d3c6628e84c29e1f020403f8f0783d206a277ac08501061a1c33f896712ea3bc62f586649d9f14f42d54eb180c2204440690d51d571e7c006824e9d0b021427a88329cfb021c08480ee9cbb015405a4e558f22202a720c1cf022e45920a6c05f0afe43f483e814c9c2b069404c4e018bfe19d26fac03f08ea372e2318dc9a2b201c26a6c04d0169343e0e881270329342e34884e299fb04b41a2819499830e540aa4cb785d2080c8c3878321be446c887829706da0ed241bc0f9008a12fc04e48218d0239f23f5c195033204bc2da47e7857207fc3f347bb8c0a462a3bbc59f0ba517c61788330880f1cc43b1406f880e10143884037806e01bc13c8fbe8a934364127406f80de03047e480370a9203ec07f80f30be23bc478c8e011cba021c01d82f107ce073442191d11e261e0c03a84751e1e1ba426a852c8be301bc2a480f3006e17c413c8e368be301bc2a48fc9006e03ec2f882791e9117c607f82791d0a402417881cd010e210c06083e723a21e0c01d807502421e9c10180bf0eee067486d91c3027e3b3c1d78cfd1ffe155c1ea8475070e0e0c2f88ff88eef07341f380f103f117c602a84d5233e11121f6c3ed0e9d152601b906d00de3f2401b8203018215242f8918f1a4a03d46b790db1b9517c613b85f11c6e03d47a445f184ee055c71b916b21b63b3a2a4c0bd017e030413d8d3d0a92416c6d380c1017e02f42a48d6f02063714090820323860ebc178806107c21fac1358d4d1afa1eec023836b07aa03ac0ed8dc90be21edc3bc814907e215fc2338dba8be3030c06080f10fd220dc14982b706621b2436e91ba8a93369c64e8fd51afa011c0e6812102b2353410180610f723dec1b7836d075e0a5c8bc87e90fba1de488385f10a921bea2e3c6b70ec501be0378fb91f7d117e0fe913721b209320bcc34306c501be7e480370eee01bc0bc8e0100720ba4101917f0f06446c8c2417980de3c1c08582f105d20f841358ef5226e05e43c181bb23a105e617882e9010601848ca9137056e1e0c198883323a220840ed8f1a80df01bc0e281bd05d2080c041806108be171c7078f5b007245fc3c190df2236441c14b861f02f21dc43b083f11eba189477d8f508b8f117c13c806f03760bc417483e70b8d117e13c806f038607140dd82f105d2021c22f8cb707ce47443c1917f00ee00ec66080671a1e3e3c6fa8d0a9a1f3e246878fd499833dd46608fd49beb042c04382f108f239548cb826f1f12142c7be4d0b9f0a342c7ea4cb78216021c0e281bd019a06ec17882e91d563d6c03391971d763e3c2858f5d1eb23d4431284790ee6441a22fc1bd03760bc417491370f0647441f38f4880df32dc6fa845f060238dc7a483d900dd37d665b845f05e20ba41f381cd0b8f47443c191d288bf080c1748e41052e0ebc17883e122ce3d8c135820305d23904149845f0106018470a8783106647440ed8f291d62171c7c4445f85d2020c01e82bd1bea383c091845e9c2b44dc8bf80391c293d8e8b383e105e20ba40e691d107aa09ac3c1836b226e1ee47584cb7996e09e47a48f631d09465e03381d701dd171e09185c6996f0bc417483e7039a46e489b917f04f200ec7ba8cb71fa9461614982bd1dea09ac783517d807211fc25f807122f744b404d4f299c2a06847944e4185d2020c03087e9221244443ee879d22fe01dc88384e7007e00e422b861f1c8211a472251178d0619ea7b1c2e90406020c03081210076067c8bf878322ee1dc40c085491ec51dde7e480370eee41b278ec6bf0ec5208627d84ed1e3a1b7478c477785d2080c3bb80d70222042c08a81191a4a35bc6e281a1037a20846a68da722ce34f41d78121238520860de82f105d2080c04180610246470c1d7911707aa0dac870907b1042034288bc3e11b4d3dee17887b906d6369c1f083d48eef0ba4101827b0eee372e6a68da70fd7459c69e83af052e1fac87190ff02b235ba3bbcda707c2048c0e182f105d2080c041806122f635bc8be91c3075e3dec14982b70662445c1ea81db1b921ddc27d84ed1b961b746e2517d87c2416c8bdd0db033a07340fc516b83463a128b3c1d705e20f841bd83d4a2bb19fc8a9c6af0cf13aae0de81c31d5545061748203010601843cf87a30fba) (ReplayFast.packedGroup 6 0x18324a8c60f127b1bbc39c4939839a486249bc6f50ab61842491c4a509c5247e2f4860c922b17e414e8676920f0d241b349038d2e23fe2f7865e91a71a4405882da919f015405d48c9811a022c7a048b986021b3a45bcffd1b5e11d480348b39b023e5c23a8f9891573e347cd865d1f45225610b860e910f01f4043808b110e085c18e823305b6233c342927911a1221e03e8087011649fa437c86f00f921f6043808b0d1e08f416e486f810e022c18e822f05ad2186117836890ab1db42cd874680fb01f442a88ab11b115262a4807090ab01f41d3865510de234c07080d3119214d42908087011638e47e082bb057a3f741378f7689bf0e9c3b6906480fb397c03e83a710aa0cf426f887d2516259444680870112218449980870112025c0bb8dfc90fb0384069808d010e21f44c286832532138243ec88d05164a2c4b2808701120edc0bb8861836e21aa42dc21d0581137e72f807d111a215419e894d09be216c430925f130921ee39285ef0df52186046808b0d0619ec2f385ff0df61c944be485b811a022429c853d0b76259226fce5f00fa0e9c26f4851857e388a26fc933129a0384069802d00364aa448e407d89be01f4428808701124a6c2ef48518eda0e9c2c2906480fb137c03e83a710b64a2c428886090b701f4430807d10b5214607080dd011225442e9885090b70e9c043802d003621f449b89030122248c04b841d088a38ca26fc08d011216fc2dc807d074e1ca4949887b12a21db442d8747011a022404580370b42166c0438dfd0b7e00b400d887d10c2255404b8821124611243418763110e137a43dc95110fa022c044828b10c205dc77e485d8a361b3236fc08d011216e203ed2a70e521db41d387470b3601f2142c3f70ef501f61d380e101ba0a142e9808900fa217436f893890a305dc785407da4d20e9c14288510eda038406e85d310f6038406e85d30b82241c3b1869500fa257c448c5210d9901f6443808d010e00b400d86c90c9e1b5422484df00f9221e07080d310ff1b5c29a487b810e38f40458fc505760af47ef826f1ef1216e06f802b0c9a096a428c0e101ba174c044885110fe1b7e0bb85c11e150a163b683a7011a022494587290e8e16142dc85bb0b7e1c3c048828510f6221c143c51d0bb90a1604880e101a60234043802d0036022c2978445050a217448f88ff012e14647148e430516107c49e428590b6024607080d3011a021c016801b0122112426e809589c61b7c29a409181c2034c04680870d1a193c937407d80fa1954497407d81c2034c043807d005a006c045808908ce14bc22280910caa2452048c41d0a323c4476b8fcb2032390c0e1812300be0a14143845108aa0254048877a910f1954443485b8a76161c8f7855f06ca224409c885b083a2162448c895083a224242ac3a7011a022494f88b9251622cc45b88550b7e16e242ac0870112161c29d85df03ba15840d88855033e49da94fc08701124a7c95152a98a5e111428c841d1ff5454e33f9152a54b109430652a18d0e1d3a72fc08701124a8472f92a52082166442c4943891e40d249ec943104224f2953c08701124a82952c08701124a8e42a92a183ea06d294dc1dd0369397e72f929b11664a2c45c929f82ee44ac45b529b9cbe4a6c820929d8b1e24da94dc33d25160ed40bb90410b1e254272fc5952082165439b871f116d396672f8e590342378a94cc7170e9e1dbc29a48ab91564a5e3908738a52b0cd41ae5293810e02240db529189ea1aa43ff87a2891b087488e4489891212343bd528f8b2a41b2946c48f0cbd4a2e046808925054a2609c835ca50f17ac1459285891e1992941c54b0b754a062a19048a4ff0c7416b462b8c561c4293ec68b05b549ee14583b6a4e30cf49385153811a022c8a952798bd6183a93bc08701123bb46fe81a51cb149d638c874ea4e7080c3b8527182ee0ed2937c53509c149b601c8071225a20f2935c33d06b949a601480dd02a9499e2ca9040a4cb14f42b052638d5e1bb2930c055016d497e14583b2a4bb08441098710a4b71c4410983c0a4b3020c17187a2a29f13c41fb8465229e126292bc06103fa1dc292ac4f507ee18942325253824643ba928c08509e620ca927c0f702023462926c10b059602da925c1d3077a0652924c659055d491e08a9245839a03ba921c1152483073c077523f8a1a11b291ec2ef059248ee10282aca473073485a5237839a0bc41f383d4a46b108c30952338a7a169a918c5eb0c2148be02b8f02a45b48640778089078148ae18483d8a45337242305227822e04246f54e7585ca0b9c73a47e78cba1f9a912c039244712ec04d52218b42124a90fc65d0929487687187950135486e0e1812302fd42d617883d4a01f03cc01c90b50a5e06748074f8b80923e2a90cc08b05ee03ba90bd08b20ba48563418676a42703f48bf520f890215749078070a423047c0918dd6a41f1ea409f453389ae02dc3458532a41b04b4860520b8eea1e12877c05f21dd45168a28290a4130aec903c2030521481602b8034a40707fc15e8290a40302a416d51ff85c607fc15c8292a3fb1b2c18951fb83a2049c0aa51dd8a0a47728fcc1d3077a0bdc1ea51f7877a42628fac097098d47ce169810b016d47c605881b8a3df14ec2c38560a3db17a437d51eb8bd2183a8f4c31d07dd479e1178362a3cb)))) (q (q (ReplayFast.packedGroup 6 0x9e473d5317851640e298acfd10a694c4e1d6859c9ceb39d497fd301259939d67438e7500ca11e469b4e7580d63a0a6a0ce751a82039c06a806b0a6a255c97f8d090dc94bfe4ab80e701aa14d423a92ff0dc9213627b805b038e15fc426931181fa0b9441990ef0f0600148bf49578b1a255a74fc06519424b326a0cd8500d6019c0328d3b1a5e35042bf895781ce035429a86c90b32255c4ad4e7580d639d474f8e9109063a3a74fc47b08f23a7a73ac06b00ca39d469d530f8dd214d2986cd0909023412985c2030fc14c2610e8360a5ff4c04683494585d2441a471d2ff0a61165e47185970ca623c2471c8e306122512478c987061223c27b0c0fd00d601a47b08e1d007a4c1e15f91a710794c16345874e88af0b940fe82bf225e027422b879326071f741275301804e006438b871508914bee7a584791e8d3d3e7a684791e9d4bde38a9130a5a71bcc1ae4fad80d601a47d692d31f553e067c084831efd39d66a084771a7d002e03380651a5e06fc07380d50a6a01a4699806b1a76016c374887f1a6a350c73a810109f218940058465001e004c877400b901e203483d879f0016052295ec7170dc9464e43381e911e1460613c8d9ea20b02048824d8591de4b846c285dca00713346f34e6984e639a27f5c2791cfd3ebe01c90e49f07166439e4f57896e01ac034806700b611d401f8f991d9a3d1c7ec82ed01f606fc8bf87830f0a1e2c74287910fee3ffc18984cd03d2026c71a4f17a0023b8623a8ffa9d27009c00c91809ccb4af4007846491df01ac6dc88ef1d0623bc0358db900ca3694241900325ba019c76685150a32148c29092e101c600ec08f8e650f061e143c5879121ae1fdc7498e351dc205ac951819d1ddf04fc2ab859c9dc3019c0358ecd00ca01a47cc80d500b600647ec82e506220adc05b80b309a23ffc0428833038605ac0d78f049d2701940358da50076038c012809b107a06740d281a3056e3d1c78291f725463ef415d8fd89ccb01940358da51ba700ec8bf48ef9b7201ac03388ef1dde3b82477d2e10a42148c28c8db9109e374c2ce81670906145428980e701c601ac78b8d391d2639842e9859f11de399400980050246396c2d88e8d0926464c40c4e6580d639847ab913704e639927abc59f037e01a40358e6f00b61e0c8bb81811cb61d842d88e951d1a0bb4742492ba34e026a477c71700d606740f488ef1bce068472d85b112564bec27048ef81aa006405a84d920fe3f444774f17a5c2148c28c8db9109e374c2ce855702ce11fc07180d500d6008c00c803b023e3bbc7ab901d0ace116c7258f83033a067c05a8f1709a216d40cb4f8380d201ac7d7803b027e1eb43c49137230e3e0c1358fea88b7069422d4eef909e4b8429085191b72374c2ce87170906039c07185d30a9615b449592fb0e9e1d9c97b4dff9bfe3bbc0d18e0c9bff06940cf8dfe9ba711fc24180e701c601ac6848dd32036174c8e592db0fa124ae013801912564bfe3288446a5fb185c3a752fb8d124bda6e1c4a50ce9213e970884f1b0b16642c6895a909f148428c8db900ca01ac6e0884f00d236140338d4b0a2a148c97080e701c6016c0138dbf02ce34ec6b6811f037e4bf42ce85d30b3e152c2b692fb21d61e7c3ce879b102e1fec3b08dc30d4e1aa432c8249216215143bc8493008236ec69184d1095d4bee034806b00ca4bec6c252fd80ca01ac0338d4b037e047c0348d8521de4bee17687611b85213e032806b1936212c7e9884ea5f31a4405884e49b73148497084771b724bde39e8986a5eb07f495d52eba5c216726dcc76708e211e497080e701c601949758db925ea47142e952f580ca11c423c84770b3a36da979c3f709254bc631286a8a4a7070c92952ef8a7a157a975c02700324bac3288448a5d74bac4ba4d179a2e34640d18d549a2f06940cf8d16a5db087430952eb804e00643448617088d116e04d845b027d4ba6344867f095d4b9e032807f010a212c68f84d11b4d4b9642690ee8db30bb41728daf0db2365a971d2dd1b494b8696a87450b0a4b826e5c015000e372a970c06700ca177c0ee816aa5bf00fc038842f0fa61e1269cc06b1a7211e423f8e889a7301ac0328d3b08e234e24abc65512ad4b7623c847f1fed395672a809aa5b7009c00c861708914b66347907ea5af1a3c3a74dd380d601946e984792049092e89b8783049620ca96ac3ad233537d61f98df4a5a701ac034806508ee120c6c252d18b0e164c48052cfa2760c426a9c06b00ce01946e98d530af23702966c0d501ce4b2e3728534a5930064012868d0d22090a963c18d03654b1609f87a98f5245fa961c72323d94b0629d90b090ff039c06a887ea57f1e24407847908c2002403852bd85ca3ac295dc2e50fc11dce3b9824ea5731c2c3878214a56f0fcc2398460a56b07f474dc2ed049d209674d8824a5670084013802d006640fc2b452b190022062957d07508dd4ab6286846ea55717fc33e45c78ece171a954c4d1254f0ff425652a3822a4a7e1f381f8a53704840d18180a5330b9c07b879ea4ef16bc86041838b42060a832c083010236541de8d5c9fbf017c0e387a29ef3102c3884f418b624172788c12b02a9397e284866d081612ba721c1770b4d1ad635a8e3d8e5e1d8a714c72d072f0e5c3a34e238846257e2f5860c871f0e3c8574955883e) (q (ReplayFast.packedGroup 6 0x3f4980803b22fe1e0c3c2879104e63d841728e251c3a1b948664e2580d6009404d809d034634f415b82bb1de647dc7b34e1d80d6016c7258e45038e49426f9c0fd007601ac0338edf09063b748bf87850f161e443fb8e0d1be6387425b809d057e09cc7574e1d80ce01ac0348eb905ca039c06a8027003214c422386c90c320c4415f8eae9c1b4c040738ff09b83059c0ef4d6d857e026265fc1c7028d217e2c2873c87f3213403581df10be059c1fc4cb786120f7a42fc06b259a059c98643f987f2120c240901887f3406c23f902283bf01ac0ef8f4707f209e479f43f9801601ac0ef80691e623d1c42680e30046461c172878322360fe40ce885f1c1a37fc92581951e720ebc904485f801621340ef806b1e8e0fe40ce80691e62461c3c587f705ca03f406a801901660adc1ed830e90971d943a743f980d6019c754811f00d23cc48c387830f0a1dfc86b879101fa00ec09f855707f23d4c42f8f4d083a104c04d8e0d04e63c9c92b8085109613347a8485f80d6009c00c8445096e135404d8e0c87f301a40358f3101fa03540138019004a144c23f8f4f1d2611142248f27096e18240fe809b0446383415b82b901663ce48fb81b283bf217c0ef83f9109a002c01d806b00d2019c22b90011f563b747f3811f230e1e0c3c287b321ae210409f858d0aae4c4c81144918aae04fa1fcc45710be01ac13c900083bf217c426800b01f6038c06a806b00d2008c00c819d034a067c0ef8fab1c8e3c540598195056e0ebc1fc910d05963dfc7e7913703fa0ba48a243f98046038c0ca83af00d601a47d58fe71b82461c3c1911b2496481c7e741df801606940ce884d01f601ac06a806900ce016c00c847f197e0fe47668eb91be63b5405a80b309a20adc13c8edb1d8a370404284e9230e1e0c3c588330fee077c18743f980460674071800b109a11fc65f8195034a01ac06a806900320fe47cc8e1d1f4a02d405984d9077a09e487a43f9837e002c08f819d0046213423f8cbf033e069407d803b00d6016c6b68e3504f238bc6e091870f061e143d9924b108238940418cb71a9620cc2a284910bea0fe26b6c84d00ca002c0338d6d04f205aa6b6cd6d01aa006405a80e30046065c23f806b09a216c42ec901c9adb37040718023032a01ac72b85151ad9395e0418085077a3f326e0c06b00460b941748dbba4963eda6b6c1bf01f600ec02d90e4997f067c0ce80fb00d60354034806700b600646ff8ef91e0a3a8c78680b5037e13447898279010a13a4780918705ca431a42fc84d001603ec01d80e701aa14bc29a84b710be32fc3724d31a25a461a65fc06b00ce1c549808cbf1a0a32bc0dc811f034a116c211886290bf039c06a85350a5e01ac26a86e50e2e1c4c68284810b3a3422426c06500d6002c6d2884d10be35b469884571b7934c607380d51a6214d24a7c1a5129d364606a8019059a02ca6a5c08304061dd269fc041129f03d404d485f80d6019442f81671b7d217e968806500d6019c2c280e30046395c69f8d2310be35640cb81af02d9217e032806b00ce352c72b8d3f1a46161408f80e7038605243da87c11b22399442f8935129e15bc0bb92a91b76060c8348dc09ccb0194033858502d93646032806b00ce352c08f81c302921ed486b87c11a7e348c073819d027e06040248db1255236ec2d08dc101ce038c2e94d3f80ca01ac0338d4b023e34fc6ac81c32052394a69fc04100ca01ac0338d4b023e038c01181972182067409f87a70f561ecc3c98149017e0ef404c8d3f1b21395e2c291cb1269394e02081a3027d36163d587c29a830104699c0f508b534c6032806b19361b92426c06500d6326c07380d525962132697c70b0ad92136032806b1b7a36942c68dbf02ce35b422bc5d911dd002e03580651b0a350442684571a6634ec033806502ce34bc698857f001534ce07380d508ae14d44268065192e1b9222bc457109a34ca6b5c06b00ca35ac6b884711ad9366e2388d889af736642388d9e9a9309e46b34d3f85760af46cd826b1af534e603380651a9211c46a74d3380ca34e469f484d9ca621346a08d331cae01ac73d4e57909a01ac67d92cc9a67039c72980d50a6a1b242978d33007e21346c2806b03ba395c43f86e91eae401a72bc1c101f6039c06a852f00d6016c737887f1d2a13ec8bf878324a220cc746807f2005394e699847f109a01ac7474d438f0645fa69ec2bf013934ce426845700d63a22426c47908ea361427b845701ce0354035806900ca016c69981c70afe213478b8f970a6a21fc37488b71fae189407e8e65262121366c2845708ea34cc0348e6d04f2213473c4d3584f23f8a699c0671ca5115e6a08457263239d46c280e701aa01940b3852f1a6634c42ec8d3e9a6701a403384791cae39cc4268fea88af4c6c98c93011b0a019c22b857f259a395a22bd31b1b0a4c6427b8e75260201a40338d33259a395c73981c708ae37ac2688e9704f239fc042805b2621115e98092cd096e3fac079803900d239cc02d84571cd134ce03284f700ce34fc697931d099213540e38d3d1a2a039c06a853500ca01a4699805b10fe1ba46a18d3524aa203494c531b9b0a4c6473a8d4100ca11e498d531d80fe021468a84d11a794c6e2ec81671a614c6673a8d411b0a01ac97f8e8f0bb239ee0b38e609cdf01a40358e6f05ca) (ReplayFast.packedGroup 6 0x32c1398f2486db114c0ef84750016039c06a805b0922178c29a836d0dd2039c06a86e10a6a33b4372436d81ce035429a805b0bc603ec23a803b023e4bfc3748e2d06da032c7b5449188a6077c23a800b037e03ec01d849125fe039c06a852f096e14d4034805b1c3621fc374807f129e3ea47c9878f09f20b9c419449181ce035429a852f00d2135466f86e488a7077c005803b07da0dbc0b3845301f6133c36c917f08f211d40348fa70076047c07380e30f061e143d9881521ae0fac42084911f66114422a84b709a2174c7d8859f09251b6607d847508f200ec02d85e304e645fc69a805b0bc611e401d811f0f061e143d990d71082124422884d104f23fb47b8808524ad178e0df80fb023e461c172878322221ecc86f884108b2115475544cf84e6133a1b6c21701f600ec1b644cf823e133c07d847900d2388470b91370f061ecc86f83eb1082393c22c92b50ec23942267c74501f600ec08f81a522fe1e1486b8eee86db45fc0d2803b023e016c3c187850f66435c868813d06da0d6a065c07f0195114e23a84790076047c035806900b63d3c79a84531c2201fc07982731e56032e0fe80cb226e1144905445388a609cc795445380d23cd401d805b03fa133c26882791eb23d0c04283f72416461a065c1fd00fe03cc89b87830f66437c92b814908a6032c12743ed83be0dbc3a183ed0afe1b621f6c1df07da11ec23c806700ca05b40ee85e28e870fb40ef847b0e790fb60ef83ed0af216641b786d9875a256a30bc06700ca05b21f6c06700ca0fb40b643f984f20dba1f6c36f03be3a7c1fc800b023e01946e684eb07c6039c07280e301aa016c0fc819d07da185c3a1836b07aa0ebc36c80d121de438c2bf8d53243641a40c68d5e8db301941b78e9f0db237323a1c36f03be3a7c0328dcd0016047c27583e30c2e038c06a81f907da0fe402d90eb0db3071c42743f980d201946c582e507f1185e032810507f309e46d043ed80fe020469481af1abd0dbe0ef800b00ce01941b78d47023e1d0c6d484eb11c6071c2bf88f11b2e1f5c30b84b71b2201941b7800b00ce351c08f87431b52077c27584711b46238c0e3857f11e2365c42687b521ae1e441fc80691b02325c07280d500b636e496d8e931af207f43ba83f71b4e13441f68d1f01f2027487782b70db20cc26dcc06500ce351c08f80e301aa155c09f819d253d185e032836f0016019c6a3811f0e8636a40ef84eb08e2368c47181c70afe23c46cb884d0f6a435c1fc8c97004e006422284470aae185c30c83ed1af2011c09f819d20cd364642687b521ae0dbc03281df0e8636a42388da30016019c6a3811f00fe000c9738d1f096e1242478c06500ce351c0348d8105ca041497248e386de01940ef87431b7236a2426c36f00ca077c3a18da90016019c6a3811f07d636e23ebc04704de35e23a1c06506de325c96646e7808201fc08f81bf129e03d43c9878f0f6e1de44198247028d1b8607380d509aa14ba1b7c36f01f603f407981df08f211d43708fdd1fae38ac7068f3c8dc3039c06a930f03be11e467f87430dc21b9c3a7474380d6077c23c8f1706de03cc71c800b00ce3b4408f80fb25f601a47ce8cff0076039406a826f1eee07f426784d907da0cc40589066899f03540138019088e02dc2488609056e1ebc3eb822286df002c01d917f0f0a0dbc1fc8743109a002c0ef847900ce3b4408f930121ae1e4401d80270032133c22284470aae185c471813e899f12dc26784d11c72026c471c19d20ce22de1f4874e909b002c0ef847900ce3b4408f80691f3a1e1486b87830076016c0138019201202141fb92571a963ddc7e08e930c32155c223813f028206741ab8d91259213823a1d2ff06dd165e033817087f3019c032816a87d7071c2bf814886df077c23a80691f2e11e47fd878b0fee1e0c41890df01ce039406a806b00ca009429a887f0d921ba445b8fd709f218941738311220e1a9415b92491f75077e07380d500d621341b78cfb03be4b74965900083bf21341b7806b001600ec0ef80671d9a0fe480080ff00d23e64032805b004a165c80281c709da0fac7ec82e5230e1e0c419808300fe02047de8e351e0a09fc16691f687d70dbc426800b00ce01ac766811f0076077c1f583f9200203fc07180d507ce07e40ce87430aae4b123a1c02700321124329859c8b2f0dbc035884d001600ec0ef83f9200216fc47743f980d6039c07180d51c1a14d443f8e350d921ba480380f322fe3f6417387850f161e443fb831307ae403a1f5c06706de01940b8436f83be213400580e701aa01ac013801904f20fe46e0836f1fd2120c7f388e300d6383471780f3007612dc1f5878522fd0fae079806b0076008c3c8809b013a09cc0ce81a31eda3c0415e8dba86df37041fc930103be002c426803b00d6009c00c80fd1be6047c70e8e0d1f5a0b948c387830f0a1e2c86f90d70efe1fdc1398f8103fa117c127836f0c3e124426c8e4708921824111874f07d61d0c32885970e6e23c2723c49101aa00642ab843b027e067405982b706221b241d68656892303540138019016a11140ce84909c8b132482b8e25a396111270ecdf301fa00ec0358e1d1f5a461c3c287910efe09cc7c08e251c8e120c7244e2583fa009c00c8e25057e12dc1118609088d387607380d5004e006447184c9096e))) (q (ReplayFast.packedGroup 6 0x21427882e5230e1e0c41981c10eb23b9a229c0fb08f200ec03380e701aa01a401380190a5e0db475e84470c12186413c8eb31d9207f489b87850f221dfc1fc82230f0e37da228c0650196019c22884571a9d11460328067191a4b321fcc1a51ad90fb6033930119790db60338d3908ea11e476b4247835e02d2065c1df00160dbc1f680cb06da0fe4123816700d2019422884571ac511460ef800b06de0fb4065836d07f2091c2758167023e01942288d6f010a23bc29181c70afe43bc1728d4888a3002c0ef836f07da032c1b683f908ae091e0b38065004e00641238447096e114422a845b1b8a35c422981012301114e08f8065230206fc1fb84f1010a039c071806500b60b943eb84530afe205c2678dce88b7059c12380270032114422a8447096e047c07380e300ca016c3708d250dce346222ac06900ca36243708d1a88a300640138447096e11242ab811f00d2019402084511a66358a228c041011e00640138447096e047c07380d500ca016c2288d711ade14d427883f70d92115413c8d67249e211c0e381c31aea35544278761106a4bc46bb445585ca0bb46b386dd1aed091e0b3811f00d2019402d80270032115403f804108b637146c48d7109e20fdc0df81a501ea114425b84450aae166c09f87430f4e1ecc3b8824721a1116e22a840f02ce178c25b843b04f201042c2811f00d201944718d631b0e03d44a784f107ee116c3c7881525de124a471c08f00ca016c2288d671ade493c17283f7108e071c975484f80ca016c01187911a96026c6b2819d2495211e02d84510082023c03f811f00ca008c22987911a96026c6b2819d2496345a228c04100fe047c0df80f508a2253a22ac167023e039c071806900ca016c22a86e10bc6349468c8d1b096e1b9e04284f107ee06fc13c8d1d02020b943eb84530afe205c69584cf8eee124a22ac16700ca35c4693918100ca3714278808500d2362408f82e50fae15fc6e7930101aa0064970859d0eb210ec96b80b687f30db406583ed06de059c005811f03be039c06a806900ca009c00c8455099e11142568557108e36246b881bf07f2367c37382e50202349c05a81b30b62373c27b857f25c9211e0ef8519124215fc47746e78082167c08f8d71037e069409f87a70f6645dc1f581811b9e16c46ae44cf87f2133a228c7930f221edc2298149019e114437344cf86da13441f6845501960dbc0b38065099e01fc69384571a31133e1b684d1096e0fb422a80cb06de059c0ef800b01c6019401184cf1ae2359c68c84eb020a211c0e381c31aea35542d881b9032d211e020806500d2358c172805b225e0afc42344cf86da134425b84550196019426784571a4d1f262d88196899f06fc065800b023e077c034806500b6069407a8d3f0f22115c2298d8905ca367a22ac4c90bc50db606583ed06de059c005811f03be039c06a806900ca016c1fc836d099e1f2442781bf0a5e12dc26684551b06366469082e50202069469f879108a5115607380d50a5e133425b81bf023e019402d83f3009211542df92e111c6033c06184f908a61e444a7887f1a59238e07380d50a5e133403288e319164b32471c0e701aa14bc25b81bf00d2019402d81a501ea1b9c3a18d7f05ce21fc6c7445580920fcc034806500b6238c2bf84551a561b9c6c648e3837e047c034806502921ed43c8894f1a36347469582e509ee1f5a427c065191e4b32423c2731ac11f260ef83ed01960db426783f906de059c005811f01ca01a4032805b004a1f246b78d871b6636740df83f30092040417284530f821e443ba8d4b03fa364c6be884723ee0ab46ad83af033e486a423c2b7059a385469247d7837e040487747c983be0dbc1f680cb06da133c1fc81670016047c07380d500ca14d43eb81bf108e1f240808c950dc9211e03480650dca324c1728c948faf019464786e48f93039c06a853509e243bc2bf92e1257a167236cc71709af1c4c2ce44cf899e021407380d500ca178c26684d7193a4c52267c07f01ce03540328c8b259512463b3876288a71ed4229879c86db077c065806507f235ec1f6836f02ce35ac00584cf08ae0db417281671ad604040328db500920fcc0b38d6b06da0e9c0df811f00ca016c423849103da1f5c36c8d951a961e72267c0650196077c3e484f909d6133a3e4c06501960fe40ef8d7b07da0dbc0b38d6b0016115c3e447ed85221fb492c484d86d647e23e4c1671ad60db417281010e8a06fc08f806500b636d41f980490f921e746a58d950e861f5e0328023033a067c9258d5c8f930f5c07280e300ca41941ca83d48e87047c41987a71ddd1b6603284f9099f13dc6e887611b9d12463e687c90f6e20cc229c45502910db603480651b36360a065c3ed06de059c0ef847508a60db406586e1198a4b32065c36d08a6002c01d83ed06de059c03480cb1c0a09cc2f180f31e3e12dc13c93071e59032e1b7827906da114c1f6836f02ce077c0058491019603cc07e8e068197178c26484b702ce039c06a80cb099e1b2429a45e381ce035429740cb8076047c02d8e07019609cc79144cf8076047c8c382e50f061e2c3fb8311099e383c139808507ee495c70144cf823e461c3c287910076016c01180cb01360aec0ce81a304e63c849258eea89230db40ef8475001600ec1f6836f02ce047c02d8e0b01e6) (q (ReplayFast.packedGroup 6 0x30aa433cea516bd199e3338aba853332cc43381df0b6e154c3858539093a1284140808d090e36546c887651b0e35f44f38025040a0a6430e84d105be167413d8d17063e465c0b64d879de23a945bd8d87136536566c88765090e128424e85b70e16077c2a98281011a364c6be89e7004a081414c861d09a20b7c13d8d17063e09e48cb816a9b273bc456f8ef51589364624385b70e0e0a047ae87629b1f108c84948679966077c43385b69b17119c3214b45863a0b7a53dc13923dd279e15a80e5006925262c38d7e90cf219c3808948936b26d42c391ef027225dc4ff49b593ce319c4c3c139251d252683f8281130e42944a449879d4a2d124bcc13908b23a424a4cea5136922c630e8899881e157a433c7011592161c3a7876512ee2b9a0efc5b70aa61c2c38387010a721d3c0ef889890a704e48c541df853e0a043b381de8e77164c2c38be483bf0f2c3b2876909420234243885310ce3bc44a4873b1afa00d445881df20811cee778866518561bbc39d4949929229ec622486793be42945cf485387961d943ab8769094202342438d8b1b1e35f401a806900d6190c43381df1afe214a433d067130e219c8c9897902721a5c7314d8f9de2363c2ca8d87208226b26c7cb3913ee363609c92949b17362c2ca8d8712ee279a6c5cbbd1b1342944ff4d878b2a35fe09c8560913316dc380874f053e154c38584a10502226253dcd7d006922663b283cb011a121c6c38ef1113200d46be8ab915be35fc53d4899914a225c44c871f1a69361e55e8d8395ce29fc6bfcd33208135f621f8d7b847e18726bcca01027231426bbc43f09c935d609c83609ae308cc30e46678bde199a6b7c5952171223e005888e9adb164c6b5c59517f5359e21192309acb16740b94d6383d2358629085e49abf07a40d34d5d8b1a30ba6adc5990bc932ce1de849d196535562c98587170d351e2c98587153d32ce6aa8d4685eb04e40f48cb28417082c17a82b49aab036406b82b5005e06526a9c1e9177d35462c985950b0e2fa26a7c1390ac9353634b90269a9707240fc4d49863e0b7a6a3c08d05ee492c0e9802301dd2ae655c8ef1157935162b08d3f8df20d72429c7650796219c82088529a7b199437b85eb076e2a1a69cc6650bd62b7a69ad1ad114934ce2c98595155534c619e8d2d8a7621ea695c1e90bc9238e02488e287f304041fc4d2981fe4afa048d28b0121349620f891e9a4304148fe414d838e053222ec2e308b9347e277910a8dcf021c373436f8d0a0dba68ec1211ca5346e0218d3c830707140c14d1981f23b0a68bc2f1248d33160208e14997b03e48be497f80c643f24b5c0392061133e27484ce8f9307543e4494f8082253a48ac685122921561d5885492d30e6c8d5495780be434241ec0f3107924b634091848e8707543a146b58ece1ad2442c2f52099220e7e78fcb08ea3652440c68b0cfe1a2443c888101b602e405b88ef004212ca440c68b0cfe1a2443c84b1095e23bc01080ba90f3220c49680b690db21e433f88810d0225ac4368685110a087403f8083058a22124a8c4b1095e152c1fe856c926b12c4257803308124594159492d803e008415780ed095d24a63a587630e0e0ef42db49258c4a1dca490c6f50b5523c60c685b891df0634474c5b70e1e0f02465c0810106448a441c0d901b60abc01984ae90f32204436807f010621e44bf88830d0e11344b4487990da2204465887891bf143c466c2f901dd232e04280830c96249c44fc5ef0cc921e643c88cb096e1a4c04280830cca17bc44f48cb8d1e1a2c794896a910725fc3458882914308744a84881910221b244dc18d0c0122067a48879810a01fc04188810d021a3c343868d125224b443c86650dee0b0c18488df24be226a440c8a100fe020c49286910d121a0c440896b12d20b0c18488e90102021404186650dee0edc1e188cc9143476446586850d222282465c8790d063ca444148a19e5224a244dc3c3119521b6436889a913f191c49348938e0e1d1a436c08500fe130c47788a110da1474449486d90da23bc45086cb010a020c3418663113d226e449868d0d06226a436c86d114223be33f86871137227c794889a90db21b444f88ef124e3ca4323889a91df21b444f8085120521b603f80830d0a0b0c43648e38aba050243fc70f0711213e28482f90ce21b1a3b9cdcb0ee5211e2129230906b0f04164908c8f2f2a8c5ea813913951e1e62584251845115601c84548e8704bc93b46e780ca041c75d46e1820e3532300c54b0b6d178e388919f0c0200d2291c76f0dd9133e1fa84b90925116e31992ac88af082c84b445581e646a2203c40707a9114e3418603094619d2228c03b24250fb62c3858f17450dbe15182d886db015405941df8b2a163c49a40cb866a1bea02dc6251d35002e07380d500d2019c00581df06de032c02d836d08f600ec23a84791d7e3b6477286e104f237e476580f30a5e21fc25b8ee90c4a09cc75a8d3d0f2e4ad21b6c06700ca354423b89571a9d016e033806501960dbc0ef805b06da059c6a2436d88ea0fb407380d5259611e403381671d59016e03380cb06de077c005806908a200ec23a847907da114c25b805b259a3af46fb8279129e34c4764405b88a611d41f680e701aa4b2c23a83ed01f611e4033806900b60db475e84d909a209e43a78ee31d92) (ReplayFast.packedGroup 6 0x35c444f8c3e9ae3227c4f88d8d166934fe5988d359a6a3bc41078ae09a6b2b6c44f8ad88ac734fc2b1485398fe316c42989f294f307a44a0c5190bc924ee29d84250abd23ae0c685b711d2154c204829f095e41d417ac0ab036d077e0ef88ef05e9239e11982d8913b0ff46b842f5879e0bd244bc3350a861bea432c69521a5218e8208a7885eb077c17a83c10e063f4217ac2f5032e00c46cb84b48c2f074c0cb42f583be0bd438a808d0942127447481930322218c86d90670cce167430b4863862e218c11582d890c70c5c01a80af05b50bd6333849d03be023424383cf0ece1ad41e6874f07861bf43b186951b22419c44b886521a624ec43182f511cd2196833886512820bd44754897912e229444e871d1a69364618b920101dd361e36b87629a9b190c32b4d3d89fa14d269cc72b0c8530c60f48e0496c712d427e84e496bf1c5c7e84ad18e2e41fa46ec43d0ad922c62c2916690cf163c82046ef8b324102331c00b12310c9600588dc8417002c48841df83be219c3778325116234f45af820b21160a042438c3116c630f46288d3915a2198a69ec4871c0d32ce19b92c2987305d489148b19bf22d7c618820b21160a042438cb3187234e456888b10cc7198c34b903518c922c629e8c31016208cc16f8c0505de164c15a8213116134e669e86630cca3bc434b85e7157231ea61ccc7518722b44331869718e132ce618848718e640d46334b738dfa41fa598cd3915cd0c960ef86ef06492a1e01790c08ddf219c0ef8281090e32cc5988b63150e2cc48458281090e35345b983cb1a7a240c33285e70dde1bdc2f58b3918f62ae412283709a7b3bc46404b31966234f439c872107962c7a69ecdf916612a1e14f80b1150e2a260138a8898d707741ed4b318162121c6a68c731662313a62ac64b18f530e67788c6e950f2a1c97c84fd096a102c6b84b73853602c40468509096a009c1fe92f9077a06d408b8b6f83de03ba5b6c40f12bd2d960f981b496633b3c0ba81b69513039c25a4a87811a10dc21f8035150b06240db49df822e06d24dac7690ec5219e0ef8b31150a0c944da89df16be082c8458281090e30c44338a8715a22a2433186650d2e1bbc39c89fc9513280410789fa950f2a1c49086630cca05dc34b85e70dde2ae48f24a87950e2e045b3853d0272462c5b748679de22a2449086630cca1a5c2f38ab910ce05dc4f84a89988627d46c88b7893db14ec62a49df96be082c8458281090e30c44ef89ed16ca2a245b189ee96cb2d8c61e4a89866e04e433285e70dea38324f6cb6316e9277e7788c6d0cc6199434b85e7157231aa4dac1df16622a144f68c31151226d44ef4a8998620a045438b6516fe14f409c8a890ac12b4639785f70c852a262c58b6c93db077c59889ed15092a1e0bb912293db2dcc4f68c39080f04e4842432596be1d9c17b82b5006612d40758529064a101a542cb3103be0a042438a87150a2adc4cd8abd02ee24864908664950f077c5988a8718621944105908b0502121c5448ad11a7a268c33186651b0e1a5c2f38ab9133d34f61408e031b222a2a568c281090e2b5433186651b0e1a5c2f38ad115731cbc3214a878502121c55c8a891de234f45438acf02ee2672544ca8915a626846c8c1771d9d30c639487650ec62d7e17b8509056a00cc25a4b319966077c6c88b3116bd2d8e49e866496632cc4140848716c630c433186970c8e30dc81a8c2c9863121c61d903518612d8e6fc8b629c1f1be42b04b6396620a042438b631402198c34b864713f92d8e243828116622d8c09c86650bce1bd437b8e0d86be158c10b840f0c39382e08b853496c72cc4140848716c6382c55f86630d2e191c55d4e0b890e0a04701c5950cca1bbc39b4b638cca17bc3238ae29663121c7038e0316622d8a702c5c10bbd37461e58df29b27410453f4b5f9b22077c14084871b2638145af8e0b1de219946e889f69c173bc409c86650dea15848f7859518bd38167028e07987240d46174e059662380e4ff8df98b2a1cf26fbd2d30e712cc6598853d079604e42b085951be74a5459f4b31879631cc9338b309b27121c55c8d9316c5374637791ac96c7121c5b14dcf93fe499c4d74dcb8a7637162f480ca9b8304e44fc4dbb827236e60f481ac9ad31d146b44db38a7a36862f48d9d866a46426c8c1df1a9b1c4c39487650ec6142425a840908163532659cd911965366e2c7859917a1366639485c69b23142429483211b21365e2e387671f0936463b386ec99670c846594d4d8e523642659c1df1a9a0b3465984b507fa009c272852b127136461dc871099670b3425a802705360234659852b04ea046a6a6c1df096a009c16f808d053602a4659c3cf01dd2dde0f485de96c72b4c81a8ac8958b041481048538a76214a4f3cacf206a2b12333c71323b5077e33381de90cf3bc43318b790d2e2dda333c0b1036e46fc24e84a10316061c058866710ce0b7a333c08d0ccd219e433831f2299219e01280e50569199e102823113cd0a6638991e083bf32cc14c85b70e021c1c38581df1fa212742508281090e199c6cb8d910eca2d7c23386470b3a0a0442788671d4a2d8c5b38d4d169536466c88d9796ca36561408ea48ccf082c24e84a10502121c55e8abf08ce361c3218abb0d2e199a6c3c281090e3d725afcef116be3f546224b5f9de2))))) (q (q (q (ReplayFast.packedGroup 6 0x24c44d899d0a9616dc4f981a910a623fc4ce89f3090e42945ca8a2f012e131420f8b8e91ff024c44d899d0a9616dc4f9848714ca284434486b51c9631ec34a88fe94232ee44fb8175141630820d4c175090e283c4d28adf15322cc40f481a9057a15b420792309417025c78349f38126152c505873d0b0a27ca505c54b0ad6161439b90410e3a1ad41e58b349407217c2b549f396da15a24f3c40f0ad9275610b9278935f1a2c5af499d8d162d7c04949938d724102399c7330bc51ae62c2856a8ab3163c61740938caa1ae404986b507961562049c6550ca2264c35c80930d6a26bc243899d0d2a280a4d7c3cb0962171c38d8739187a31145918c330bd6225a4d6c3011c4126a62a18c3293271ae456086b5041e2aea35cc6510caa024c35a83cb0d72264c4d489ad190a2cfc6d98c72935b1ae435a91ad0e3a1c7c63049a98d6a31fc6b78c7693272b9c57089ad14fd2646820821d143924a629e88658a76315a35cc6510ece24a43448f6310ca024c494899307961ad45448487096a0ff44ce86950d7226448698a951be5264634487670e9e1c0c1e7922d0a5642ea432c0931322121c4328929133b1a2472549938d12365a4c8c48713cd24a60498487096212cc07685c71b3200cc384871b13221a2c15783c102ea264c8d68ecf1251264e6b68ecf0e6e31ba4c8c0931b2e12c249ac1f5037124a660d8dc114c123be212842317952206211855e90a7265c6e889f687db374451741df80ae11220d5c41d0b264bba049c48703be1d2c3a6868b0d0e1a2404986b5079606ac1f68559988e2c7c4d68c4e87db1ad41f685591c2e31122acc6b51c210fb655d8a75135a2b02049c1df0d121a1c345874d0e96121c35a81ab11de024c2ac83ed13fe083c4fc43ed930e309463f83ed14d9156642989a08127077c345868911de1d2c3a681ab0126264c4c886890d0e121c2ac89f71b82275a2acc3cb0d6a1a2444084870ab237044ce48ef91de24d42848928933b27544d689a88ab30f2c35a8687237615624c8c6b50d16121c4c8899714d223bc140889e932322044ce86b50d16121c778820f050223bc4c8499d8d0e1a2c8dd898e93271d2c3a6868903561ad4343868b090e264c4ce8ab31b822b7a4cec99d1b822aba4cec99d11de0a0469a49939c06283a0d5c7291b321d8c2578e5f081216dc1dd87108127077c1e586890d0e2204436868b090e024c09c899303564c24588499382720f2c50d8ef1050223a40ba83c31abe26ba049c74b0d6a1a243438993012637045578aac81270ebc0498e0693271ad4343868b0e96264c5058a0e93271a2c35a8e028357025c09c8487035605d426181ad0b6e23a40de810308120a0422b84af113e0b0c16284e725ea37720efc65113e6264c1e581df14a2392c34a86b5090e280e86988ff187d27ce4c98e4b0d2a1ad42438abd11fe2aea4c9c651132526be09c92951421264e3b3899f0796077c5018e4f1342264c4f98dcf135d393e72586950ece267c24386b521a637ce47f89f09407077c50184871c9e0f2c32a8139130e37ca727ce4b0d2a0f2c33390d31529392e3b38f88952b04e44c392951671280e35a8a0315c219541078ae694071d9c35a848714061cd4505c7290ec61a548698e0694070f0c1e586b5090e2a545018df915be2b8c59881e923d60ae41ef4a03941e282c4d68a029c930f7c16381a506c1391e2c78ab49c5f12740c688ef0b6e1c2c387908d0c3a0bdc26882af036a2d9401289388b6716cc3884e2d811e0b1a5b2c0a716c9148e19585229c4307741ef4e1d865a458270dc7290ec529465288b1f1b9e310270bd0d30d2a1d8c3948b231b9e295270ac21d06b5384670890d30d2a1d8c38d87389c2330fc58d89ad8e4a1ce22acc9f1135a17bc392833501961cdc2ac835c94374a5450d4e0795b22b7c2f787290ec61a5432f4aad95662ab439488650ec5024e5578093041e2b62557c20f155d380e1078a0a9ba3087493c4dcf843a46626e0c4251de2131415e884695b710247bc4a7d82ea16da049cef1084a434c17584c5108e025c04981ff22e6480a4cfc18d13371d3c38085b691d7025c1624853941a2b6c55883ed884a025c26241df8caa267c0ef88eb10a61ad41e183ed1582278c53e8ba287db266c1f68a7d13ba1c7439b8d838b1e27621f6cb9d0e3a0fb25cbc3351b21266e54790a513350fb639b83ed172d29f60f48e0707be0ccc1808dc106b526fe19082d8933f077c47583cb133e360c4df81391b9d26fe9478dd0933f077c47583c30d6a29f44cf89c11ade26fa4cfc1df10a623ac53e86b51c2a267c70189f71c1a275a701c3d906020b6410b85952079267e4cf89a494fb214c0ef8a7c952b2a646b78a9494fb0f0c1e586b5090e385453e89871c0529f67088595208242e453e4e158642239a703c1e9078205d47038f068ac704e42b14e039c2a2ee47018b949c2b07a47088139035a381e0478e0705b5384656f8ab31c0710942628e03246138362f592a49c0f0c041ee4e03842e023c16e4dc1842e0b624cfc20f133d214e32888529b23085c1ad4d7189fa14243764d3f8aa6064c2db4b11a52a2c42429c28103be23ac24383cb0cce1ad469f88531de235c4627820f188d35c67788d7113fe363459f4d718d6a1654778906d041e3702429c6b51a7e35c44298c409ae3) (ReplayFast.packedGroup 6 0x147443c858710c6297a43cc18d0bca17740ee85bf036a23a443c85b89243218c523491b984e31a42c3853b0abe1074602491794aa2e8c4318c50915f141c25748638612380a322c17f0796082c2598d510c8a17148208af115ea2bbc416c41d212519162e2904115e517160c68c6b0365150628985bf0bb914fe34a87628823163c603417f896605fc1058e4708222acc5558ac122862b5a208c17f0966082c1e58e470822218c29f9143208229c229fd04114e510460bf820b0796391c8208a7482ff0f2c259819d082222bc0bf8bf3166631cc4b0896314c2306c2c9841d0a32157c2b290930bca1774260853f0a8204ec0e0848b0b9a2484416417f841606743228d510a7a0ebc2b092ef026a04ec20e84171616246c48b8a411806414482485c502fe1f0c490c77904324662322c53d148e30945e78b17066a21ec6118645184e14841e1903b172922be2ca8921115e41042ca8b01083a416c2af48af924214f42ca83af25de4104213841d082e22bc4568b07142615848249051026a17140bf87c3207a08643bc49218b2a410450a8afb21722c4c3228b150a4240ec1e18af0884316fc35a44118416285c5918c3d17ba313c4a38a551296303c19a8519091e1304261842108220d741ad8219057a24840908e4d1a392c360ba81b0942f2c3450b85991d574a5c57e4a17a0822bf450b851921722c7432283c3164240ec5794b0d961a1bbc5e04ea9836606dc08480b69d47007c01984449d3f354439e4e9b886e187274ac53d10f535de34680ad1aed3a4e2c98b0a9c8f391c55585931581391e6998e469b3716645c244b3a5ee12cc3ac8d9a9d2302b40db4e578c4a4aea717c501093a136a6cdc68d1c5e23c2343c087011a034c070926e8967082c2598d51001624044bb891889674a4c97b820b0d0e10fc21b84b28b2f01942cb44b389661d4c72b4d519aa2366c7484e57805e155472b4e89811200ac5084a89822e42ea343c6870d1a082c2ce8e8901aa2a22744c68d04160f2c74485fb0c3a09cc13a8031079e05540b84e89a5ee1d4c3468b631d12021c0568e5709653a46619858d17b92a260738a890a6a136a747c5fd04521872744c70b0e1e155430e8189211939ee04784c69ceb14742908a9a9cdf42a493081b69cc7398c2cc858d1599398e5558e498b1e2a7a557c4b114ef141c2848a0a933b08dc1b345a78b4e1cda489c5ef0d2e19822d3c7210e3e29da288c1cd0365082e4ce820b0a96226c0c685cf1cc616ea105c99d0e2a14441058687133a10ec20783c3205a1cf45d88bbd177e178c5ca420b933a1c5410585118eca4bf2259ce8d006a0624508420b8d0e267421d820b0b7e12cc0ee81f324c206dc0ba89130b0a15ac29c8aaf07be14442d3830918e92abe7248aaf0b1e16648288bde92272674105843b0966077430dc5bf0bbd12ce0dc81b324c20614840420ba5261a1c4ce84390876110420783cb04163a3473d91fb09663a249308c6b0371082e105800b120a23d448985e3891e20e2288ca612256297a259c585133a10ec34383cb088210e4288835109660ef473d4511a52614440f99261036e062401a8e6f0cc5144694981b9036649840c480d5006912ce1e783cd133a159c2c2843b0d0e14b41e59293087212cc220840f0e2a009401783510bfa395c2f18e7b0e361d4c3ae846b02ea1d3c288861b245a08540f982450372023c39b8e750df20dc458b8b411616146c2634e8d86a20d4c01a4e8983e606e4083816c9cff1bdc330499da38a267273cc7210e3e2bd2737d0411cdd26762b6899d0d0e0f0c3878e110ade161473d81751cf139ee0db8a112152007c05b4e798a721cf473a8bbd1cf22ec273ac3d91cea39e463a830914c139e6824912b182d39d6644830914d939ce2e090509cdf1cdc1ec871f16560c2450c499d8e1e1c2c3469195133a42325b1cb6309c52676346854d0d0e267425a90951cdb138c50ec10d0a692676044870b0d1a46540738a1d09c602b44ce4e6985de0aba732c0ed0ba52876044868d0ada1c2c8ca854f0a9a12d427e8a1d23411a1e38a86871fa1398e21d83fd095d395e38a83510bfa1c42729c05f21f5394628e851917e1393e2c685de9c97146451f4e498b1e16645e14e218a3a1b3270dc5390ad9385e34b86cc9c23166c2b74e0786123922162c2c5011e06da701c3df1be707740d94dc18aba1cf26d9c5850bb9366634a86ce87db0c241f64d978a3a025c2614d6f86121b426afc3090d9d34d61848c778a3a1b4a630c21d23d5178e39785e2987f14746954b5f87fa12ca598d199167d2c7e0ba85aa94171d9470d499d845240fa47fc40f10be15ba049c8ff0126267209bc7271b89024e32a83c30126226c09b88ff0e2e1d9c982854b0b6e05d458f8c2513fe282c5de4b1fa39625442c28f1b0b8d282e5058a6c962314648fa4ae194da373c59f4aaf8b1e16645f241378caa04da556c21d03512a565998a7f9b9e2982528d03518bd28760568a1b887a1392508c3c105ee0aba09bc13711fe26764ce809293e714642ee499d89660ff4204856c91ff024c429c7171fa50fb60f483de8353279c308413787861944049889b133a152c2db89f3035223fc508885307da121c2a585b7096e05d41d790d31de20bac7838d5f026e15ac2b68585081e34ac91880f9043a480c892809c9423)) (q (ReplayFast.packedGroup 6 0x1d84474489d9de62272780c5211ca22f1277cc41d0b26407a779c685054602c411982dc9ddf029416d4eeb8eba1c42774c68520fd227615185f90d0a19ec33b8509113a12b2773cb6d0add3b9610b8ee3881e184a2acc5950ab13b56265874e9d9747ec0d94875801621d2725c2811c953b260c685ba9cc70afc22a4e4b890e19926c9c217246131561fd846a93db14f44f64c2b8736452a598cedd06c526a621289a8965317ac7254b1b8bd64522556ca6f043a2ba2503cc67127630924d4c423179d229621288a4932347ac5dd48a588462f123a3c5eb01950b1629e89a882ff1a5c5984025858a1d1c0bf802518fe22942c78c5a914b0094162817f18b605fc3a382c5004a25dc63f4025879600940bf82c51faa2c6c2cc8be0804b0f0c01245a78b823b548954025858a1d1c0bf8a6514ea00946378adf18be150c62a4025804a152c50342c5858a1c3c01286b9058a169c4528aad06960ccc4c8835a955b22942d3874714da0094162870f145522962d382c5068a1d1c573834b1b25225e0fa8c2a8b4f009444b85eb058a0d2c38785a7155a3b8c2c785991469169e44b82c506960d143a38e630b4d225e1e18747114a17ac162834b1652287c52f87271d92225c5304ec9804a1c3c503c89b031a16ec2e78a069653229401285eb058a1c3c5564a078ada06dc2688950914b009416283450e1e1d1c45488a51d922b5c44d818d0b76173c503895094b710d42b642c59dce0b14772858f1d96296c6e783cb16513b9e1628ee50b32163c7658025146a161410e860b24613b9639e82c49dc725dc8208a189dbf38448954ecb9d96285c3a38e629d970f2c1628a170b4d2ad62c78595185128ae10e8a2a8a7f16fc29f4a2b86b61bdc0d442c587860f2c162460b881e15ba162ca2b0e8e285c764860b02ea0b12305c59f156a3b2c10e8a5f0a86182a55ac6f50bd62ad46334ecb8b3e466476542c58e8e285c5158ec907820a0416285eb24f2087450f8b1314bd0b161628a6c9d93009438b874715ce283c54c8acd0b82150c8288ab31fa62ba454ad1d7155528ae1e58747142e3b7c515818d1d9128ae012874714562a5276fc0250e8e2b5c0c68a2b8e2e152c44d875f14553b76113823500693b6e2df8ed9890e1692615c3a72295219e34484e4804b3b640bf802510ce0f2c2ca8b1ba08225dc5924867879630ac4338b1a9db300943a3817f188a0f0c0bf87471db22b7c5328c7f0b8a31bc29e8c5597720f2c59c922b066a320443d8c548b8b17145dc4ed982fe1d1c76d8c6f18be0d1489581751db13b6e1a2818d1db342341b34ed789d21dea764ca9515ad3a4640a878e966349e436782b916c91fb617187ec956b182c2f5912b18e5182e74a8ec8804b2ad46fc8ab514ea1d1c0128e910c16161c6338a5f043a48c42ae83608c171d1c74883cb152a3b5c97785eb0c162cc276bca950a7a3b5c8cc8e95043a297a76bcb2d1d96170476ac1751be6177a748cacd15ae34cc2e085df24662b860ee8e10804b2ad453a874707963b54570874714ea2ad476a83cb0bd6009410e8a5f1d12287a012c747031a0f2c55a884723322c5c45f88bb004a1c3c74885ba9dab0f2c5408acd1a662b9c393853b0bd6157c37d8425066600945594ab58e8e29d476a873d0b1e2ad46178dd1149100960c680249dab2954560821d079646645914ecb965a3b268958b329d8b10942118bcc9d8714042e94a07831a152c01285bb11ba281a748c18d09423a447464eb98a9628b2162c21d05893a5619a91489d130cd4725c72722d138460ba81b2980f164c85f4b3d8b821602590c58712752a4e28e85e494d717042d24a2d8b3615aa515d25b1421281e2508e8c8e8f0f0c60387650e261d3c34483cb0e5205fc8558ec3140e28ac5168b3718fa31b419a83ad0e8e19342cd8c791d2a310a516c7290eca28b410e8a6b147e0eb43a3859b1c46294a516d199167a2c24708923108462c82515c17f0e260f2c60387650e9e42ac7618a07145628b49158e4b147128b65c58bb50a421b3434b864d176528ae5158a2d1526392e29087290eca1b3434a8a0b0b7e17742c291ce952728dc51e8a13066a3844519853d10f6193451d4a2d861247546e88e4a94573af45168e111455281e3448a0715aa2b9456e8aa91c22380c55f4a07940e2a4c9158a08940f3a249158a0d1d7238445034e89952e38447444ec38eca1c4c3a7818d1d6a009438785bb22ca023426985bf0ba20f340da92e103e603ba75fc5c10bb928ae5168a2b14513af610e8ebb86b61bdc3074eb9941a28147118a089457289c7118a2a9d132a3454b8a931c462a3a5b2c5eb0cc1009675a8e8914220f0401282f7079e2d940774eb58b9e12742dc4eb38a0e174a757c0330aa93ab60c692829c232db47084e4d891e1302725cb07147a373c5534e038b26108c9774c0782fe1d943898655162b1a4c3a74b13866a150c8a4417f94ea05fa57ac6950b7e282a578c50f0ba529d61a28a1694e7121c8614a1787420d9250ad0d71015258628e8e4a9243161c2c98be69237147428c8bda922f01540db48798b820a1a322c51d0da112ce1998d90860f1a5c6af430382ce06ca105c307060603420bfc6530786082c259817f0ca206343228917123624845ca8bab0a3a161c43c4921896605fc0c6820b0ca2191448b891b1242) (q (ReplayFast.packedGroup 6 0x21c0458089012e389c6fd848f02ee234298fc43b1f753e56043808b1f294aae00d802b25554c76043808b22514aae1908242a4fb161c14351c785162d92437d1c710dd3826046808b255537fe043808b24f90a16278828481bf1a3434340dd9bfe382203ec0df01ba01f41ea51c7811602248e3515792fe455c0c1531b806600c41aa46678d16199a98cc43b1a5e3fa298ac0310aa24c4e2dd91e10b69286e054869105ba0b7c14f8119143600d2988c4350942342a987c08b011a20826bdc68f088235ea986c2a306de0b7408580b48bfb17f41158fe882670cec099835ca60f1c5437f86fd0e26195c1318642a25b44b441e52fba5f62b02980c479199d4bfe5658521153d4bf623c8d08a5f7109455952f18b6241a2975c0ff01fa33ca0a5c11f02954b9e49e860ca2b301d48ac9106a5cb133408684fd0a613aae7558bdc99ef0bb41728cf6a5b707f4969c2e5049d4b4605482dea59f09cc64b52cd8fbe1ff2965c4d108954b2626a8e5c9cab03e488384bb1ca94b1612d827e908303fc42052c38e261c5c38c8bdd15564afe09c89d2a57b4af46828cf908f609f464c52bd88e6120467d827d19354ade38987171aa135b638c87130e2e391c38a8f21043a35b462252b18e2a1c5c8d150eb809243aa94fc5ff25331aec33b5291814a0b7a947c30120054a0e145902aa4ef0a7c1e051af803e46ba937c0fd226d496e21d8568a4b31aec5055253894a23c2399c34d0e650c3e18791369f633e3c5054f7f87ea1254958842e9bfb01347d845b38b660f022f6c5ff1efd088e92c92531bf9002615f801500121f6c3c8877f1a36088c2f684190c190e361c681788d5b1ab47004f7d81160be47be5259834a37f2492c4f91249495e07980709cc30be415a4e5b89fe11b2704cde71cc2068472d4dfd9c12067c6fe525383463bb2927c33706bd492601c8098a48f048c0a4522982460602909d25d0559483e0e983bd0fd5482e4e3897713a5482628392a6a07b06fc81e52078b3e065a901c61922e544ee92e9098861f44ec187520187ee13c423151fd8e421c7c57f51e5832a476e00e91daa3c307540ca51db8062111a8ecc03300620d548cf51d581060b8c15c90caa35b187c0fe824ea353201c3cc51a59d62118c007c00f002a1f828d0c3fd115d434634090d08d5713ec35551958d9a133c86951938e960b628c5c7b70ef215147ab5185894a16ea8c0c0fd259e01c28bec4e90a4d45ce02b8242a2d33c941b251678e1616dc2dd840b115d458628384ac9ae31a0c14c46b19ae21ac433a51198a5644621c5c38b215d456e1c58178a00717ac801860ea297015c7ae51498b423bda8a2c2a905360092878c1c90112045c878514383920652897c10522b501ce02e80728ff30414188852710521fe2892c03b0242067c07d81811e6201c288fc1c70aea3d5a889c4f7256d442e2758579256d441e27883f708c143f609081bd0301084e15882ad042619d287dc1270f9143d601d920ea1d70fcc239855d0859436e0898f1aa1a317e433b50c78b82430e28e85e0a1771abc33b50ad8b36466a833c06700ca419a854c68b20fd425e2ff893ea11b1c1c3af9164a103047c2a38582a0eb121c33a506d8ce212ba833c1f502d541960bb912aa09b4c1401245818a76160281ec0fb03da444c0385031842e47aa814cf990afe3e82813c70d0e0a0e2280ecd810c4a3692002c57f0009403e19e8370a0072d9410b828105b13fb63478d2f0c3924fe342893e87f301041fc4d2185ce34827bfc67f1efd3fae0588d0a9afb1a446be4fe98d1a4652373c1db0dcd346e07b8d1a92471a0c4914cc581ea33123f9c7650fe5092e030824a891302142444fe7810a4a42694c1bf1ead210623f803f00e10016694847920f6210400980052451013e02790ac9fc73c941d247f38e521fca7ebc6950d993f460aa834906c93df608b911e8d6f1adc7be4fcf893a16d27e6c3c9078e03ba7e5c677110a190a7ddc087011a138a7dbc089011a16ea7dad1dd201a136a7d9c15107113ec608380b69f5b05940dc4f318f821e1231fc63f0e213c4e7468f129d273cc47494f1f88823c7a7d5c54b0a9e4302789d03f1e2600d27d4c1c921813e9e0c581b69f4b0d3c8604f93887613927c4c2b907b12c360ee8b0c9f0310e42a6856c9eff1ab433b4f658112022c1e048519f6a21447b24a87950e0ab27aec08d1eb93de60f981b891d3062c4744f7185de0bcc33b4f6d85de0ab268cc0451a313dae1a283649ecf074c8604f638516448a7b0c34523c53d761fe80349eb303b41564f57823e05227a9c2f705693d467958a0e9e9f19741494f4d881212b2798c5991e613d0e2bf92529e7f128426d4d9f9b3e3f8c23a8fe69e7b22bc2dd4865858a219461e4f39830e16da789cf13031204c40ad81b29e632bf42ca8b0a9e5b0fec7924f2b95160a2c5734f298cf61acc1564f278b2a28ca792c347069200d278fc439120d0d361a68f1e9e4701548d24f219482164c52a4f1f869e00d278dc5010a5d3c5e03093109e2b16fc2da4907920e0d9c1a380348a23061c2884f13a07e15aa786c1b9036e07bc8604e3b816213826d5cdab08aa38ea749ce931645366e6cd8b8f0b262e8a6cdc5951b353be62b5816703712dbe0f98b6e9de7146477c48e98aa616da44ec5f90d0a0a8c33b889d031a) (ReplayFast.packedGroup 6 0x189499e864189ce118c41f84772696345231fc1271bae020400284e7018e377403080d121c61e6c40f83791be21e7c406811d005e37a431e82b5075e060c6f7850b1bce18941fb815d08c518f66f48df109ce020400280610f36207c3cf880d0f461ffc32c892d0c7616846f7850b0a02379c6f5862507ee1a94231851b092918ee2738031003a126424b83f5096e111c6f2437989ce0474017850d0a1e14246f38def1bd216840c183f706f10df624c83f706f918d62db84b486fb4ab46f343238cda09963ad871084bf008c014837701e24db407785031bd5031e9a1812b025200bc653825b018e379c31e86410e21031e653812b025200bc12d80c71be2049c6eb80050646099468a935504be07146f785011bd6098c999437989320ebc408425f994e031c1328d151be213e4031808104bd0c8e9af802900460ddc07780f1194e04ac094802f04b6031c6f884f900c6049c6eb8081000a0c8c12fc25f21c90c8e014802306ee03bc0e281bd1bde376491392432665001617083231be200bc00283790c6a096a1bcc37900090c8e9ae8004819f11e49b140c78c7618fa002c0c105c20474018801d004600a401783771bba0bb417282e91be237846ef80c721b2345400283af1d1a0ef46eb80cf055e20d418b8ddb0ec21b1c6f783230aa612d46f491371e62060a191cca70c55033e6ee82ed1be2033c164c7611bdd033e6ee82e91bbe0bb46f886711bd2196400283bd1bae0ebc067811d006216840c187c7103e12641fb845b1bcd00166ee82e51bc20ddc01482e1018e436468a80231a2e3764077837d1bd60ba46ef82ed1be2033c0608031005e329c15a909906460f541a787610cde1aec6f7812b255a37540028de6818f37741768df10a1237a42868de707ee143c6f782e91bbe0b946f080c9018e0b8408e802f0d7e0abc15a82c9075e0ef46ed8dd703fa060c3e18779007a4d8a1bec2ed1be20ddc281837c8cdf1d743378710a6e31d8c3828674a6df071c0e08dd51cb23762908c0fb00e13d3e1758f4e86ef07346ec83771bd6076c908536d81fe4d8a908c5d91bdd3c5e2388f3a86ef4d8c9978ddd00c206ec0e681d303b637646eb8def01f6020478b8de706ee378c13c8ec71bc23794172803f21c90dde27d84f306ed3c5e0e98dd7010207346ec80fb03b637bc0eb8dd524224cbc6ee81bb09ee15fc1f58f1720f637843c4913704de376a9b5c6dd0a694da692e82b4a6cf03f49b15365a362379a9b1d3291a294d861338ddca6bf099468a535581fa4d529aec2e726a94d6e0eb815484bf00f412f41478af2051c6f681bf02ce37629acc3951bc54d5e27483f509294d561318de084cb09946f153539bc2421e13c8de29e670bfc22d850d005a03ba562c6cb020a0b8417d82f71bba377c9a08ddb128a421c188430f8d962b12148c2e305720c3c7998290a2a315fc9a6425f9bc6097c6ed48118cb20ad2138c2711bb50526407881120f643540a48011049d4366032811101dd030e061837f02a639660ac8de286ff05846f140c382be030a1bec2e505d237848a88dde8187055c1be80c31bd50df627584e909de379c1bbcde91be218cc8ee415386f605ca061c15102a6030c089816c8187054c033836b1bda329c72c8d1502e60df41bf83771bba030c6f3806f20a9030e06180cf09ce11ec27884f91bd237c404680ef05f2377c101824d21b201da9a2c40320a948168cf920482d30b942758063020a143c2848def1bd202149a28dd903821e7c406935308ee05a46f65353a20e15fc2b98dd52697057c6f65345810a13ac0319347268a20343cf81c726954d469a38de1020a00f403887830fbe4ccc6f8850f0a1237bc6f491070afe15cc6ea934f82b637b29a6c1551ba94d1688393452697055c6ea53458af24d129a4c0ff00e14d1e23c84771a2a4d160b28dec86230ae4188534386fa378a1bcc3791bc51a8e1dc80db05ee0b2441a83310cb21afc36486a31be14c2e041930aa657377c839d1f91bad350e02b8ca7037607040df81bd1bde37546eb850100ce022409385d323f61d7c2d7838320e64caa001c25121da437c0018d42a6834cec99a533f8c4a13e440687dd08c64cf600a805a82d305a46f1533b820a0bb423c8924a67316c4845533785ca01843f087a3219207ec10187ff056e377c35291f7213219641dc8a10a66b3454138c2711bc51526001800d0a914cce6f082e7020a11e449293319bba4cbe1338de282bb378c0ae81611a2a11ec6f6532da65a05646ec532d837a47ec6eb532ba33e00d2994c27d1bc539660ae8de28c6318941f984f908c918ae318862a9b9b02940dc46b78ece03bc35b85c70a021bb26dbcdcd1b6e11e480f4dcd88e211d46e6422384463962993c0fb03d94c965d189c102722a6274bd3251d2e12f46f55325897e12e46f4482581fe20948be47878f0e31ea97ed2fd1a2149b6079926ca597015438a871707fa4b2a8bec4b922f94aae95582dc829f070c83d90e3029217040c04131829e04c2893d1270a4d4ac602a92b0a647004c230532183a60f0298fcf4d095a4c6c388529d883e47d2946c12d0329389e3cb91ee9bf7007c660c033089121c62f7928c82db05cc660816c90af215c43848ed85163dd2472c08d01160c2a470c59525392306346931e90af215c47688e511c22304468c28b011a)))) (q (q (ReplayFast.packedGroup 6 0x37aa0a3c14508de37740068de7028e0bfc6f8862505e20bdc6f08ddf158a25146f587e3102649543188de920ae37920a3c379029a375c0a48def0b6237a42cf814508de37740068de70c4a453c32e82f71bbd05160a48def028a4db49b38deb0c4237820a2c00d1bce031c6ea846f1bba05246f7814d1bae0474011802904e206fc0a28dd926521d8468a82771be237a431283f706fa39046f5883f101e41ec0a38de286fb03640769069078e062c6a5427188de37740068de704e20bc417b82ff1bc2377c6f880830406395a138c27106fa189c6f84271818e3754138836b001a379c02f80050f3e444431d846f1bba05346eb80c71baa017c002802f26161f846ef81fd077a47dc8fc8ddb247a0adc1eb90cb1bc118ee22c807726c509c60a48def04e211bc6ee800d1bce001431290ed0c4f00346f3846f1bba189434a81491bde05346eb8031010602144938ddf1bd2141c2d884b50ce62ae2237c2fb029237bc0a68dd7025e04b40178ca70ebe1c44317935904b509de28392f084d7008c014837701e24db407785011bd5097e8fc87691c79052699881491bb211bc6f0800d1bce097c6f88625018e37540028de304d603ec13b426b838e15fc007414988de3784178800d1bce097c6f88625018e37540e3857f029a375c002802304d64db46f590f11bd205244bf425f88de37840638dd5038e00346f3857f000a0474179825f21de0df60a68dd7006200bc04180851bbe0df46f4427784ee34522bdc625001d11be9b3826b818e37540e3800d1bce15fc0a68dd7000a00c4017800f0c4a37c41358083010a377c6f482f906fb142433882b5032612d2135c0c71baa00140e3800d1bce15fc08e90ee801f3ac40078464829b053413542718ec237c20a6c14d1be2031c6ea8081001a379c002802300520ddc179825f04e203bc08c8deb09d63d0c1644271829a37c40638dd5038602040068de700be001427385090a1e140c3cd8de91bde37ac409837c84d705346f880c71baa070c040800d1bce017c0028de126ce09ac3cd881304e2142428785031bd237bc6f5837d87ee15fc067846084e337849b380c71baa070c002808100be09ac3cd882f029a37c43b08def001a379c0638dd50afe05346f881c30062329c3ab85cd0b3e16846f48f5b096909ae0a68df1001a379c27b82c8829b4cbc6ee80c71baa070c0068de7000a189427c863b001a379c9978ddd0c4a031c6ea811d004600a41bb814d04d603c49b6936701de37ac6f0850109fa378c6f78de907c247248ab426b801a379c27c932f1bba031c6ea81c30102017c00287a321aa09ac6f0827100b63454189c00721c909ae0638dd5265e37746f1800d1bce13e40e180050102017c3d190d50c4a09ac95a8dda829b00346f384f9265e377431280c71baa070c040800506d643b40068de7018e375408e802300520ddc078936d01de37ac28084fd1bde05346f4400d8af6003431c8ddc801b031c6ea8031001a071c7188dee801b00c401480c71baa11bc002857b0c3e189c31d836b06ee378c0068de107c20f544218deb26da017c9858ddf23f2375c04087e10f4607f43ff8ddb0d46119a006c03108b600149b386270af6187c9858ddf08de0dac6f88313266e003404083d720e50c4e6f880310d960df2006d367266e0c4c00693030fe918ee17882f71bc2377c9b3930a8c4f00c427384668c43008c0148f8e8af700c4235446f806211ac237850b1bde031c6ea84e7038e13fc6f5936d000a14146f4808500be1e8c86a861f0c7209446ee446f8062119a0aec071000e0932063c0c702ba0de617f8df082bb031c0ae82f11bc105760ae8ddd05f6031a138d3670c4a4bd4138415d8062057427784f91bd641546f3415da6ce0de403081271bae0204002879f018e03b401884671bce057499f4379818e03b406c81271bae04ac09480050062008c01480bf038a06f46f78dd91f0e4ca417d8df11a2a37741bc8de7124a11ec9a74379994e11ba063c12b025200c46538379018e379c237d07908dd0df682a8dea863737a430f91dc818f0c6c6f8802900460ddc1bc80ef01e2031c6ee81271bae001431284f90af637640de837c8af703c4994922707634d1c4928d1486fb05748d24183875e060a18dc02900460ddc1bc80ef01e2031c6ee8061024e375c040812b0252001408e8031005e329c3ae87610e2237bc0e2837b1bd213cc92885a101a21e8c3cd87f121c6435440f8183075e0df415a8ddf2616443c30f836b0d8e0f5436483d706360c4c6f0437d8cb217fc1be437b8cda18d21bcc0c71bba0dec1bc8ddf0406139c03081271bae02040958005023a0ddc1d88de70a1614142868def0b7a37a46f881c50b4219743d1879b0c7a45e48a090d5103e443c31d896924d62b4a1d8c63f1bd6031c6ee837b06f2377c10184e700c2049c6eb8081000a04743208df10a1e14246f78de9038a033c068879f0fc2438c40686210c4e060c88383b10af5190610184e7024e375c002805b0c4a1f8c9858813038a19046f783f70a0e37a231fc37b06f2377c27380db018e37740938dd7000a00a427f87e50a02379c6f88def0c4a0714985437ba652345407e935286f30de46f1837b26590de627380c71bba01840938dd70102001406887a30f3e1e6c87190d5101a207c1bc8df10c7e141427e8de71bd6) (q (ReplayFast.packedGroup 6 0x1f8614589128f9f0e8c8f347c7883e131a3d1c68b12e91dce1c890ae8d5301bc23546a5a3a20d9a351cf011ca23062336c67b05ba142495446418d06370a159c033055a0acc17c84528c7f12948ae463d8c0a092a31dc04501ea068490e81808c630ef43a1462787420da2310c68505460b720b1c6b302c516a634882de847708ec8e1457b8d9a434c25c895e8a9329bc28e8a4689f713f426684b0892f0234283924088df0754759445f86963e92226c4591f790f866db847f1b7d0dfe2ff85f90cad0dde24785a886bf0cdc10e8f63051611340d1835e86371a3c30e43138ede49d2188c7ab027d0b262c5893a85233b2c0b5426b842e3b8c2b6424d8d0a0a8c33d424b894a445a0b4c0b301b2043429b82ae82bb00d481f8a5a82a71a0c3488024829b1d2c066c4db09c6043405940c58d2238ea061c2ff248901ce080815c80470fd490f400d80aa3d72003c49f000b1a0c7004003a662378c00182e504f23782001c003000a37a400380c2800b13d42798004800f13e427b8005859237c2001d331000e375400180f101b24ca468a800506ee01cc6ed81fd018a1e0c3c4911b21be1f3c126836b1bc600346f082911bbe008c1eb83e31bb206fc99390e7033a02040a64023a65234541bb80731bb607f400180f101b203143c190df049a0dac88d800d1bc20a446ef824f000e375401191f90496070c6eb40c580e6376c9948d15007a000c078917e80e709cc6f14023800e375400180f1265234540418081018a377c6eb884d21b900360038dd5000603c49948d15022a37640df90dd1bc60dac1f0800d01060204995400d800e375400181151bb206fc08c8deb01e2036c9948d1500ba20cc8728783007e01dc6f2847926c9001e1bf800506ee05540019329000e489c0a94007800a0ddc0aa80032652001c6f0811502a5001e994851300060c0472c811a8007000c6f38073000e142c9b78dee800f000c6f39353265e377403980071baa0ddc0e18dd7011201ac0e38def1f0e37c40118deb0d9648646ef82e526ce03343c587f70622378c1398dda800f008c6f5800d0006379c0359353265e377417293291a2a00141bb815506d603343c190df221e09341288ddf000e187c04591dd08d203bc6f48de505f205a46f840cd804637ac0018de72652345442091b11bc901ce0118deb001a000c6f39353265e377417293291a2a4d9c0668de5007e11fc0398549010a0c6a066c0031bce0fec0018de708ce000c6f385051bd20214235861f0625008e13580031bce117c0668de91be2000c6f384ff06ee01ac23792191bbe19749978ddd040600349a982e5000a25143ed87e32212205c3fd82970d4a0ebc3648531096e125c2cf817b004511be0668de9010a0c4c0018de708bf187c72d4313801a4d4c9978ddd05ca4ca468a936700ba0c4a066c003018741c46f3400d8006379c0068df109ea41c46f4400d818637bc0018de700d600347c340c38006379c035837709da13ec2798deb1be237a417f90f2805318cc91f4003800a0ddc00180cd08de030c0aa4003800a0ddc22f836b269a000c9948d1526a64cbc6ee82e5005237ac2bd93670ee611ec6f681bf1bb2059c6f1445fa65e37740148deb0af64ca468a935305ca09443f187fb00064d9c1358df10ee611d46f2847b1bda117c6ed8d431bb2056c6ea81c71bde433436486a880074cbc6ee80291bd615ec9a982e5265234549b3800506ee11bc0aa836b000515ee312857a88df00a46f5846f0af709ac6f8446f88de187c9948d1526a64cbc6ee8dd5005237ac172936706ee249427c857b00164c2c2bf8ddf1bde140490c446fa6a64cbc6ee82e5265234549b3805d08de37c431284f9124e0c4e18987e088df00a41358dea8053113c9a9932f1bba0b949948d1526ce0ddc99d802908f213ac6f886211bbe022c17c80ef00ce3754313884908dd18869978ddd265234549a9933b1be2113c01482ff0c42189c6ea91970112375c0e282c88c4f071c1644621a65e377404184eb2652345423c935305ca4d9c237c05d10661e0c03b43b185c60c421bec4c90a610de63ff86a882d3144c23f8e97104a0fd49a486970f06205424a415d85ce1e7a067c4eb08e24632014cde71bba00a46ed81691be24cec9b1402985ca018c9b684e7000a0ddc9a08df10a12143c6f48def010a0fdc06780290f4620cc3cf90d50f062034230915106d6057499a40298382071c6ec8dd5265200a468a910710261e3403b416985ca0c042848de90a1e37bc067808526da139c0b48d15007a4d4403981c11bb10c8e2fc861c84e3437c3c1913684d7378c9b090871bc2378c0a48dd926ce1b5c1bb806105ca09f41398d151bb607f422f913706d61e0c88d90df049e0bfc30f8761052237bc6ef800f109e37a20a6d24b1bad052608b81478dae05162818534818f0fec22d40298ae64d3a011d0c11bad003e0e09250801b0014015801b005a02346f484f11bce18cc9574005994e00c40068de7029a375c096812f000a139c27c84f709e237c46f78de90b620c8c25a4005800a37c40a482c8800b051c0a48def004605346eb80291bc245c46f5800d1bce11bc6ee862504d605140638dd5000a003c0df8dd926520ec2014c00d1bce11bc6ee8625029237bc0a3826b028a031c6ea8005004600a400781bf1bb24ca47208d152676) (ReplayFast.packedGroup 6 0x19c1ab90af06d20d9493483490f523f74886923d04ba38e47e08f9d0082068c10180610f7e0fc476e47bf824202048af877c8f530da411783650f961c2438783691d0e02f47b58d0f1e1204841ab8cff0f5244ec71c8fc10082068c07b82bb0f7d1f2e3e58369045e1ea23e5c369045e1f2c7b588351fba09740e683e705e20f541a18731071120d67b58835040a426241ace391d0e1f2c05e8f6b06ae3f0441a81a31e12450c0968364906b0aec07b8e8700823b4408f87be8f5302f402987a901651f2e7438ed11e9602f47b5835706d20d9438787090f9638e402987a9045e02ca3e5c1bf023e01040d280f5027a1f2c3d5879301320adc87283d88f5302f40848f4b1d0e041c6d4803b02163f740788f6b06ae1ea47688d0f1e1204840cf81bd027a1f2c3d683d70f12461c41a8f9c8f5304247a58e87020e36a401d80f101ae03640df8e87023e3dac1ab90af06ca33f4784819f1ce21f2a228c03b01f645fa05ec36904ea0d941a48369033a3dac74383571b52017401d87a91da2047c09e87a70f5a1e248bf807508a202f4079800b1fba38e491e825d010e3f047ce90e71db91ea685791fb215e3dac93480671d0e3c240908081007601741b2834906d2081c0ce8357027a1e9c3d480f301fa38e47ee805304ba48f401a8f9d1f82439e1f892728f533a1c1ab803b033a3c2409087a90279439608f80f7008233fc09e87ab0f26026415d913b1f81437604182e30f3d436608c8534a1ab0a8c86850bb8e1e15342a78edd06cd42c63a1856a86db13841b684daa10f02c43488b62a0e708cc18d50698b7618042838950a033103c70d500f8e0e1d8a7d7c84d0c853e962c685430b8242c27adc6950c813d0e07b90ee9e5b148470b4f2983aa066278bcd1b21ee4402780c5bf16ed3b8e35d8e009d97179c76545f78bee0c6a765c40f06353b1628484ac9d73015c30c91a2844b089411880349d6714f46bf4d53883a14642c985650bca06942634c138846353a608d1db26252cf66a98a00928340dc12d82fd21a11a8e38487030e1e4da2242c12926b5113e38b8fe086eb0dd4035846720e2142c235845b0b361c24387844f0d6a26d471e845f0e962374700856d081e110402a85850d462504242871f13e7150c59e4485890a304c4af8c10890b1464242494193e6305c5d589410a3234ac0ee81b913d127ce2e089f3217e309a351c6a318062fa44a18bce8d471614351897717c91a8e4af8bc712862f821bac06b08ce142c22d87090e1e26d422f88dd20e2119c2858fb901d6036c076846b08b61c24387806b0d6a26d471e874b0ada117c207844106e9117e07580ed01c23a341a683d486eb166c223805700a20154351845f06ea0e0c0db81f902d51a8e2c283d507720eec16e81b70d461cf44f78a6123ea306a399c1510e6537262ff8dc89c7746cc71d4eb1837a449274bc4a126293966277912e8d6319fc3584e5789e24bca6f5c4b926ad010e08c80429bd31dbc3d1483f80ca20fa6f0c4eb1e2d36f63489274906b0e1441a4db7874221826dac03924ad36c62b991129b17067c87e4d858cfe42ea356c67f0d59066e0e8819a9a3b0434964404f80ca013a572c67f1e511cae3958d8a95a741c476384e0919b19d433d850d11992b260848e5c957b4a6c6c28d1c848f0424123446f8b6211ba558c1c3248d2a9e15d9248952f01541fe84d1088d0df627e837c94e70be4338896690ff1c1c43f43e187c236dc23d847708e636d21f0c3e114e6120423e8dbc94e740642418db087c30f8480d4a0da5c640024d0c5dd14e616921d5cac91bd62a9c6f483ab1562268455e841d1bc1268632a83ab154e2b245588ae50a3a25a475c8ad287572a9c4d08de907562a5c32a8ae50a42179481d81dd23e228326f0cde10abd38ee8258024934319544d08aa707562a5c5728de91ac50e5e2cd83969bd32b241d68e3a95cf14844b445918b0a427a1d5cde915ce1ca43b48ac90b222b941d58e3b154e14fe29086cd0a7e1772728c7152541171e2e785c69c7716142c7919b15cd37c60ba85ba9bdf1dbc4ba4deda2be03426f5cfd515cd37a67ea8ac89bcf17dc7f44de58e2a4b5a6f1c69112e9378629d8ac8907748ac807883b2071377620791f48b2337742c88ac89bbb19546ee8ae68b2319545738591154d377e1fe92e89bbb25dc56443e187c2408a6edc68f063a239a660ccc10485069e09c81a68eff1a34250843709c504ce03f805d01e63eba021c50326d500260fe8061057e010c03f87db00121e443bf877522ea04cc1104dd98ba2074c2dc47eb81de173c35f85b90b6a1fac38583c3079647e433e4dd78b9e1afc4da4dd5812e0b1a6e4c6bb1c0219f43428884842b0aac10a4dc384fe0bee17d825a9b7f17a495248558e5221526a1cdfd02d5345636985db07bd0c8e3408322945b28b42ca8a490b0e297a653c40f123d29262c292d4945b28cc2c9858d1491224e516859b11253066022842d2352026a606c24b0e164612562ca2d0b360eb4449430b8f760c2a4bfcec517b6107c60649698b1a3afa0b4c5f904961a341918923040a014c1668168928b01ac796402389ea008a492c08f05762142426c06f08cd212617d8fda907f043c49c483583ae0bec1ea482f89fa12b2412c12121e9204627992208ff7014c0db47f19b92441a142c0850509))) (q (ReplayFast.packedGroup 6 0x417e892905f17d544968929141084a1d948979156a28329dc256840b0e521d943898bf9225e28e49158b8b22820f1498f512596a23aae6df8b528cdf168c82e866f179e2f0487e871d0e422f2457d85ff0d76096455c466f8b46417432b85ff0d762ae412c866f17a62fcc9338b008cdf1aec2ff8ab904b23aac29e85ff0d762ae412c866f084a419e6a8855e8cdf2fec9338b028b4719bc88691250eca44bc01b8bcd14622f242d18b83178e47ac10b821d07520da454d45a3978e357c8f58695042e087433e9171153500de8868765225e419c8868659229e457c5a58bdb146648ac5c28bd723d6085c10e83a9153a0d8c1e28333068e2bf417d8725076a00dc2d191eca2e30e8c3868362a2bf10948abd157123e28ec9768aa4a2af4bbc2c291518746466a8a7c72914722fe49158b8b213e161443c8be0a2830f141cf8b03067a45028a1c6bf141545061da836902ee08d475489caa25f1c4c1105129923e2d4a892c66f0cae44362ff86bb0cf944265e7820f179143f639b858b1785425e5ea8bfb17ea410e8218be0a0cf2fac5e9905f97da229448f4fa997ba35661078bd690eb12e47eb466f85ee19bc3a6868520be484a337c2f710ea0ab410982110d7619bc4bdc7130cad21d643a884b8e26212a43ac97b0dfe21d433a497b85021d3c3ab86751c021c344bd8d591d4a3e265a58e7f9bf22d626accaab1c8e42e45524d4381461382467c8cf0ad902ee05d88cf00a60c8a69dc70f1d9134e669c83bd230934e634184a50ec219e2696d16b24a61c2c252824b241e16e267ecbdd13522fea3ddc00b0f752cc695f8bdc92231aec84b490f80162cc2485c60322c1223e35d8e3c90eb1aec32b4597969a162c5a542218d0a1d3a06ac0b1077a06da035c72f0ec61a5473f83b280d317fc35d86770e9638f2033c42f085a47ac8f7813504410196017829f1f5100662ff86850cfa221469c400b81aa019c005839f00320da2005cd2d01aa0064033806900ca33f413f864d063a002c447887512163184487401980ce03541d480d50b2e4b842df8217141634b400580d5121649e448886af00d60062696c65301a9348e1f9842c99fb0e9c0334b11850e388448cc5bf0d2a26d2482d1df0049118627584609203167c25648fb86ce23d6387856c91771a3c4ba40e79f1240e2033c067072a039a45ac6970755039e033800b01ce0eb448c45a9816216a2331c3351a59039e94b80e6864b02fc03840e7916a039c7ea88ba81cf0eb4033c32500ca019c635816a81cb15b4387836481ab198c0058fd51201009e2f484230c19006607380e501aa009c00c890b0b36240422488fb25c214d42e08b210b7e241447a8a0b0a6e1b1a035c06b00d217fc35d8ab8957b1d2c33a49ab85560f024b7c685231e1c0c386874f12b71d5c49f48878a9641121dfc711077e484a1bfc72f06fe1aec71e8e310c85038e1d387170aae478c8e090ed21fa08d485788610e1e1c241a482170b0a166c4438edd009e0dd403380d501c6419c0b580b319fa07744d5891912de256c2f285df0c2611c423f85c90b82356469d8abd1a4526ae39b871f0e4222d2443c3a710c2470411a91e30e1e296c6a190ed0b3626ac4438c2114ca2fec4fb89e71621221e8f1870f14b6470411a83a710c2350c876859b110e27a452f8be9221a305a443c887074e2184876859b238208d48f1870f14b6350c01390fd22120ccc3b490bd0f7e3f345879125183627bc8868a60a24b0ed40bb89d7222714644b45109a1da166c44391e321fa274c3b490bd0f7e3f34587906517e52c3e2e786009357470411a83a710c2478c3878a5b1a8642bc884871f0e422c9457f8b0f143226ac886c5192539442686290eca17b0e9c85e50fd873a42bc43750eda3c61c3c2b550a184c235325adcbf724be28e2511c6750cf60be490946a385ee1a8a4d9c0ed21c9221e8f1870f110e15b2462c4872069221e1ce88612382015c1ce90a1215e221c8f1834921da43f44d98035001623124d9d1c100ae103c8f1870f073a428452d843916b6350c5118b510a3247d44d948c5918a00d287ecee52381350e1ce90af1d5207d40dc91fb1a8543de1ce8860a1db0d1c8f143978e5a0e5a41ec4bb107943a6370918321d1439e2ca8f209c270ae470950e5936a0f52729c0811ca5436e2d685071e9941b681f856c93f700c43e445538aa6154401a49f98082068c91149f1a336166c4e689dd20da16fc505869513e222444fd49f18c9e1abc4f88e2313f141b68cd89cd1b66148432a89faa087162c85c4f31849a142449f4e718bf241ca687d04318d2161c62848df9b163cc4228483f8d0a18141508676906b0a8c89447d18a1241b23e5c08b11bd1efe0e983bb25191ea606b80eb0a69150629b854122d519ae3b386ed21b61d8a061c0c30cd6043c0e683c703f119ae08781cd00ca07e41f383c30cd603bc98e83c500f919ae03280e104bb12a43f540c3821e01940ba87a9181a1efc3e5808d018619ac2db870b04b919ae0ba87a90f9620d437f866b0fa10c3e277830e906b05d4032810f0f521f2c3df808d0186303412ec25d0ced1f2e2dc85bb0e161d8433e47bf81c212a42dc85bb1f0e1c2c33e47a9821e0194045883f095216e42dd8f870e16190433a825d8d0a1e0475442038396055205ece87017a3dac3e58d0f1e12) (q (ReplayFast.packedGroup 6 0x6428f82c30e561a6c5f58bf117122a8451b821d1abe374434a8bef0d06106234dc69b17f228fc452cebd155122563418ee30d7641c47e5469b8a7a1a6c44a889f944e3af45464895a45614f450283370c9a28ec8f68723146921d63418ee28d372e2c51c8aa320be357c19b84870d2a2d6c34d8ea48e571d94389904a85871bcc1618bf1171248ac51b42c38eca1cac1618a3f0ee62c2498b8669180120ee19e927a8d370a04341867885870b0c19e876524ea1a0c34d8a270f9f497c5c6469b867a14f4915858b947a17ac37d872714690b0e3b987130eca14f425b8aef0b1622b46af830920be49d434a84f50d06282c58385bf0516257c34d8cb7058648ca395cbf90def2e2c9158a388a3f1d943898b5116ae2d0c37b8a8320962884326821d0a3d1bde379922b14411bce11791d28de307d4356ce11224119a634192748beb41945f4417b8bd605ea2e1c7692095162e8258a128a3f47ac5a9432986520e32214d03915f91066815860f0502179c33b438d97ba1ce438f8bd086530ca41c68beb17e62fbc94b8b010a3e49e42c58aa0871b00641948f8906fe3a7c6019279042e170c585895f081e10641c68aab085215741ae44298a7a10a42b045c3867a40e489a925f050205dc52089d30b471a4405882dc8b2f4a3c36742c3858610ac882458b842e0e3228fd2e71b8237da1bfcbfb1ad61cf2194c3291bf22fca194c01906523e24341837f0a3e37e45ff85ff0d7619dc14083b30dee225420c451f9f120dfc29e91eb042e083c20c91ed0e462fa2214c217071a2aac10e8b3114824be47f585a9023234f220cc337071a2aaa1bfc68306fe106481c8281252e4a7c5ff4419960a2c2c2ff86bb0cee0a0474987370de60eca1bfc53d0bd20dfc19e919086ff2c2c38e87370b162bfa194cbeb16a20dfc581841917ea35ac00586831dc6127c35d85ff0cee0ca4977817502ee103c4e583d324322a240d9441997f61c746b5873686ff2fec6b59040806f0bdc1098f1d2275006601b865500310b268ae890b1b0900de01b837e82fb0cf41e28afa82f70cf439086fa80d70cf45854037806e2fac1648bd2806f0064035803702f62f645ee848f041e2f5c35a85bf0b4a1bc439c417b884a3834601855925dd01be24790d2806f00dc00c806f17ba083c5eb86b50d5a17b42df84870502169437c83b280df0064325806b084a4bbc48f912480d700dc00c8bd517f614f40358bf7091e412482885bf0d6a2fd438e85ef227a227a035cbfb0a7a410c5fa86b51db61ab201bcb5116b22d3c5a584250b2e4bba00cc03700322f145a48bc10c9a168a00cc01900d605ec5e988a500dd05ee035803702fa05ea146c64d17ad05f6706848f21a61a542148a0a82f701ac00c803717b223bc48f864d17f901ae00c803708322f545fb8beb091e14f45fc890d12121d94824905102f605f42df890314162fd434a806b0cbe0a3c14685f51072170c78c8c77084e03dc3bd441996aa2d447068b4a806f00dc1bfcbcf178243f438f8bc2806f006401b8bd3169623f45ec8bdb11f22f54247837f17ae1cbc20c8b8521a61a544da84298b7e40cc5e84419891e257c77890d3083210a4147828d0d32147c395866920911cae0bd817d0ef5147e28f830d0da50dfe4818bda80df257c5f74037803201bc1bf842512be00dc601437f97ee2fec5fc8beb091e14f4824817502ee272c2ca8a931e32077404781b080df2d547068b50803300641bf883b00de2f043958bc50b4714f43e7406f86fe0064395883b0b4621d45c28bd517ae05d41d491eb042e01bc1da48758b460dfc5ed8765225e48ac51946698df20ed22d1c01906fe1cac33484250b4619a441d801906fe1cac3b28175084a247c9778585226a38a45824669907600641bf817517d62fe443a8ecf090e19a243acb8b09be161491992ef0b7e3b3c43a8a0a907700641bf872b1d562d22395c7290e2649642ff874303aa4834388437f8032196432b861f0e5624f4543837f179e2f345c1883b15f50dfe54380190cae24f4395861f0cb20dfc5ed8bdd170a2bf441dc72110752a1e5a5837f169124f635d85ff0e5e0964321905d0cea443434281d307a22a1a1bfc0190cae0dfc49e82c997e60b245ef493d82ea0ca2395c6bb0bfe1cbc4da81db0e863d9c90680310e2245843a6867486ff05d45f583298d7617fc91985bf1d9e223c2438abc80df0ccc19b8363153900de49e92a480330ca438087070e161c3c1bf87651e3a00dc92c86bb1dc6372400c806f0a161caa01bc32906fe14e401b87cf169100de1bf83290eca3c7401b912f213200bc757466997f248ac334868514713aae5a88eab16950dfe194870f0e161c1c3808fa90d76425c7718dc90e96190c037837ea12f1c2c3838f4d20ba436c07680eb157209648724fa9a212425c7d44f1d8e0e3d3486d8f1ca12f0ca429c9097084a247c2af912597fe162c5f147cf978e2f242f491eb042e474c54d83370df61c8c5e1466997f248ac51c86690cdf1a5471046698cf219d4140870d1d4a1f3c55145a3923e2fb2194c5a3090e19bc38987650c9a0ca45e28bc10a7a1d3c3348a0b0b7e169282fcd5f15ea1692194c00b14ee12b420587290eca1c4c046905f17b644bc519874f0cd2282c2df9125170a0f147e6931f073e0ca41f7851d03ba1782892d22b17b5) (ReplayFast.packedGroup 6 0x1b3c5fc8c01078a2c245f3833d16511b3e005806b003205f40338765075202440fa83ef06021b3c34a8a0b0b9e3f340538f788de7244c3268bf487bb2aa409c91ef17cd0cce546813923de2e1a147c1392165019e0be82c300d61d94389904b00ce2fe451f88a524ea0e3c3418b09262e3002033c06b0eca1c4c0be904b05861bcc0338a27113e49d41d2868306661f3a033c019058601ac0be86f30eca1c4c825859f00ce28d418483dd03c61d94389904b146a0c2425b828f153e087489092ed058e493c090863a851f1c4c8258a3524ea0e94341833324be2f92033c06b058605f43b287132096006437983ad2336161429d85610abe012420d80670d2a282c2df919b0b0a177436583d880cf103c25b859f0d9a357c289887710e614dc51e864d16ca465451d828f10321f5440080670ef11bce3b2871320961bda215ca8d245628120bec06b0de605f45e0891b085616fc1d48db3233510ae0be8bdb1782246c485806a82fb1bcc03582c3003210ac2df85cf11860ea48cd858511b62f0c0be853b11ee270c2ef8561033e0ed247bc00b11ee1d940fa8fcd07de042c0dc48db91b6272e2df828691872fe44618bc6885710ac379806b078a1ca4161909f0b0a272c5e1817d15f614ec39386fb23da17ac5e492591795272e49d842117cd10ae215806a92173f5c50546f392161bcc5ed89c9979a2c845f348db92762f9a379c06b11b616fc3798bc114920a1a379c90b0de62e0c6aa893b170d1bce161806b1216236c2df8a49050e1bcc5e148db80d6282c34a88db1c422f0246dc06b14920b0c48589c91706236c2128c77050e2a4c2af8565107204040e086f9126e13cc8ea83b293930064161806b12161bcc5e184250abe14e437c8a7d07691bce915893b146224ec29d864d0de62f246598a9a921701ac5ea88ed97f22f1c21585bf118749f45f0442b978e2fe43378a0a80d70b0c00c842b0f4a3a7c5ee88ed118616fc6a88be90bbe14ec0ee85610abe103c2ee85130a6e300c4858a41078a01ac92f490b8b8647c496148c3878a2c2c19e876917ba230c2e18a4117d214ec39391ed17fe497c4478c0291871c0437e916b0b6a26d44618c0291db30145ee8b8f121616fc6a88be90bbe17745bb909103ba144c4e9840f037214dc8f8808f180623b4520490b9aa2242c4d0d22b1481242e4858b0b17d22f748f79091081e24f4598838f155524f68f88fc925f1242e19e9135207205d414085b7181a2fa429c8b1b1805231e98b8c0291871a5424390d28f4b0e3434dc42b1d3e2f3c5908be88b232fec28bcfd517c110ae1bf8bd485870b0c32a8f8885873e243948b5100322d5c161842b1692145c5418525144208746e8861316aa103c29b89231bae2872292c6910531145e2158b490eca49d46de86830d3510ae394859108430a1c57a8e2085872d445ab8f8916960b0c210842b071e2a0a215c64d169a2d4c1acc53b23de47ac391835923d910865a187130eca2bac2158a831b7a108451083091a2910ae6e7904b144110865758b430eca230c46383571b7a288481d8d5f0a4a145c34a8a0b03b616fc5a68cb707aa2ddc84891ef0e4e078c170842b210237b2161cb511f122d2c5a484250c9a44a20bdc51d203d006600c86550585006600c82c30d121d9c0bd890b16962f545199275091a2a72194c70d068e42646c2417b88420b0c00c858b0f4a35441948bd316962f545ee89c520b60f140bd47a58d121e9483f417b9c8616fc85c86b5160a05ec5fe442180320b0c344876712162f545ee84211466228493a8a9c88430064161890b170a162c4e28d5117ba42e45bb842117ad243635a890d14762ff434a91c6921b1d9c35a87630e622c12485c01905861a243b392751cfe0ca44858e4721ce12346b5490b915a1a243b392750e7a23e6555848d148122b639e8bfa865339fc16180190a3e162c1948bf31542261c4e443299aa20ca23d2c00b22a61abc34487670dfa1bfc19087631b0a1ac437681db05ee1e922c5c3210b52234c1028f5300161d9c82583211bfe234c37f86fd0d121abc358829d0dda44643b143298a7a4bbc207832901623fac0db8487163d147e344876724e910662ff8fca86530ca4759920a865314f455589991c8616fc85c86b515490b0e00c8329058610645a583c515fa0cf43958a3324be35c45ec441985860ca400c841917e22fe429e83c517ce2c24393851f15521d1c6b88c008a3f2d5c5f883c924e223e44e8441985860ca400c851f115a10642c58beb1542123451b458b8e52427c2c2890b0a7a35c41e28895066e24346e7858a921b284c6e88b06912b29c419e8894921714f45f085c11c8648cc2ef8ae1139524263419298912b281492f83aa8833006419482c30a3e22b4394839f078a0f2448488f9083228dc5808bdf067a14ec393890d0df647b45f785e7112a2fb220cc53d08320cf4485868324e2271c2e087270b4a47b42438ee313e1106620c89a6921b17ac14586610d2e19345f6490b867a49c44c6925f139d24261e28b03067a35c45ad48ad915a2d4247ed2ef081e268247cc1f523c648340d948ad9ae21a6e5aa8a2102fe19345a9451f80321cac1944419a4e2390c2e08afe85870ca43b2871300320b0c5ed8bd508320a3654e904b146608748f5828c883300643b28dbd146648ac5c242c38652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a142ff8ee30e222a5c1a78f0c809f1cf4027426b803209ac2a5854f1e1a153432b82b10ade2a5c02a81ad088e18ac26c8ee31342433c12a92b8934309d4139817302e207bc0aa42b1803209ac2a5854f134218ac0ae85850cae029c05685f1035a286c51c87070e2e095495c827f02ca272407480eb05621aec4e84a39842e1cf455591991615286e383871702ce09544e480eb04e6274495c86bb209d26862c28a1b0e7a2e3c4d08c049437057400c826b0a9616144f886570a9a153c78680ab035a18be78680ab0b0a089412a92b90502493431781b30606059413f462f82ea1cf48918b588c5702c4786426b82ba00642b58585143618ac51c91f104d648e42d4462b8032057432b8a3b0e2e15b439791d9235e111c00e805500ae01441aa81b90e2218ac31781ef04fe0bc48724a3b80321c5c2b6872f23b215ac2c28a051473286c518c73d11f323e45ac4a27a23a26ee4dd8aaa940b15ac0b3856d23e23be402a844682bb00644ad80190ada285c1a383491b6e189c11a891b02ba28147dc80d7016e3c3250dcbfb252e2c0a502c15d10ee39bc7dc90c093e31cf455549d18e161c3c7d749cf8e2e15b4388840f0bce18324e4cfab036526ee10e8a40834f03ac363417b97c244ac5f5401980320f0c0bd8655034e05ec5ee864b1ab1261e1e58b02834f069c32a817a8017002c83647cb80161f2a2a9c00b0aa5256e00590ba844b002c112473380161cca22fc00b08bd233600588cc92a7002c70e430b80160c2a483c00b120d125e005849682c7002c0b1493d80163cca49cc00b21e50036005800c9243002c902491b8016452a0aec00b02b91ade00586b6921b002c4a9490b8016286a47bc00b1f6123b60058f7c91b7002c7e648c3801643c2452c00b1fc5227e00591689133002c5b7489580163c4a43bc00b1eb921ce0058f248fd7002c78f434d80160d323eac00b1db91e5e0058e8c8d37002c49c463580164532215c00b248510a600592188843002c91643dd8016345a18bc00b062d0e460058e7c86b3002c720433380163e1a146c00b1f1d03be00580ee806b002c01a41ad801640fa0d3c17b00321a6c0d68d51051a069c5f4428d8b3a3544146897715562cc48f742c38d5e1d9c49f82a30e1a1c148ae83c108de1d8a146c00b0d121d9c71d87030dfa3d941e783cd1a0209e413e86b703e614ac053811a835b1a6c28f817a834f41041e58afe82f700640bd8bdb17aa2e140d689c503d2069c38987650852246c5e0828d0eca07a465b8dbd146506b65ed8019035a1c4c3b28e3b08422f020d6c019034f2f7494b83cb15f905ee00c817b034e0b0c4dd90ab0665069e16187d5034e0f744e841a785861f540bd801907220d640f484290a2614742158139034e4a548f78175178629240d6808f0bbe15942b092650b7e103c29c83cb09ba2c04252849d094218d2215c1e9085239d43b28713209610aa214c5e115ea1b321acc9990c9a271c1ac89cc87230b0c3ea879723de2f82161c17b0eca1c4c00c8e3b0fd627240bd871300321d9471d87eb0faa21cc01282c3153628c46e788768587109448f842924b216fc14383cb1a8e0e446e782c290e71f540bd871300321d9471d87eb10e610845e18a9b179614ec2f58e9510ef0f2c57d4421875a466c2c2842090e705ec389876504411f563ea817a8fd71c4c00c87651c7623b23ead0ab00311f3e8cc837f842e16a44d691f084771eec49f417b9aa208ec0bd8d51003214ec77a8561166229d4555417b9aa205ec11dc73d17d105ee29d817b0032054c343837f1aa23bd46028b8f0f9e2aac11d80251806257c207893c8f9f157c207893d0f4b290431fcdcf0a4b0f2c585423b868a49d411d8a41061232dc1b381dd042e38b40dc423b816208ec54287bb12b505ee2ce8d510e7a14b42218c05179e33f40bd438d92be300a189c9a1171d013e48f8bfe8033013c32a8018858728c45908a3480330e3402787a50f9e1a2400c8313058618fc4e984071555006600c804f0f4a1f3c12e82c30ece1a246a8837f0a4a2fa429d856125861d3a292c7d51dea2e1c4e38f010a491f563b38dbd0c7f3bd44e38987153d097600586890ece1abc8a984a50c7e09743798dd9053a0c5c84e87ea8f9f0b0c3d2804f0ece1a242c5927506fe3a7c47c46f79faa2f92379c6890d5e129431f82f704251b3e83886428a4b42e4820890c84bb002c07680db01d60972214cbc916422f8a1c8cafb16422bfa1afc6af0ece1d8c38387050e6216dc8fc8d8482fb3f5451a406b8e32477a027c04f17aa05f403582c30eca1c4c8258a3323662f641af8dd115390d7e3b28713209628cc145835f24f2085c1b4435f872210a2033c5132075013e00c817d00d61ca41618067009e24841af8525147e300414583c520722c221afcdd717ce1f5429d8898809f0064035817d00ce1b3c29282c31d2e1ca43b286f7233616143798873009e1f3c43b89c717ca0d7c54f4877a3de21dc1e2889490ef04e46e889ce809f02443948713078a002c1b483650e1e1efc1a484851d6a013c0b581f71f9921ce3418dd724ea1f3c3ea840f21224bb454f47d58d06129473685368f9f26345028a7b14691bce035817d00ce149436782c30eca28e43e78bf705161bca3e7c68317c249d471346f780d60ea403346cf80d605f403382c31ae2) (ReplayFast.packedGroup 6 0x14a407749a781b603ac0fc499986420a8c469499380660ab24c6c2130cf1256e8e291e50c01241602a81b8918f1c5c2a587109143059c0ad838890bf0f4407747a5853e0b623d1c56b0def06b421e856e8d9f22640b546b583b603ba2facfd515950d3e1a78fb2869b0d343884591a4be290228bd29312b50ede05881b4865f1b3c70042c98b36454201bc7670d5e19fc01b404f93921ad200cc04f0caa0062035c5d32369006603583c3003105f6197909c81ab19fc4ba401981aa0b245208b5917f601ac027876700321c5c4ba844f23be2f3c601817d04d70f14585417d85160cf41db8175250e2fcc2a58b0f0b76377c2b640d580d60f0c03583c504d605f403580190b2203542fa86f70a2d1d1e2438df08def373c3908e490e6d17d65808a711426152c5154591809e37a400c4517946e152c4c9426b84d60f14035426b8b2205f406a82c904d605dc89a8a71091a284a135c0d50b220b240be804f0ece006428b826b131a373c4cc426b8032013c3b3844f02fa164416485170e42431413545178e2e284c8ef844f0a2d164603583c5252e2baa28bcafb250e2c1a0becb5101aa2a8c1648337009e1d9c00c871723be2d6a06ac06b01c60062035c06b01aa2fec027801902fa2aac4d787a482fb27c4035c0d517f6013c00c806b15562d644d78a2680d7035402780190ece2d643d1838f00d629044638b0a81ab03544e7415d8f46057206ac0d50a2e05f48528019009e1d9c4d7815d133226341e58dcf134d05f64f880d482bb1c5c48240d58a2e0354164859102ba447410e817c8b232a0c4508a20859300644d7804e81ab273c852885f0032013c3b38717071e47f43a787370d1216141354037806e0b22027c01901aa215400c80d5009e16444e983c5161624743b490bd0786236c5ac913502ea05dc5878bf28b2303541e28a0481ab035496a86f701aa4b545018591138e17d406a80190796286c75d8217043a281448e8a4103d20f7c18087470e960b6416f856b0ade0a7c02a81ac94372aac94b8a708e8f1c5c5028b0b17d22aac6e787270ad6290429c874f0e8e1a146014a05a3fa1ce2501c5f513e3428c00c49c7809e271a2fac0d525aa17d437b49cf9faa2e1a2fac0d525aa013c06a8019139e2d644e991cb0bea2fca4e7c04f214a217a4e3c9d310bf3f544e3438d82ee4a0206ac01901aa166c42f8b8e81ab00642cd88ad00320e3406a85850e7a2fa40f48a931a56177c65b83df1c0a2f3c2df8a4106021b2c5f986910a9645ac4f8438d8b0a273a06ac0d5071927c68018c02939f013c90549c983b639941ea4987862a0c7c07749779572195a0bdc0d920c1013e0bd83c3009d1d0e8e5856b0a9e3c3231fc63f0e8612ec25c8e328e873fe425f8e368c7f38e480484bd1ff518be1718f8c82f70064027817b05a71c5c3b4874f05a6152c2a781f51ece06ca169c56d09b224d20bdc019009e05ec0fa81b305a6152c2a78f6685a707d40dc87690ada42f4930426ba39615ac135856e84ab095455c417b809e00640bd87070ada07d40d981b901562a5c22380310ebe3ee47b3417b82f6013c00c871705a6152c2b681f5037202ac22383c523b10b4e02780190e2e1da43a781f5036606e416983ef07923d9c7d58031140905ee87b804f80320ac402740d58b360062027c0d5009e00640bd8153004a1d0c4bb862f14822fa45f985430b821694243863f1dc62aac5ff9031238518be00c873d0b0a18bc2b78ee5238525de5fd8be10b1e41044c3417b915a035400c92930e2e25dc2c2856b239615bc383870f0a9e15348d78e6f1242111c0ba836700aa05ec0dc81dd0c5e2f3c5f490c717e526862e085e092ef013c39e8bcf17d22a4c14381dd0b824b1c5f940d581aa22b66028fd517cd1bde8168b8f12ee2e1a06ac019009e4a4c37b80b1237e06dc0c488ad0b0a15ac2a680d5044a168a456d1f103ba1cf45f98e0517d11bde00c804f25261c5c45689a10b0a15ac2b787070e1e153c2a6840f235e111c4e4892100aa05d4310817b0dee26ee5e78bf317d2250c60146f792be1bda4d0c73d179e2fcc43c8be8915b06347568b0f12de25423a1c4a51d59013e00c804f05631d9456241a78e521d9450587f3034e46d2027d293115a013c2df80190b22268429c854b0a9e1d0c4e78bf30b4a121c15885850ade103c48f861312be2ffc4dd8c030d0a3b8a158c2b116b20cdc602828706b62f3c31589ba939f00642a5854f0a9a1cf42c2856f0c5e18ac4e4c917088d26862df856b0ada1614207873d180a0a1c5e789a11376184a4d0d1f1016243340db846f018921d62528874915b00644ad8019009e16fc2b58585115a30141438bcf11ba296c47cc873142d22b65018018871b161445642b19556057654f8e4912ed013e0ae8019009e1644158856b239615bc2a7838d0c5623e4317ce491142163c51a438d803209ae2a6854f04d50ac60ae8591009e00642b591cb0ade153c2a6838d04d7111c02a8f0c809f09ac0ae80190b0a22b402782b10a96153c1c6c62b0e7a0e3455542b182ba09ac3988585003222b402788dd14b60d344e7404f8b0a013c4f882b10e7a0e364dd8eba856300642a6854f0a963c3405581ad0c5e195a027ca31003215b4207804f0b6a121c39e8c0510722f3a027c0190ada103c38b804f05621cf41c642b18e62)) (q (ReplayFast.packedGroup 6 0x1a0c271439fa0e20e7a1cdd071247e24b21a1cb271b01009e1cd836904ea009a116c76f23bd084e3428b44804f0e6c116915b21120d1c5818a3f045a456c437908910e60d1c1cd9077004e0d0c13f83a5042607dc0f884a71282195a253c25701de129c6e443a58c9a370a1a1c027147e08b4844870d06920d1c1cd9077063a3db450683a522b621bc43986ef0032195c598834307c241c4319867c96631bbc2ce4a0d864621dc41046ef845a0c7451f839b20ee42241a38f6d06921c340138a0d0c9a194c4d983a513ba00621d2c44310ee445a1cfd23f0cf90d0e296804308a508b61cd822d0b3a1bbc109422d804e28fc137839f04c20d0c43788f90c0600c4117876d217a19341138237074a42ac38789b321322cc4221822d222d2cc6013860310de103425388da965314846138ef318a12c9e7cc84791f390be617c82ac873f0e7c3b683ee96070cac3258dc2873b110c4ee4393873a0e4a013c39d16060e740138c2b0caa1674377c1f1215e1bba58fcf5f1c320af47c64a35a47e10320bcc39d1605009e8e083d706ae05e411b80268ddf3f440b840278dde009a39ac6371099084e1ce8d6482f30e7458f817904261cd46a88a34963f08dc10986ef8e6a1bbc32b48a189fe4362116c91b07fa08b4224439386ca12140b54003807600e4001434387260d0c39688a0960709d41b44a0d8eda42f458190630a06282a4eeca0d13ba3b846d4400983fa00249694b198a5a0f82538c70d0819289e386836493673a2c91f8a0a8b232d841458a4c8717194c00c423d85162952109c9b3163216746a8839d144e40441c58f610426148428e801916b22c2c5e7833d047a1642513c76914e22c0a109cf610ed216746a8839d180a31a4628853b110232041098a2720222c6e28c8c2696330e742ce8d510cae1da47b0838b0426404458c852116b22fa45ee8bff1a622c2a109c39d0a5a2c0c346823d01da13f428182132016405c32e8fc29633321c5a08c6918a234c45c049b3873a466c1c589b29607436470583ee93bb4b742388da2936719344d9839d0e522c643f989b5247e1b1c281865300322c0c2909001160e277258cc653073a3d843b68019160621bc43090bd0a42433c46d9063066640547e08a770cba40224d9c64d0ca626cc58c8e8b073a3d843b68a3f10de42f447c88db14ee173c1b2870f0e1a1034207895f166e2de49388c6c96330e7439485850fe626d491f86c701c229dc3298a3f11f20d941b4870f0e1a085c206840f24f2310c8488c5c9367194c1ce8f610e521db400c852110de42f446d83c9017a26cc28188f707dd2c0e4fa8e2313c1009e01383aa8e770bcc36346a5989e161c63340279606038c01380e30d4a2f942c38bd88d4b1cec6ae4027873a2c6c0138b19189e319c29d8c0319121484808852d0d1a157c20786a49637009c2ce4b19804e31fc6278c031b1e319a013c0270b3643b2013c027073a427c584c70906c9009e32980190ca61cfc3b6839d0c9a42f4855877306d209bc1f781f1136602f429080269367418c29a81491365009e6418c7d004e3132583c8911232301a582c4230deb157c37a860c96072ef4581865317692c0e5c682c9173e108c8498ba8960335a46b944b5a632230421d868d1f022d8c029800b0bfa02cc06d810d096a4252554c54b15520ff42dd4aff890e3c52352c2370d49163e94b858e95fb103c2634907a52e40bc39e458f8b1e1cf243ed319087617f411f800a847b08f4348836710fa1c3474d487d847a21f41b389070e1a35f257dc68b0116021c95582da91cf0c044734af59f2a0c5c94880ee887f1c341a483470c3a10dc21f803493bb27644ee845913892bbe2a18d9c95d7254c3764ac5881e471237bc68d118210ec92d8e8f0ded2af621d91c48f4b00cc19082250d161e92554c54b1e7a1802553c21726312a9628e8c08954710e44394aa1a0de024a54fd2f910ee031254ecc47181634945ec4a9b8ece4c1251ac6ef14692a3605280ee94af295c98b8b6a9513145c2b64241846e0902098c353026105f6344817c93f303e44fc47eb81e62a9a1bdc70b06f509063f5929304811a8e1dc86a2890b0e0c2424a5b8a9a296a092c125231519b633686769217034c485428580c60a120a7c123029d0c3e173830e924b0c04492440b9f5615aa1bdc40b06f52a1e342930c95072a0c7904a858b46392c7f54a838b323c9a53ec5951b05038e1cd91ab01c51fae94987ea93a31c1c4e846ef9b6e1bba4adc2790b510c5634880a91a910ad616f82dd062a0ad2487c0eb12b51bbe323864b0ddd1c86387854f0a9a243a377c38f0dde1c8439c46ef871e1bba50cc53509b91bbe39a86ef01c63a7a39bc23506d11bbe00c85990dde1cda47dc70f14b623ea39bc7370e3e39e48eb8a188ddf1bbc00c4a31a52628dc21a80e48fab1f541b448fb91ba21ca210c3cf079a1082148c3a703ea0a42120c8fb0ada09045184a718a02140c71e4a3f846a47022c7c5950b1e2c62390c71f0e422caa51ec8870781237e2d088de947706440ed85b8947317447dc4a358e6e1c7451a4a3786d208d444f4a358e3e1c845934a31845a06b20c7c2370c4d04c60c78130944f1a3493a4a2182ea3d8a50dc41d183d284e06d8330940b22640dc4a03816206da4f8c5530b69273e457809286db141c1b649c78a56) (q (ReplayFast.packedGroup 6 0x1ac01386550e52069c74b809106ce08dc3298719044e08d42a9860710e61c420d3c9c9034d0d9e8e98236868f1dcc11b42b3846e1d94334806a846f29d46db838f170e01ac1a382b3252608dc1d08369042e2cc41944237846e1a3421f8366856736dc035834707420aca28fc6890ece1abc8a989c715d50d1e035851f068d145e56d84e2868f0e8443083a1215e0d1a253cc6f073f419462f43478c4e085c0358347170e063c013839f094e145c2c891eb190d16468f589fd07da29a228bcb39118e0ca2253cb7d23d62dea1a3cb87031e189c10b8346873f26445dc43478b220d1c8f589f6868f16448f58b7b167249c463740e5a19e0bdc435406b94ea36dc0358719162a03921a2c7f30d8d03961c78627046e085c5c3806b01ca354444f8a070651039631382370742085c03580e5081e2e1c120c613065101ae38c8b791b6e01aa117d1eb167501ae03583a106ca0d1c3868737031e08bc5c3844306620e7c1a3870d25260d1447288a4845f01ac1d0871906d2039428b8241044e08bc11a8365094e2594572870914461d2c4498bc300d70e847b5806a82db110c0b6801891df30cc625845917b9227e54e8cfc9107313c6128b2118cd21ae3b386af1689215e62f91ef188916465be89fd18e249c459d438d9432309a035c3a1215e01aa0b6c52d13b901ae0b680270742218403591ab05920e3432a919b13660064221852d0b0a433c313821704de09d4477885710d6227c4a285211106367c2c88309083a2912435c86b11eb157c29d8c5b14ae2c92435cc43154a34ac4ed4857937a2e6c6a98b928f0f2d5c63f438d874205b403591ab05922e1c4308b3716c20da410b8329084a2d2a194c32916710b262a5890f238901ae0b683a110c22e1c03586550ca20b241c68b61125226a4833438d984231fc5bd89f718de0e3462f42f383d21704727406b82da009c1d08861170e0b240c7878723361d9439489b3155e110c00c852d00d61614435869511f2215c5a68861004e0d8c1a38a7105e601e4439486b9392282a3c3cbc916c22f2c59b8bd10652109448f8b7d24e231c2194cc7f16f64c5c53242c982da009c1d08861170e0b245e6886b06522f1c5814329846e267455188f482db0e8485783a10f0e05b400c8329088619542968bd491f323e44b0897f160a247c6244961960a357c3668961148523e64488c1f14f227d23c3c3a10f0e0da41b2823511f125061438c808f0f2e1c194816d0742009c4308ba916060da410b878691a331942c38c4a8f0f184c8f587868663110c00c8d510b3a14b4594416d86520e8443080270e32194c11b85f90ca21a045a7899d1d46423c38787090b3a25041988b4304f604540b64329874221841b283290592234432b4b0398422dec4fb8c6f14ca025c58149658e16180c223856c91b319ec33a86c1247523465a7930f15462672435c98510d62364446893311a2259258ac6530caa1d9458a4bd593662d34313406b81ae036c0354bc7978e00625e8caed1672287c5999287167d2f364e08b9517562d1c5d8838d17792f2e4cb89ff13fa05fc4fb4bc99912309c6348a0118ea0e345c04bc7966e255469285eb19092f1638287510ce90d1694983449787090432b4ba997722eec5ca8dbf17452e7e0428ed6971b174479c4b8b8d7e19d25a2cfdb0ec52b9622391db10ee2b92472c553168919f633e88e4861700d4255830a9713044c13f4b87874242bc483467d8e163eda321c0270e5e1aec2ff8e0916ee28dc32180330806426433e42b3a5260aca5bbc885109201a2463d13516ee40e23eac54b0e5e17fc46383490fa92e0e02a82fc88331a0c39786bb0832001201bc7670d5e00dc3b14419a0e210625bcc76723bd2dde140817518191f1e28c87c696df03a4157932096d70a044894b6398062f3c2478bf296c3313c52a8b69262e2c8a5afc0ed04b52d6e6af8a1e96532ca454e901e921f243c60843319ee20cc2551c441154523d647a836296af2dec1458a6496a7269c70549519a7a138a487cb5f2342243c4a84a1382aa05aa4a0c941142601e413f4b3796a62d7217ecb571e190bce1798b3705fa09fa1a2c3491e1a0d147548b57816e035c8604b55a46a00625a9cb17148e4c5c6124b519bfa3eb211ecc4f047a2da2538c70f14e12c265848642969f08dc19149378aca24dc2af42b3946e180c1598a1a95cb180c57242f385e60cc25a6c27513b92d16255840c960705dc7834a9d96062d146224a07a462281a477d2790c2623bc54e48f98e1e0d2447c4a07940e313a5a5d1eb246232125a4c683222e0be433a4b45883a108c6104b03883e108c60748f9a626023425588f88ddf14843774a1386461a0443b8a228fab4a2c58187d4929b03b45094345868a21cc159894c95cb19fc5728674960700c45814b4381d2035c1984b3786624b121cfc46d1eb20e7a598d27923d63212593c9290ac125363868a1b10e52386470894d0b0e2572581c4ab262528fe0e38f0a9437128c88b467d8c0619f250cc42518a124ee49d8c80941b0b5c16f868526d1094688782510c4a3ef24a2ca1b1885227e620841d183921be043808d01a6038450c43938e6e25120bcc0310891009e0bc8393004d1bbe602851d179d0e4e0fa8392849f113c22340e3a56a093c1728ff4804f038c01344a78e6e02341fe889e874b) (ReplayFast.packedGroup 6 0x1856031808509e21e7a035d1cb0ad615bc2a7806a8b17021c04684e088d3369c6d685a11aad0976102804f048508be4af9279081e085c542416982d22d0412e8169168208dc2c586f282d305a4117840f167212943418ee3123e2cea117c1690eaa26c459c84a50d063fac50f8a051dc608ba0b4c7150d0605a44d8861508d241fc57c4615846e12947f588d888d328c434a88bf086e18545ad4169965a1a0c2528ee31676013c5408a310d7e067436081690a9611a45918b0b1d2616744bc4755809e1b045408b2d0a72152c4a48b228d8345ac25286831dc62cec59887550d82103c3f9892296631a0c2528ee316761b042078a311247247c59c46c1a30a45ac0ea8175094a1a0c45f8e2f0a6e248c08680ef009e1b04540867905020aa48918aec9653463c386824c964b1c0c1e04b1b874e47a258ac08f0985165e34b859690c31c5447285f921aa0a8c6be88610f2e463c99090451dd5281610e8b148cbf1b34502865e962b013c5404b0981b2035c1ea4b0381ee4372572c1052192408415b84b71bf92b4e40a84ce957b1ecc3ef857f09ee4c8c1f54ab9807e01c442080fb1e690cbe35d832e82f300740bc4aaf81b23f92552d08320c523de02188f695473a2c91f87628f43143c3d04a9d805e0074121477f9f3213dc7d0462b806202c43bf862a869b0d342ce4345868a282a544c70b1af606b230ac7150bf235f425a434d8e621c5430a834c950f17049604a7588763fb2538c2750c39299e74591dd08d610142da4a5797fe3194625882d1845293620782170645236634685f90646129446c4a458b0e290e2e088fc947f271c2704a378a5a408a47ec53d11f928d621d93191d1e08e40054a318bf21902466c5051199289e8b9856c9447271c433434d8882159c21c834c943727fc09c8c4e9433312c09c89fc92a3295409c8996926f254429647bb884624da310c60303121eec11280ab0c41272620789c8942f245c2b64a07843a4a0a502c513090e460a271d07115a6138a251c54d09451bbe3778b1b180900ae015803493e3305c22c8c2293bf257c309891f0756087453349c99392247c53449db98e2308c8898c6493934bb448f8ae28b2b2ffc20f8c228823165420849bd893e26321d9c2b9076508561a582148dc71b8c27049a9a59a348a4cec3d3138d189e055862680b301e402c499184f609d42d4497f803600b42248fba80b302bc21e8058894710d422984a31469259693c83aa92c301442244909894600d211bc683046e414c4844237831a08da4a2c5cf1f9d24a64948a3f1d4124a60e181c51da5243e2299215055600d2484c4a51d9117b62f68d0891ff1da447dc31d07df0e9c1f746b187920f1c3b788db0d6e1c1435848f98d060a8c31080af015221840438797264210841a3849f0cf1224e10b88928fab02bc224425d8d5e09743ea864091eb22142c748e5894a09343eac70b0fa922963b388a48c871c2c32148c788b2406a452c67f24c5096639886bb04b20cba449d0b706dd221647f92e690e71cf438f859900311fe610e8dd48f4b1b2c3fc47378c121cda034c72f00d100ae01587a48a131d2c5e2417d8ede05f21bdc50906f521863018a1a824b017c09246b98d72354242fd29314091b3e00d86ce8fe71c548d947d59a7234b23b9c1c31ca518ee0de863a8bdb11d468343638cfe0d8c44285ec8c2f2a1c1d1801d0042471439c870d0c2e463a39cc24d1e6212b239bc41f00311c8698d8ada8e3f191c336471d90ee27c2362c85d228e1a5483a466d8e7a1ce438f871d0b322f8a10ac253042919a629d916e8c873c7433a43ef83ea0fba313c01d1e19164638a92d88aa70aac44a41f183e207dc1b34511854619b225ac4a50c82092c15080350aa616ec8b5812d04c910fe8968e1e87472a1c02a8620840705cc10181708743121c34a892c872702944ef4369883a4242034c5ff121217fc388806921b644321b3d30f068d0d961e9885e86c71abc397832f8bfe0cba1a4cc2118de123c63f43478d821afc07743298d162bd217ed25d1ea50b2614082b3890e208212bc7690d0a3b8c44785070792174a120d31714bd08de25291850b721c2c3aa8640846b08d45968723167508d6392872718c9089e55e84b4834f297c04b8c16831f27dc0f48bb881cb1abc33f915d0cea1c1407240bd8b0e305a048c9e30b0e27a203ec3c72475013e53a804e80d73c345c18e6e809f01ac326838f07422184035864b009e01f45c3818f06522d846a88b050031013e02783a100d6152c945818f10c2472c8e280911462285c1b48b8d144e2d448d791db0726246c0aa85b502d6173c44c82570d8a2c22048c04f238a103c5c383a110c24a2c0c78091059223ec1b182170481024602783a10faa01aa027c38f170e0e84035804f1b6e190c0c78369042e0ca45aa8b6080fb01ac5c3864708320cc2027c3a110c2013c5188a1715121cdc1a482fd1cdd013e1d0886100fa0e84048818f00322e1c013806b009e285c47d8bc90a5a148405e409190c201ac01385ff0d7638245bb836515721c841c9856c80d708dc1d18f6b071e009c11b86550e3201ac04887652366194c82583a3233628c42c2801913664a4c1b48365146e085c13a8349034e1444250815514e205ac20781dd0c26089c6b08bb6844f23d462191d7149902461a382b3046e)))) (q (q (ReplayFast.packedGroup 6 0x4647ce85d91e5e0e4470c810f1b020fe493648fb82323e742ec8f2f022a3e4406b80d901b60e4470c810f1b0213b41fc83f7097623ec41e87930f1e203440a91070b82124a47dc1191f3a12ec1fc80d9056e0afc15d8f5f1f1a259c32c849511db18ac40c48e7822a3e440878d8102323e7427683f901b612dc25f87d11f2e3e341fe84af0cb2239c31587e891cf0aec1718063052647fc0fd8f5f123618ac58181c5038e3bdc0938eb68fa312dc25f87d107fa3e5a456c3f90c55097630c825c8c5744446da43f982323e7406d83f91f3e11f423b8f9723623e621fcc3f900520fe406d8fa30c5646c47cb462b915a3e8408c8f9d08fe18ac6c048ad82323e7427783f901e239dc8388f971f3611fc04284b91b020594088810702be3cbc7c88e191d6e1654173805f037e440a1fcc1191f3a03c41a18f990222041c087806309d611c47c88e191e5e3e5c03f83f90f2214247d182e710871e74322c1bf0ea1142632285088ea3057c75b464582323e74315c10f0c43176479743f980a2165425d8f9b07fa0fe473545959a3609d47af43f9869a0fe430c8f5e823304340898e191b02046470f420584ba3e3208cc7850f221e0c8bb81131b02045c797810d1c3204647c880d91cd606941fc8cc50fd63d7c15b8f8d247608141d791f721fe3bda284c7611f4112d61de8f8c869b111c25b831b929e39aa177c7130eca38ea160c1b7050230e215ac18d12dd08de11b802483df00c48ed91c5095904be6bc8ae881bf0d9c3634065a3e2019444e862b016206dc0e48065261e17e46be87152366227425a8f0d241a04bc38887510a12245424f889880cb1a3c0f781f301be35dc11980b1036e13842d185a90c6a127403282b503122a7a06fc6530582264406f42c18466256a06fc65101be0c6c0f980b1033a1a3c15b8595058229d449b834d1aa236aa160c9070ca2037c18d81ef016212dc15b85950b4616a4177884304c6191c03588ed058236bc21f8e3e8583407421f82c08b2b02c430c822b1f4e421a18dc4370bf641ca160ce350c4a3862035c06b11f60b040358bbb13b6321c9158a688583276c64388ad16fa0c6c61182c10a3a165464284c71072023c24791bb18e1165618d82c11846276c64388ad16fa25f41d1824d0c422ca21d1c48710710c6e035804f15c622b45be864517750c2e2f5822e85830b042ca8c7a8583276c64388e7184614741d188ad16fa0b04012830b0502321450c8c71031a459c18d8aa914ad28662478e4d1d961992473c8ad16fa0b04012806b1776013c571864587961f3c59d43a3915a2df416083a2861701ac18583d917750c2e4568b7d0582009434788e68583276c643806b115a2df45dd889d14d20c2416090d10d2a0c2c3228c2286170b04868875725ed0b06140806b1776276c64388ad16fa2274534830b18960b0469a8c22858301ac5dd89db190e22b45be889d14d20c242fc8fe9042e0b02185c8ad16fa1a0450c8c23046e0c2a50cc9db190e22b45be889d14d201ac69a8bba86170c2c63849db8ece276c7288c7a93b71d9c4ed867f0e9e22b45be89db079a19fc357876712fa1bf437f87631b0a19d428383bd13fb22640d949db915a2df41e7876702ba312c4be8c85004a1a2c4ed86fd06420f3435b80db15ea2ffc10b8d6693b722b45be87672099272638683b91b0922b603588ad11f727f48528bba91a3089c32b48ad80d62eec0278ae30d5b08d41ed440b98d647c2185ca4518c908d60ee86ac83530a6c16d406b80d60f0c5be419383260c2a035c06b0ed2379445689fd035231c40bb804f22422b8a0d4c06b046a312c0d4868515a108d659b806b03521a1411a87691f0a375c20548ad8ed223ec035440b80d625f40fa8dcd11b508d62ab8a1918ca14ec2ab88d10ac106a66428c7b0bd60f1459d833d046a06a4625853b18c908d611a86fa835331ec64281a918e2013c57185eb078a2cec5898c64835301ac63d88ad0ed2378c6118c87190a152c2058487184617ac0358665050206a478c8217011e49fa205c54b190e0ebc2dd85b5147216fc1438585081522b66f4806b80d62d2c5a2406b80d627f45348c87115a308c28e8ddd115a2ffc5a691c513b522b65a688ad18f6013c64389c9238a31946388ae717fd22b65a68717115901ae0358b4d969a295a5a5ca69009e2b8c1e28dcf167501ae534804f15c60f1459d8b4b0e2e01ac1168c87009e2b8c5a68c23078a2cec34085f92332085c191840f0d8a2ffa035ca69009e2b8c5a68c23078a2cec642802516fa0a2c89181751b9e31ec328806b0366321c2c281dd15252d365348b37078a2cec4a48b4b9b9e31ea5a2c65118f52cde0278ae2966318642214795936204e459142838b62458210cc1a300820484040806309f20b9c068879d21c61e440c0809b0b3e12dc256420b8f2a13cc04280f5198a03440f682190506082c1604a858a021ad253ec567089128c60418fee852309ec148497984f636bc31282631b010a461e282908c37161430d495192a2283a4a4c715115b1da48984511871622b21d1c2330049092e34785f9113a0a8c191851104960e8a491c7f317c6248c1078be8924723643298be091b3182400c47f38c8e006211fc479000508ae11f822b00691d5608f8cbe8007000c038409194fa024205ec0bd181d1b0631284f92575) (q (ReplayFast.packedGroup 6 0x347d0877f038213b43ce8f5705c23adc0e889388d4f13f4006852e8ce3114473546219cd6067c0908f9f0c423e2c6c0862b1f2d18be73584b7099a13e64a78e1880e7003449c807305e23e42039ce6b024206f43e181810b3e003449c82ff1f460bdc0398f990806422c90b85ff201901ce0de808100c613e4039462b87fa014472246219cd6176c7ce80fb0bae20947d08f971cee415c7cc859f08f63ac230dc59f20ad16560ee858502dd14266d88a151f1513b62b9857f0ea23e7a1fccf8d0fd63e421dfc1c30f6645dc41990e124360b848e6431b9f460b9c7c842d59b6a03cc8bd421199ba1b92103c6c90dd21b5c7c88fa305ce44020f6c5d51f3d065e2848f9e8223142c23781d51f3604442e9412d801a01cc1998fa28247041c7d041198baa3e72087c5751c623e82084c5d51f4101166f08045097e26a2078c6e50a59035e1eb8d8101fe337445b8055001a0b5426c8f5f24c247cc1678f9123aa3e32068c0f9224e026a01fc15b1d6d00e625f8c18801b00347d0803902123cba01cc00d1f42034406d80d701b20e4408a8e191f2239ac09187c300720adc15d831b1f1a3bdc0e28211055a068c0908e9c8073048c3c980d701b2036c1c88e19021e360401c803f02323e740788837107a02747cb8f9b096e4a9a091c0d701b2036c1c88e19021e22b46c0403f801a0344387859f0b6e034401f819d0f7d00fe08c8f9d001a3e841fc803f1c32048c797810f1b0217547cf812d02b63adc0f69229032e3bda0f6c62b0f85065e08a8f91021e36041fc831b12d504b60068fa101a207140e38ef71d6e0e0c8fd4123801a3e84084c119020f17647ce403f82323e740068fa102121882006c0d107f204641038f2f04ba00347cb81071b022ae43c19177007e3bdc09182071e5e00fc77b819f1cd500fe0068f9707f2046410381071b022ae43c18815007e03447ce80d7025a065c3e484ec8223167c2674107840e3cbc0838e1903da044201fc207007e0efc08381b4877f00fc77b819d001a3e5c06882071e5e09741fc81191b022ae43c191770247420c2cf84850302048c75b403f833a00347cb80d1040e3cbc12e870d0e121c3c1fc81191f3a03c406c8cdd0b2a360402e8ab9197a444470c810b007e02940538f91077e3d047c68f9b09d243722cac19d022300347cb83f902323e7408881071f22386425f8d190f3220a472c87d8801b003403d8d8084bb06fc2428eb683db0694735411b9d623bda006c2071e5e097475b81bf00da017406881191f3a03c473b8f9909d6046c0858f9103da444486e8f8d0422165404280811f363bdc096800c8b2b01b41038f2f1cee3e6408d810b1f22017412e8eb7037e04647ce84eb03da4444413425d890a0342103c5951f2e034c06d80d908563e4406b83911c32043c6c083f902323e7412e84b709763e6c1fe82831dee081c30d896a840f034406c80d3056e0afc15d8f5f1f1a081c02b87970559165606d80d901ae0e4470c810f1b0204647ce85951dee32f430dc1a31cd5165606b80d901b60e4470c81191f3a12fc069842b1f22043c6c083f9063649b2276c59f09d90c6e068870d0e121c3c06c8cdd056e0aec18d44ed899e3e6a18dc3bf1f1907b61fc913881a303447cf81ed1c3204242ca8f2e83db18bc7cb81ed01a6036c27680d90c363cbc2158f91063636040688f9f07f204647ce8db524da1e0c3c682b7057e0aec40a88291ebe3e348ce89671f4619643388deb1f3518be0f680d301b613b406c861b1e5e10ac7c8831b1b0209761fc825d24d907b606980db09da036430d8f2f08563e4418d8d8107f204647ce84b7097612fc7cd8f97234219640f68fa309de0b9c3658db50f0620c435341ed896e13b408c8f9d09763e6c86d8cdd03d9186e0688f9f0b2b0464284c5db1f390c6e0688f9f02323e7408782658bb63cba068c4ed0f16386413280d11f2e04647ce84bf02223e441fc87611f46396441187910b29086646c842e81a309940878f2f02223e443c58e1900fe04647ce87351f3213ac03184ed01e2036c18d84b709763e6c1fe92090506167c77b81bd1cd6362c10c90e31f4603443e8862e863709940888f910f16386408c8f9d07f20c6c7af8d1b0f3220a472c85091f450c6e1fc8619003109963c584ed0236186a0f6ce5f04c9046e70c8d8102320774456811b0f261f3418081191f3a03c4841831b09763e6c2d88ef7034206f41ec81ec8f170fe408381091b023cbc89c84ed0e6a3e6401f8f970f061e2c3fb88e702123cbc0858f9102323e741fc80f10a221d847d188fb1f36194454b48fb85ce018c74281e31a41239e276810b1f22046447d8f9c807f042c7c881071b0204647ce8f9907f203c401f80710f1a444441488e711f71b2c3ec48e782323e740848f2f02163e44275806307f203c48be8f9b08de3bdc04081bd104f01cc3ecc7611f451cd627680db19ba1cd474544ed81b633742768f99005211b44e8907889db035c06c80db02323e747d085d91e5e0e4470c810f1b0200e408a8f9107f223ec7cd84ed0a3a239c7d182e723023e7425f8f971f22097615b82bf05763d7c7c6805704b913b647d8f9b01ae036406d81191f3a176479783911c32043c6c081151f2213b448382b7057e0aec7af8f8d14e6259c7d1865905ce1b2c68f87d9104d241e06b80d901b6) (ReplayFast.packedGroup 6 0x39ac00a8ef70242011470c8f9f001a02d40ce8f8b0f4e45dc0398f2f04ca12c42cf8181017e070c87a8eb702ae3602039ce6b1f3e005477b81211f161eac2ed8f9d00e607642ca426599ba1d641104109a1b600540228e19011a0034930805507fa468472e856b0366112c24b81cf068e245200ac0451c323e7c046800d02123e7415d8fa10a0e16c40ea80ef25520b847cb847d002a06743e4801d016a02cc25b82b706660bc47d18f9109de1e9200ac1091f3a3e7c0228e1905763e8428385b125523e5c23e8e6b0aba01240ea800d011a03bc1be8eb7023e3e2c3d387b122361f7c403910b1f32417499c84b7085a005414b8f29035e099214bc65905c20ebc15482971f190df60228e1905763e8487d81af1e5e04240cb423b868e08ea15dc10903da3e72084c00d008a38640848fa1099a121c15d86e102210aee00680451c3204247d08f9f035e175c7974109899a02342d881d5050613ec01880210c06430405b8347127d01160228f2f027e3e8408480451e5e04fc7d08e6b034a004c7cf859503b201cc3d58620808b3e7c0468e6b008a360407990711f3211ec6da82bb1dee068c41283f90026186c7cb42bb890e0114088823f84ee3e82084c46f1ded011683880451f2e18ac08440459f323e7c0ab8eb70af239ac0ee855d08e6081402285e0840b447c83e8db082133e7c7358f9d0026068c77b8277021104fe2eb8f9e82233e7c7cd81110231046e73581cb03a2046c79741119f3e360400684fd0a5e39ac01d800d19ba12dc26684c9099638647cb848105aa06740d281a31e5e3bdc45b8d4a81873b1c7cc403981e624aa009c13f1f2204446c080390026015c73580c302423bdc08f8eb70c3208fc4b582b70576081211fcd8100ae02247ce8cdd0686120c1fd8eb91f3e11ac8fd85670e6504fe13780138026044673580c3023e3adc7ce815f02ae09947cf4013802611546c040138f86360473580c3023e3adc0908ef703a2004c01c8f9d01f20104047800d163e18d48bf87830f0a1f7c3c892251f360df428285071f323e8423085d90ae63cbc068c15b1f3d030e01c80d11f3a39ac02081111f3e08fc2ad80c31b020b546da84b70f0a435c09f855708861c7c32986ee8afb0ff4712905c81873e7401c81111f3e08fc73580410afa12dc2ea813f0f4e45dc08483fd1cd60a0c90488af1dee167c6c580c31e5d17562be84b70072014411f83fd0aae11122becf9d02223e7c11f855b01f239ac020809b0f261eac09f85871245156e23b84bfa0e23e6211fc1111f3e3e7407c8e6b00823e6c25d809b0f261eac09f8593007239ac0208f9d1f3e3e6c25d823f1b0201442ab808f0b0e39547cc83fb19e108fe24182d482233e7407c8e6b008204446c0823f1f36469c912423f822236040688f9d1cd601048388343097e0b52088c5850072103c7ce8e6b02ca3cbc0af8eb702223e64275823f1f3602340688f9d0bb23e84283846f1dee0dd428c84bf8a3a14421bac05f1cd601040069105069b0b8435a423f81f2010425d809b1a821e4c3db8d290afa157a088c03902ca3cbc7ce8e770fa100e67ce8e6b00823e5c65e8d191b021e4c3c787ab0f6e205401c847108fa3e647cf823f005241c409f813d1f463e6c2ad8deb0cb605940af8f2f1d6e255c74a8d2880733e747cb8d190f1e20543c987ab197a360425f8e6b0082023c01c8f9f047e04f41a68f9920e2248c7cd84dd02ca133c4e185c1036204447d0434d9a321e4c400880d0f1e12fc03f806307e6033c21787710623086c8f5423f9cd6047c3a840399a321e4c3d580f90aba3e2c009803881a33e7407c8e6b00820d347cf80d11f2e11f42ae8d1900721e4c009831081a30d347cf8f9d01a20fec32585d51df63e82068c34d1f3e1b247ce80f91cd601040478f9908ee13ac06884b709763e6c04683fd0bb63cbc1ba828321b6482477b856b0b3e18b46c083f9047d18b61fe805108890dd67ce81091f3d0d361ba8f9d01f239ac020834d1f3241c47cd84bb01361e3c40a862d02ca39dc413cf2f0fa317647d0462da0e23e6c7ce8f97099e167c3168fa10bb21f360b28f2e8c5b142c74c434d8d923e74735804109d60d347cb84bf08e203421a6cf9d06ea39ac0b28f2f02be3adc08f834d1f3612ec6a085570caa16721a6ce6b06ea057c75b811f02ca3cbc028804107fa19441a684490f26155c18843759f3a39ac0208d81197a3e5c1ba8db505aa1e0c25b84bb22ee3e6c04690711f3218b47d0846f24123bdc2cf8d8b07f23cba316c5d9157a00fc79743759f3a360465e8f9719ba0d0c62a86370c5a19241fd859d0ace0dd4388437d801a41c41a186e906f91f0e6c08f5f1cc63e423dfc4c90d4d0fe673581a302421e0c3c291770f220fe40c047999cd63bdc0d18d811f2e32f47ce84fd22c50fe673581a3001a07147d085070d360f741fc46e59cd63adc10586e5096e253c3c788152256395c7cc90590f17192c72d46e59d6e082c31dc00d1fe63c6c814420b837e39ac08f805f034a0104042800d1a521ed43db907b0f22435c3e6894f027e04f425b84bd0aae3e5c02884451e360fc47d0820b0ef918be25b8487099213343178f971c321e4c3c8807f01ea1edc31d8ef7268a1b9231dce6b024218ec81a8ab10ea11b9637281d50b623b0a39acd291d6d1b967cc80631cd6))) (q (ReplayFast.packedGroup 6 0x76c006850108523e3413a827b1ebe3e443ec810103fe000c7cd8e6b001a19743f3845d0d92462470c401180a600547cf801108f6030a008c0fb1cd600ec7d081db001a014c28084291f1a48443c28791002238640d280990fd62c7c1378f9080231e1486b8783223639ac01d81db001a14042148f8d00063e6c0438f231a3a0ccc542828d056e06747d188ab05c23e447a7829523fe00446e34053802a065a01fc651003100567d080031f36021473580151f32018c278803f00a63e74040834302063864322827b02be3e4475b811f0dce3e8c17386cb0fae11647f340539f420146280800d042214d201fcfa11cd6003401f80511b0200ec07d80710f0a1e4402985010a5e12dc26a84f880a739ac7d080511b0200ec07d80710f1a20a43c19111007e00547cc8f9d0102386402a80951d6e06fc0ed8052812b3e8401f80811c3201540438f9d124600547cc80031f3613c41fb8e6b00a2360401d80fb00e21e0c3ef84630e461e34414911100c616140428cdd03b2014c0de825d1dee049c8fd8387233e00d40fd90810ee1014e04380031f3613c41fb87df08c6018c042800d10660b8409680ef1f22143c7d18a310d3e3e3405f852680a300fc006805100a6020470c8095033a39740598019087637943b2859c812b014c0408e191f3a00fc32280031f3600547cc84f100c6077404280951dee075405b850f1f4601cc17386cb15c902de043810300da000c7cd83f709e2018c042800d0ba603bc2cf82e10f3a1e6c40b88130926118c17f851d12f22b947c84095801a05d404a81b31cb902567ce806d096e384405b86e7012902de3f989cc812b000c7cd8063010a3e8c4bc830f1f21020673581a50025014e006803f02be3adc0018f9b002a3e6427881dd1cd6140429784b709aa38640d286e506ea05d40d88858807f000c7cd80151f320fdc2788f9700a6118c040803f01f604047c8804312f100fe04080031f3600547cc84f107ee3e5c01f87851cd601240318085001a01c46c086450f3a0b8404a80871509025600680810a02000c04a852e8103000c7cd80151f3213c41fb8f97007e208c3c2805308c6018c0ee80851f3a2ae408184b922fa360442186c90c3e39ac02480031f360b8434f8fa30a1e1b1c32c80190c123dfa029c0031f3600547cc83f7101600fe3e98e6b0092000c7cd800d007e3e74280852f096e086201fc7d30972086200ace8b0c9a142c23384051cee15b42ce4003a0e2014c70c803f1e5e39ac0d2801300063e5c02480150d4e12dc3178d8111660b52029c4bf007e3cbc02984cd1f3a12dc73580031f2e042477b8081024206f40cf80cf01f202dc046800d0699033e23884eb07e6018c081804910661e7c3bd87a70ffa203409e842f0622033a084c46f01f3014c2668f9d007e209a05bc053099a3e7401f8f2f0a0e1f42029c4bf016e36043708053007e11bc0d940b78d4e3e740018f9700a616fc01f8f2f1cd6121c42087830fbe45dc6f0846f1dee04840de819f20660602029c03f1e5e1a9c091403f80a6386401f84fd099a458a01fcf9d097e005405b803e817f12dc92640b789d6005405c80031f2e02dc6c088410f061ecc88880ff00ba00341f58fa108de125c77b82e10102070c3cf40b99cd6047c01f40b782ca0052029c003002a059402990711165014e00a80031cd6014c77b81a302ca36047cb804905aa12dc3cc405380fe0054735815b1d6e047c13b8fa1038e014c46182e120e23e643bf857f21de03cc07b80b59b0201ce13d8f9080a700540ad8eb704ee3e84735811f00063e5c7ce84bf08e213ac022c3eb0afe1ef44098f3a8007005473580451c3241c47cc87bf1f3a004c07c81a503463cbc77b81651b020d0c001878302b63adc55e823e808b0154268801507fa111454b859b0c8e1944353866d0dde3e7200ac0451c3201cc02680b7002a3e5c268857c802b02d40ce80b70806141400a8ef700a63e840e28e6b0242011470c8f9f1f161e9c8bb81810b3e02e425640b5808a3864039804d00a63e847cf800d016a02e62668118816f011470c8073009a014c7d08f9f1cd600347cc8573016e02d425b84cd09a23e747cb8de1259a43aa05bc0531f423e7c7cc857300e639ac00a8ef7024206742848f970c563e742ad892280e7014c7d084870221014e73580151dee04840228e191f3e003466e8073099a13442698f9d1f2e014c05880b71b0203fc87a819f1e5e125c83f817a816f01cc0228e1909a23e5c2668f9d096e3e7c73580b71f3243ac3fe87df2216176c75b81571e5d02de03980451c32014c0588e6b1f3e13447cb855d099a3e7423e856f002a3bdc20189c51f2e3e7c7ce847d096e0204735819f1e5e055c75b805f038609ec22d8f91061e3e8a029c0451c3201cc268856f1f2e003473580151dee048425b84cd1f3a014c059819d1f3e3e2c3d8880721d612fa029ce6b1f3e1574024847d009a014c6c08f5f10821e143e990d70866238c10e8a3280e7141c73580151dee04840228e191f3e00340848f9700e602e405b8dfd033a00846c08f8b104a12b43d380bf0b3e399a039ce6b02123e5c0248507002a3bdc0908081008a38647cf800d056e01cc010804d00a612b44578d811ebe167c32c805d09023ac4797849705c20a747c681ff05261fa43bc83f3097d01ce0848f970a0e) (q (ReplayFast.packedGroup 6 0x11dc7cb8f9d04f6347405f8f911e863862029c7611f32000c7cd83f709e23adc000805108ca01143da8817092a17bc72b80151cd6047c03180851f4622ac31182751ebe011c3ba820100a645b477b405380c6000c7cd80851cd6047c1fb80470eea07ec2788817092a19641de8f52808b000c7cd8f991d6e00041fb84f1002a39ac08f8063000a3cbc0428cdd02960fac558836b1f423bdc13a8f5f008e011424a88190ef207ec0ff8f8d0c6247e417b83bd23ee0f9c1f4875f141a0b3c3a74045801a0224199800319ba196402240519cd6047c0018f9b07ee13c40068cdd1016203c40b907b092a0fac55886591f423bdc0448333008b22ac31883bd0ebe0bf200aceb71f32000c7cd8e6b1b0200ec0228051002a441a028c0451cd6360401d80011d6e047c0018f9b1f320fdc2788063000a3cbc042834302923e8c0288fa1038e0fac66887b50f7a07ec40b8813092a119432c88ab0d4243bc07e80f31f2238641658e68808b01146c080011d6e000c7cd8f9909e20014797857f1f42014c1a18459219a41ac364859f029202cc72b8fa306f22072029c0051e5e073c735803b00063e6c7cc83f709e2014c7ce80ff00e21e0c3c687df102a20a49008e57092a01b429340539f32001479780031f3641ac029859f09aa395c4768e18808b39ac6c0803b00023adc08f80031f363e6427880051e5e3e5c45980451f4201cc7ce906b0b3e395c40c911100e901ce0028f2f039e000c7cd84f1108203fc3c1878d1bea20544148deb099e45f4036c6970b3e2bc47d14053801a3c6a00ac80f102641ec3c683251ead000675b800100233e7425b8cdd01e1000625b8e6b023e000c7cd8f9907ee018c0028f2f010a003425d84b91c323e5c02a8ac924c2091c0ce8ef70386004407f81051b023e440b282cb05a23e7c7c68f5f0af200040ff8cd08023070c735811f1f32001479780031f3600443da87b70f8218540c082e10b423e840e783910a1e3e8c17382eb1f220b2c7c640118386144c735811f00063e6c7cc84f100c6001479780851eae0fac2bc8fa11f3e073c0b28d81068600ec03880d7077e1e0a002c011000a041a007c19d21d1001600a8005012a3e5c00880031f3639ac05b80531c3203d425e894f0f261e3c2e087b7001e34a402e80811d6d014e00a8005012a00440e080031f3639ac05a8f9900a6185403687b700e502d605a855701820052036c0051cd602547cb8049002207040018f9b00a61854406911100d902de05a8557002a00140018f9b012a3e5c1fa8e6b0092004427981c1018638640608f9900a6185405b880d2222205c249841d00db01c4883806d1b0103060068cdd0181030e1fa84bd129e3a4424940c1a0aa008427f85330e9e14d43b5859c816f00140018f9b002213cc0e0808500c6014c3ce40b5802a00140018f9b012a3e5c1fa8e6b0092004427981c1010a0034108852d0a6a12dc27f8f9900c6014c3cf87b7100210b4039c8b302be13b439a405381f6040405a404d8c92167200ac0531f3d001604a8f97002216fc0018f9b1cd60034170804d000a36040368f9909fe4154236802d080a03bc0398f9f002a4acc326855d03a23bdc2de85a1156a30f2039c0051b020134006806d1f32415417084ff005a03bc03981d31ded01ce0028d81002201340af8eb700063e6c04a8f9707ea39ac0cf814f1036204425b863a80db13b4008400580da0254001800d19ba01cc45984ff08da02cc31985310c6e3e8c002884d05d61a8c7c64073812a01b41708f970022077400680b71f3213fc82a802d01de01cc0b540b79cd6012406080710f060b840018f9b09e600346fa8abd0c3e3adc05b8f9100e6030c28186dd01be0062061cfa30d3e02cc288407380063e6c0e89149023501360608e6b012a3e5c02480031f36013475b80731b02030c7cc88b30fe1030e170800d09fe4154016919680e7013475b8073016f003417182e71f1a3e8c04587e4809b032417080031f3602547cb83f51cd6012400884f30382021408f8d2919a21ed440b80b71b02082c70c804d1f2202cc061404d809a07ec0018f9b04da3d7c0ff8f8d0596493415784b70cb21252061c00d05ce05147d140b7a0f61e2433840b38dd21b5c18d4095802239ac04a8eb7016634a483d8789016e11446c040b7812a3adc00880b3016e000c7cd800d0416386426a8f230a5a14bc1908503063502de00880951d6e02cc735811f00063e6c27981c1010a43bc3eb80fb016902ce2bf80c2812b000c7cd801109e607040428e6b012a360401d80fb01663bdc0e880b70b3e066c87c80bf8112003417080ef0a063e8c17584b4816f3b1c7cc80951b0202cc77b81d1011203ec735803b00063e6c00884f303820214006845121f21e0c170881501de395c28184b71f4614b417386e91f2102ce6c08e6b00063e6c46f8010812b00440af813e8103057c6c040538bae00460018f9b002213c47cc84f500523e8a00ac1dd02dd004600a81dd02e639ac00a8f9f00223e5c2ae8fa100063e6c00680531f461b9c1998e19011212f46a081211ded014e73580111f2e01247d081db001a014c28084291f1a07740018f9b05d602041468089010e3bdc0d882231c32211425e91048103000c7cd8f8d0cba3e5c0068f9104ea3d7c8ff87ef103e008c25b852e80233e8402980111b02) (ReplayFast.packedGroup 6 0x46a091c2a10235048601a879724ed04760468908823719dc762867a81b30364899411988d611b40198b5e8223013c563410f809e033a084c5e10bba07742c281b90ade023c57e4107a242067c842404d831a013207cc58d0a7d02e634280b881ef0f6488e8301042e365416c40f38a963ab48b2818d01e20ff4457896f1cdd03c68df8236810302044e740e387fe29f206fc6050429035e00786f281a3230443e40cf8bea2ba2003c6bd000d03260458552818707f407140c18dbe1c7205fd0d1050240aa05cc955083e179c36240b7a06223e205ac06510c102ce10e8e06815f125c6e487a0813f2cf41ef8bbe8137069c4f44095916a2ba2036c06d143d02060078aa080eb1c1c653856880e7300c22c8c6680e3013c55540538f2a2a02015c5fb0c39003e3b38651001e00ac34484a50cfa303431e8679032606443598163138e350a015c6890056014c27084db00aa162c1e7844f089205e401985510e3a2514038406d940a2ce2029c3cf00da4a2c029406d8d1225fc029402b8d12003c93a80930b622c947f0400f80561294344806d13361274045800f0e9e1c0c50881db054a271c038c76115d501b62d8874f0e32024a015c68900561d3a029c3cd138d00ae38083bd0b75003e344802b001e28ec3b38e511b7a2bec190805305be0b64054829b0f96271c3764053801e1a243b3874f1ca236f457d8a3b0056014c14d82cd147d014e190870315f61a2416d80a906661bb42948420801f00ac34485b1093a003c03680530e9d01b6381832103b60f0421480a90a5601b2029c321001e12840468689044a0b7c8c980af053e00d2007c02b094212742d8808d0d120d4c0ed83c108520c5c14d80a905be288c3b3801d1ca2003a015c0531a7e1b7c2da87010aa201c4057802a80e328ec34484e10dc606a44e3406d8d120b6c16f8867053e246a029c8e5009e024a028c68b031a2a6c84687670e060c842e3899f08421d841c986ec809b34ec1e0404982d22cca022c9fb05050106119824a802f0f443b38689133a1bb200ac057088d004e05882c10b45004601980210485003e12781de801b156435240058d0a2e2a001cebb12c9000600180151f3a00040098467080a11b40028f97001e360400684811f3e14d42b6804c800739ac0078d81007601d40018f9b002200147cb83f51cd6003c6c0803b0f0a1f4c10c4011802200560018f9b000a3e5c1fa800f1b0203fc23f84b911b24b7a009c0051f2e003c6c0800100063e6c27f850b1f3a3e8423f884112461e0c2e08ad2800b00041fd8ec708ce3e742858fa103da00041fd846708b631540028f2f0172056c000850b1f42003c6c08ec71f3a03fc7d184e70c3e39ac01d80031f36021475b81c7002a004c7c882e721f100560078d8101fe3e8c0018f9b010a3e3445582eb1fbe1ffc35540138002142c7d08eb701d603b40028f2f00063e6c73580130f061ecc8bb875506d60f9c12f83d503063bda009c00f1b0203fc6e98e6a801f00547cf8001001e0fec0028f2f001a055c75b810f1cd6047c0018f9b00263e742748085018e09d413d8fa31ebe3e4417381050d9643bc3f381c71f1a3e84285869a801f39ac7cb804900063e6c1fa80131f3a12e400a8f9f0aba11f421688030f5a001479780171782055c26e8eb7023e003c7c540178ade005600287cc80270014797816500023b1c0028f2f0026055c75b40139f3e3e5c00084ff000a3cbc66e82751ebe004c7f88e18802739ac08f805f00063e6c1fa8049000a3cbc0428015002e1dd43fb87b5002500560018f9b07ea12f4735855d00920104218811f000a3cbc10d81410f4e00543d740419cd6001479788050ffa00563fb87b30027447c7d08207219900060028f2f0002055c0028f2f00023e646c0801308f60342009ce6b0076004c0018f9b22b23e62009c0051e5e00040e58f99001a004c00a8f9f0ae63e840fc80411f3a41ac1e280051e5e072c0018f1123f616ea020cf99002a3e7c00080051e5e055c6c0847b1cd600ec0e585710aee000c7cd83f700c6021407f80710b0e1e0c3c287df21ae48040228155023a1dc40208140808b3e6400a8f9f00020014797801302ae360423d8e6b007603fc03887830f0a1e4440a85731f4201cc7cb800d039607e466e8151008a386456484d920fd01160028f2f0002072c7cc80031f3639ac4fc84bb1dee481c72b4015800a3cbc0ad800080270014797800102b600546c0819d1f323e7c23d85731f42014400e8203003600147978f990026011470c8f9d00aa01cc7cb40519f323e7c2b98fa1002a36047cc8f9f08f600147978001039601447888001025639ac01d819d000a3cbc0018f9b1f320fdc03180850026386404381af008a3bdc7ce812101fe01cc0388f970f060ffc3b881fb006901467cf919b0d71004e0028f2f00063e6c7cc83f709e200340098db50a0241ac3c1869b0b3e1d8440a88ab093101161e88358808317cc19c86fa802b0014797815700033e640028f2f1d6e0054000857902ca3e7a000c015000239ac75b811f00063e6c7cc83f709e2018c0028f2f010a014488380450f6a205c3c88e57092a167c32c80531f42168477b806d033a06bc70c8041013603dc04f87751f220adc0fd82891cd23e32036c0051e5e07240e38e6b023e000c7cd84f1010a06640b28f9f040a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c613b86fa82871ca404a8335026e2194397806b02921c6c0a186fb0bde30941b48c02828704dc32886810b821ca4397806b029216741cd8205179e0a1c28841378e520254397806b0e6204dc0a1827702e221946ce8b2c82e31ca4397806b026e050c13b809502921cc40fb8b23166617040b88b27066e2bb4591879502a623f20b8c7290e5e01ac09b814304ee21940b842778bd217bc63f41f7812a1ca4432833502e31c6c37d41438e5204dc43281490e361c14346859d03ee2f74491816f0b82157c20785830c3a050c13a827302e107de394872f00d6052413b865103ed09de13b8f2d18cd09de7968c4f150e31ca0fbcc691f4a31d209bc7290e5e01ac0a4868303ee04dc2ce839b0ca231a463a8511040b116438285c1206a121c0b19024826f07dc3948865012a1cbc0358731040a2d0463481371901081610286830e5221940a487050d5e006433a848704ee220462f4277a06a220463742058e521cbc0358c33187a3e9400c41f78e52219404a872f00d60524398871b03ee2c8c19a820523da3112102cc33187a1704364859d17ba23bc1cd8521204a2a9481141f78d921ca443280950e5e01ac398871b03ee2cb46e28c5f040a36344f442058e5201944a481a7175507de3418729029207dc1028a4318dd081610287290d062524522816f04db29848eb8bb0840b1ca40fb820518de05bc1368e70840b1ca4397806b0292013c2e092c104ee39c4032840f040909de3948e0503ba09948f8818e84cb1da458d41f79b1e05bc3418a44812b1ca4397806b009e2b345608265019e025456f8b21156607dc507817f07561a0c12f8a4515ad097e38287070c821d6c8b541f78e521cbc035804f159a2b7c5908ab311521cc4540871b04be1a442cb91eb0756085c0fb4095809e1ca45608acd0e0a0254119868f0c3a2aac136c40f212502563948265009e033c5078095152a2a6204ac72904ca1cbc03580950d022dca04ac04f141e0eac04a85ef0cc20f0c79542658e52013c132865115bd09960278729158205245828aaa84bf2a2c19e853b23d909763ae893e849f319c50d91ee8093012459f423f965a0a3c4d841f78e0a1c241b782a326423cc44c341f18e62163a0a4c7291aa102f620880bc802b0f0c26f864d002a0ea432a86530a5a3a2c00c885502ca0e7200aca0b07c605241e292370c9a02bc32a83450a1a00540b284de802b1ca432980190e26013c4ee91af23b200546e140af83e207dc39787690d760f0c704888f0bfe0f1c05788da83e30e9c0f8823f0caa137c42a852d02ca00644d9839c847f07c411f424796f60874545423f83ee08fc32b41f190e619441e2865300d607c429686ef21a224b480a903723ba0004312900082d321440b48e131c5508fe33f9153078a0f0c91b86b0846f1a045384219a33e145a10ac17d11b5084614883ee841f1cbc197420b86121b2437786d2840f1c8c334420593a62aac6a78bdc8393071c0e440c19a7e030200bc6e90dae005a040c00f0102024c24d8e9884070c9c9684201a63216720cbc5990b2630f2088c11104023162088c1fb022230b40cc8922822304441cc90ac822323d40358111056230b2088c8f500d6044463181971245044647a806b0cce044452c82011d7a3162100c65303f721cc03541ed83da21cc5d141ed83f61cc40f68ba10eca2e1471485850a7d07ee1018b9b03f62e8c1028201173a013c3958a8f18c228a2102c201173a080c5cd8b851a4a2e42101c1fb0ca62e8a100c64d174607ee94b8af283db192c5ce8655041e2e8a0edc439005507662ce8b1883ab1a347c941d18dfe1c546a6407f80fe1b02092c07f0249073e03f877a839701fc97a41c980fe43ba0e2c07f0ef9070e03f879e835f01fc3bc41a980fe432a0d3ca5f245631a205fc51d1ade053c34a8217017d068e5cb814e80d34a7c3a68068832719540c9419b8326194c636419383260ac461d816f0333164c582419385621d94394816f032603e461441978eca1ca42c9853e832705bc5248b0482af055c5d784df0b0a05bc1588c3b084627b42af41578562064c0ab816f1732363c5d24157856218241e281570e522c1c0b741938e5205bc0278ab7160e2a420c8c33724bd060e04b8dba830306047ea8c5283031cf44428ab482e72dac035416f87162fcc38f801882d3214449282bd1ed1058e3ad867482af30d447a8c3d0eda0ea43268c3718c2292c8f481dd09be16146b08bd2810b1f840424151866e36440a7c51d0646103c41c83a10d9905064818084827f0c2409ecd9921a104b64498d74810b191c03540839566269404b8a0e80ff21cc027886d109604b4479807f1e1e21a203fc13f00fe22f404183cb11ad020e09f814080ff04fc09e813f00fe222c09f8085010605444c18ef112e201944988f49029d054609f88cb11ae0cd444e82b512e2258c48889270e4a47b448f85390a7a103c2b6894a80ff04b409f88f300fe020c6e78f7512e2053e328898882970e647e24145a31e0d4c1e7823a827f1d94389813f0e9d0506465813c827f013c436413d809e229a096c04f025a229c1e188cb11ad04b6027886d053104ae15186852379048e385854f0a96153409187390c4e00d2079c0f32389047607689bc815b1a0c26d84e5015a0472093c9d703d22e52091c0330d0a1814091411b8116) (q (ReplayFast.packedGroup 6 0x1c4c03886d90cae187c00c822909fe086c38a871300e21b6432b861f045213fc8d880190db21c5438980710cae187c11486330c72008c240821319be4b6c86f878324dd008e27f805d008633d46898ce501fa0b9c06180090fb61f746588817021a4b9495885311a1a341c25b802309ea33a40e181bb085108a600c80430e2a1c5c114822f046108de1338c96846333d468484751a0e110c26a8cb11a0200241338ce4845f006402187150e2e120423d8d0519de110c26a84b7195e0afc21f42299922333c23d8cd48437335424091b11999084e0218c95090233b2105c0430a6a14b418a810d03e233d46728009196107c600c85991ad901c613981f119f2325c38a87170e322cc40ef84b700e2004415b843e83e3325c3898717003212042ce8d0081ff11d400c407199f21354656404384de01c402186e9114101c6038827919fd01c613d80190e2a1c4c13c826301fe01c432b40438dd2010c983417390e6227a0a0c57506e503fe30f8c970002332c07f8479226e33ec3c1863321be4ad468140d1896e253a038c2790e2a1c5c3a68c970dd233fc00c847f08f233e467d844323ba4ac4270402799fe11e467d40198716006438f80710032009c5c781f10d1e034407b8b5881a300fc28880d113a607c40b9889d1806050406889d303e2227401f8173031a07dc3778d511be617920fbc18d0a9641a20a0cb63028107c65208173004e2e3c01f820b0a21002e7f4843b047208a40054173804e00fc28880d113a60064032831281a300fc0138511171e0fb452081f1180600640b9840717ba034410941f1803205cc19b819d004e2e3c01f85110cb24a245ee8227179e30fc2c291cb137505ce5ac8525007e009c2888b8f02e60fb4520417380320cd43478027171e00fc28881e906b6085c1ef824b0602300c323817305b1009e0138aab03ee274c10d8bdd027207c210dc03f0a22086c5208027155607dc4e98019078a2c2c8cc821726322f3c3778d9723ea068c5628b628437164400c421382a22f3a0fbc1f707862d620fbc03f0a2207dc5208019042602146014213804e2aac00c803f0a220f1458581a312922f3a0fbc027155600fc288891d063a44740fb82171806004c10991b7179e1bbc04780ab0542053c263840f0016227a0fbc03f0a22006432381731bb507c694a826a83b321cc62281d90caa310a0ecc873188a1d9403991cf0b0a00644398c450eca01cc29f41c58eda1ca426f85850ca614fc00c417f829221cc627817f0caa31320bfc873189e1d943048073185e03e400c41498c12066400c41458116023488b414386a226aa052c2a30d0a029416e8835063e08c40a18b29011a05120a1c2a30d0a029416e8231106a0c7c0448142814b021c05280ab028a050e0c48185047504de34186bf13790256190868b1dde1ada039c1f102921ca4398872f0e0a1c1c04a81370286251412f81c503b207dc0bf80730e521cbc035869704362244491421b8e521cbc331806a80e71b240358c6718fe1a342ce8c0314ce01cc29092c12126408c2df840f0a6a382c2db861d022647ec139816a82ff07dc0ec81c5026e050c12f80950e521cbc035871b02fe372c633417f8e521cbc03585e9066a1c6c6e2817f0a76297c944822f13d107de0ec81370286097c394872f046e01aa0ecc1430e521bf40ec8fd318a1076609b814304be052439481d918ce3224848865118fe108c00c41d9812a071409b81430e521cbc03586fd066a21ec29d8c690ece003c5b8904b0481071609b81430b3e025439481490e622c8c02487290e5e01ac2f78731165a14ec38d823f211a45bc57641438e521cc40a18b23165a2c5c4168b0a82871ca40e281430e5e303c0358bdd1a4a19446224143838a19440a181d904361ca4397806b0a76025419a81f7084a21ec612421b83b2071439787050d5e19fc33a91dd0e521cbc03581490b3a110c00c889f203634944f841d98e52050c04a81c5066a1cbc03581490e0a0764357867f0cea47742ce84430032227c46341d98a7601ac43d8c7e838b050c04a8335026e05240ec821b0a761ca419a872f00d61c6c12e8277127614ec19a859f164225b45bd855f21662a4c37d8427082e04d42f981c521c6362c89a4277a3da308212ec729211a097414789d684bb2c8453d89f684371ca46228c0f0e520524397806b012a314428e85e9128e1c6c366869f0d3a47b454982870c1e247c63b85470a8a1724025821b0202073a102c70504b90766394872f00d607646288205046f313c7968bdc840b1cbc394814903b2303c628851d0b3a23bc1cd8a3683b3050c0ec81f7829242420ecc1430a76025419a87290e5e01ac382840f03ee21ec6128237179e0e6c0ec41f7881e050c04a81490e5210740fb83230b3a14b43778273202107de394853b066a1cbc035887b1805050e09b8729029230cc60b8143083a248a0a1c729182e1cbc035814318d2194462f8d251245050e3948c170e0e0a1c57f8838826f1ca40a48865026e050c6198c17227e248a0a1c1370e520524398814316462c5c1b48b0a82e3349460d41438e361ca4397806b012a21946e281370e5205240a18c3d188a303c2e082870ca231420a1c1370e52050c0b7882d1835050e04a8335026e1ca4432872f00d6052438d87050b82050c610817112821abc33f88c50ce9) (ReplayFast.packedGroup 6 0x16fc2c2828684e72b1441c426d94ca013c56f8c8104e227dc1378b7b0de22ee465b81dd04de09b45bd4271988a013c56f813910ad09be12e802484db06cc0278adf04d705d4890425f809e2b7a12ec0a514ca0f0c5dc825d008608c4640818d10c509760528a6507862ee462f825d0ece32042e090a715c232da12ec20b0b3e013c56f83c318be2ee42a183cb24562ce464087270cfe1abc0ae8643139201cc0b385e70195095e7ea818f152509061f08018843319344d94199803209045d3821903320ac40f642418ca60862009d11d042e004a10cc873175500260048218847f0024390423b80123b5211cc009245d08860048220845b0024116423780123ba2118c00916f100de0048036845f002456d422980121aa210dc0091535085600483e4842700242e1420d80123bfa105c009236507c60048e3a83a3002442641cb801224820e3c0090b65070e00491d883770024909419b801242a20cbc0091e05064e004820c830300248cf4171801241fa0b7c0090e9d059e004871082c3269454590651599055e004874f0ea61c4207ccc81155a49e2010c01f0042181a068c4e309fe2872005c43b118234bc00540b98d5e124203bc79101a101c64ee8018808701c40c9804280e3010c0388655033501c60b780430eca1ca432980f918a5010e439807702de05840218c6f18ea055c60d841f00e2257c05c8c7282c3085c038868b06420b7c04781571836010c3e38c6e80ef05840278ad7223a0f2c5ba4071809e2b5c021807118dd010e021868f02ae306c03b8c730bf239c43288019081e1b1463a407780ee010c323806b04661a3c34b9155050222e416c4043809e2b5c530804316ea194463a8157183602140a88c7280870f0c021802514c2194463a8bb102ae02fc60d4161966646640278ad682af055c0ac8c7482af0024021815714c2170c2058bb082af05840ab8c6e82c305bc0218065129209b20acc0091fa504ce28d801881fb1eec00c40c388460062021c0430caa030a021c0c3008603f40998bb081fb03f485289ee82af013c75e8ad681fb03f40c041338ca20602082d01923d903f632880c38186066c4398c74818703f4021816f1f06030c5d840fd820a05bc07e8f8313dd03f607e810583d205bc2908105026629242f241478d0228d2061c157018504ce6b1858d18ad04162908d5a81fb064c32989ea8187194c5d6407d8012412a021c3c5008605ba038cebd14c1010e439804300e231bc599804f15ae29fc3b48873008601c4637807d1bc6306c20f8d2512be01ac12b8c7280fb21cc021804f15ae27bc0998c3c80e3010c43980c31836006403e843b00e21da403981970a7d01f643980430c8e01ac03888730086164429083c30d9a1a5434b8c73064601f486840c390e6010c2c88a6113de01c404b816f1e32121c323885d00d61a5434b892d18e501c602180c300e231d447a8c6c80e301c407e8105008630f402189ef02673634599410581fa030c03888f5165e27ac6c68c3481fb21cc061804318de010c3b7816f0c96113c0b8806a818f349401f40c3808621cc03bc65118e901c6027804315aa2b5c47a8651159d010e00c804f10aa010c55b8ac31b1e194c56740438326010c3298c528087064c02184df0b0a194c14789ea8087215461a864f038a30ea004d2b70db20022014c11320c50026004827d1a01005e089814680134adc038801700ee002402187490e9a00a437640778186005e00b80190e2a1c5c22184d7018d005e00b86d91a11005e38b87150e9a25fc00c847909ae344400486d71a2614ac03b85010e061c4c4398215002e1084424864b19ca1894035407780121bf43a48d8700ed031e95e85ec81871e2c0044077a56e002402187490e9a1bb400c802900ee1b6497e4077a56e01c638987170b3a3282013c87318a1008e43992fa8013006403b802700461c5437e87130e2e01c464f8c93020a0b940618c99088612dc0638c910cae07f430f92d300121f6c3f187dd1916205c40992b12596326c0e88c9d09d60fdc30a8e5708ca172c3b08ca2818f01c496740c380e24b3c0118071193e11c464d87150e26195c3198ca509de187c23e8ca100ee04140138c93008609fc6488161039632340df8167191d01c60118071018609cc67f40c38e2a1c4c01186570c3e009c671804325d601dc0618cd280e301dc01387150e2e11fc23c807119be338422192b11d72031c25b8cab198e339c17386cb1e2d01c623c847f00e209cc67c87171d7233ea038c07705ca120c23f80270046010c38a871304fe195c07e8071199a335495880c71cee05846548cd919ae32e427781c7026503f630f804325d6030e13892da80ef009c01180430e2a1c4c38b8cf3192a336c97580770f06437c061847f08f233b46778eb9018e195c6648cf72359030e0218cb510e6030c38987190e2e010c67583a707b24c92061c023008633cc64a804319d6067401d80c319764adc67a816719860f6481e40c3808605840ac8cf50bb6330a03bc0770086210467687150e2e1d3423c844319de4ac42714027804e1c544bd4027846e008c31c8267004d01c69808cd2804f009c00c405d822e1a6a011c0710e2a1c4c00c86d90cae187c0118ca11922017464c8473193613fc31c820a80bb324465080430e2a1c5c3a6844309aa0b7c0f840238e2a))) (q (ReplayFast.packedGroup 6 0xb2c98b8226812b089c94a829281030bf410e82fe80a326bc028868b137e013c04080510336085c1e783cd00e60b0c006865103a22bec04a42df8a3200620e8c045024e211c0624081809e01440e888d300fa1bac04041d183a2080e328804483a30064007804303360742028c32100a1074670180c583da4294035405180a20a8c17b808b0d161d9c1e78de300e6031410186b680a3066c19481d100a2049a0e8c01905461944022841f065200341dc82f701161a2c16f80510dc21d9c1e78975088601cc35b85c70b3a04340e8824085bf1a2c6c982de86530a8c0068651008a17ac140819b00860ca49428127824e0f6c171432985460034328804505ee0f3c4d7839b02e6036c6c9832887370f3c1cd43b392be00321d0c3db05990e7e022817312bd0e768f581fa818b00343289279008902064cc808101890e6e6ff868b079a26bc03986b68317062c02143999136010a1c9c64700890e3e32381fa835721cc0d5425f90e6097a022c87300890586439816081f321cc07c404990e60122123c873048d02164398084810721cc04141a790e6069a029c87300a5049e439812680db21cc036409b90e6026a04fc873013d0e364398950871721cc3ca412f90e604ba1c3c8731ea10cc6439833086fb21cc556437990e635e21bac8730ddd0da6439838c847b21cc11e436390e615221acc87326490b1643982c486a721cc499434d90e622a21a5c87311450d2643988be868721cc444433d90e62572197c87312b10c9e439898a864b21cc619431f90e631a218dc87316590c5e4398b70862b21cc566431390e62d1a188c873177d0c3e4398c0e860b21cc58b42ff90e6291a17ec87315650bae4398c1685c721cc5ca42e190e6309a16ec87313ad0b564398a0085a321cc4cb42cd90e62a62165c87315150b064398a80857721cc56042b590e62be2158c87316450abe4398a54855321cc53742a590e628ba150c87311190a7e4398b5c853b21cc512429b90e62e0214cc87315d90a5e4398b68852b21cc46a429390e6287a148c87316810a3e43989c0851321cc4dc428390e6297a113c873141d06de43989a482ff21cc4f440f190e626c2035c87313c50036439800d16fe03c4035400d90e6319c00689ff02fe4194021417f90e606dc633800d02fe03c45de89ff050616442df8a6d0ca23ee464484871b2e089c61241b790e6013c1d5800d036d0a0e439817f0032163432890bf191108fe11f84ae82ff21cc02783ab001a27fc022817f01e22ef43b48985078a2cfc19a90bd078e0f0c1e480ef16fe0ed4127c17502ee2c3c02141b7849e313a09ac873066a385402240f39ac60062078c8731b120036439828d177a013c1d5828310e60034035c3c317790036439800d009e0eac078804301e6009414488bb189e14f434781f1184a32244c083cb167e4a548cc83db07b204d409d821703c607ac180830505be191c047806b1e3236742f98488801b21cc07981f1184a03c4021865102ba011462784250a7a00342af40f390e603c402180250ece32241448065036d03c60c681b310e6009410d8c8903ba03cc078800d15263092144c873008a21cc644828903e2309428e8043051e319c2e08108851f21cc14481f111050a264398043004a322402783ab0ed22ef41e58b3f0f9e06de612828902ea06dc0d9808f03ba3c642d090c2851344ac633428390e61ab45bf402b8d1a10dc015427991d2010a126c54b0085071e1a58166815b245c056412382ce3cc41268f4d049a0a8c0e3411b8a96153438586850236048a139d1c5008509c634884e10faa136a137c48704db16d4021425d8c02010a11bc30507b1082e20e801883570eac5078a8b010a033a06ec5890031011606e8c21035601140ce828f0086317c2a185c120a231fc12e8b7b051209e42d3418f8b0a29e400c4045808a063a0d5cc4504e227dc147804301ba30840c8c1ab0031037602280dd051e063e0c7804507b62ee206ec045177203740c8840b04dd06460218c5f003227dc02282f3177103760218b7b01ba0e7c4fb40dd96f6013c56f8013008a2ee453280dd2456320206ec0dd0086317c1b180191f4a01aa06ecb7b009e2b7c63f801303222992022c04f15be1da411b83c316f6037402289f704161e1c0fa8e112245011606e83c316f6013c56f823714ca0114640826d0032148462f90650b1a010c2ee854b0b7e45ac14840dd851a27dc1e18b7b01ba0a0a11bc3c3009e2b7c5bd8337008a08dc147821313ee09cc149423780861da403e823706922942141c28d13ee0a0c1e18b7a8507013c56f8407188903761398045852a19fc5b982950656192c035867f0d5e00640cd8c5f08b2148c72d897301720f0c1e483c70d62140428f8359131a0434141804501ba27da14ac64b03360f0c3c38b7b14ca013c56f806b078a2ce462f872318fe17bc577916f1076199402185390e8d080e10b820285274a24622429198fe2884300428f809e2b7c1498b7b05220a3a149c5c5052323fc1448b7b031a07d40d9428f8d5a2ee2144c289051b1da4108428994ca2ee4144838f15be0cdc88e83b307b10a265dc8b39009e2b7c073c0e722390a0e1168171112e1a4a13cc9f70b0a25cc1d784b7239615ac2b787430246103c0478349098909de24389e7107109ce6408c21094e09cc2438fb92396) (q (ReplayFast.packedGroup 6 0xd24804422b9bca1d640ab83b104f2010c046870b081208aa1d9c48f10e21a5c1a2422b8d1e048411589170c390ec60ab8208875749e400643a181d6036c07088cc8737123c00643878526025c1824373a52a03c21b8d29505210db66d78ffd01fe401a1afcd3701fe3a0a1a6c0c3212104ce067813305f90d2680985a11e110d1681a831e86431304040431d86020c8418e809e865b09342b5432b89fa2402194c5010eed0c66126826c85ef074410442d9923e07ea049c09303d108fe85281b682ef429c18a409385b20bf401980cf00461da40bb82f7049a08841d58319078a09b411f8092863309342df82870b0a42c42b491a1040508fe39789b504da1b0c11f42f785fa00cc0678073019619bc4da40cb8066033c2df80ca85e71afc0e1819326e105de16c81b700460b2c0bb876905fa08841d5928106290b6610981e9836e0b340f483a0803311c400c42cf8a2a0062153c47900310a8623f801884cf120400c425f882a0062124c413003108ee29080188463116400c422d8b1a006210fc5930031086e2cf8554842b167c86040438b6e010a104c5b90085080e2dd804283ef16f402141d1894a010a0e1c4a90085061e0c38042837716b4021419b8956010a0c9c5cf008506362d8804282fb16bc0214157831a010a0a3c551008504de9878146823b180c25140ed806617c2072c0ed026d02d698780b4816f00cc1a240518d060472026c145121d008e011804d00a200cc0678213016e06dc1668e4701e502de01191bf009b010c0198156804702dc00682fd0046010c247815880470134072804505fa00cc067817d004620e20bec3c300660bf406780b70a9607dc16681b7187e22c441c404d8066033c17e80b7001a121c247804302fa391c1e182cd187e06dc478804d0eb205bc16791ba82fb0bf405b800d091e010c2438033019e3ab47dc81b7078616fc166815d83d2430a072c38f0066033c05b800d1e5a006205bc0e5016e1a5417e80331c42033a072c34d122207ec05a88f92062011205bc91103f6435402280b705fa349400c40d781ae033c0ab804301ca0c5472382bb2122103c29b85410a261c2c7ad86cc82af033c0ab801882b340d418a41578a4225a418a40e590ea47140fd840f0876247c02240d78596003406b83c5262e0b0206bc0cf24560b3206ac8910031032e7238286818f40ec16840c18e961a3c71e804503f61a5c2bd40a986ae42941ac4093890e240c0fd4083a52a0c12037c58506ea1792028c03300de1a442a5894502de014401783510842055c104890a80df1a442509311086a3ee405490631e7d01468e2843d0eb2030201fc2d103d20a92019c655001f05640078651008a013c32581fb00660bf463082fe80671944022864b018e07ea007c64b03f61d9c328807d135e011400780c7061d003e027876700fa003c32880450c9607ec6df82fd053e17a410382ea801f0144007876702ba056432581fb009e0f2c3288045006636fc15d82b11b9e0aba019c0cb05f9003e072803300de003c04980d501ae020c01f40d78caa194412f40d5809e195417e4083809e024c072803300de003c10d87c70caa020a049c65104360394019806f001e19540228093018e032e17f8dcf0609024e325865503f501be32a86510c9600640fd8045012601bc3b080e500660f341e7821b02fa1d9c69281270d12271c3768953065a0db2049c0e50436013c065406f8ca201bc207804504620eca037c76700de1d8c03980d501ad01be02780e500661abc04986950d5e1b5c36a800d008605f432884db008a01bc09340d78ca2010c10d804f02fa192c0fd800d008a49e400c80d7008a08747d2828282fb03941e1803281cb006410d86510c960f2c0ac865503f6011469280e4824b3d1c3a28f5481cb013c17f829f091a0bf206bc315036e0bcc16640cb808a0a841a68dcf069102e602781c3089100de0c982fa80671954325804f03f6099c065800d0ca219fc3579153008a086c01980d7006e1c2c38286050172171c2e8801912a622943358f1b1612085413f8d25144e0bac6c7830e806f035c6c280371eda0ab455788a4806f3614153867f0d5e19d406b80370ebe436c0dd4037845a0d7a019c21b01960034357867f0ece039401b87051b0a19d40929099006620bc25686ed01d642d2092c523078e264c41740e5819600348a986af0cfe0394195817d0d610396065800d0d5e19fc3b380e50dda0c647c2886a81cb086c065800d01ca1d9c11d40cb809e194402280cb0c9607ec00c8d2502b20bf2065c03f0436080c0658651008a192c0fd88531a4a0bfa065c0cb0ca2011424683288197086c0658651008a0abc44b80191506304c16840cb84360b64328804503360cdc0658e150525032e16c819b009e1944022821b0c9607ec2f786c9026a0a94392833703a20254065911d07b20f6c124821f03d6078c1b99039076204943fa419b809e086c0cd42d98436013c165829d0407374410142678c9640dc131826105ee0b6413342c3866e0cd414c426786e20064133864b03f6013c81b82c3070e0c5408c844c86e3192c81b8d850c0a0bea161c651008a192c0fd824518c20b0a17bc651008a013c33f868b001a0dc46e882f686e3066c0064329826a0a6217bc68b048a192c0fd82c385261c940e8c29d066e0dc4149419b8582) (ReplayFast.packedGroup 6 0x4a5463b8304806b31dc0a1400583860012012c1b31b9a06e40c5818706ce02ac496883f033600d2005c00b00120092068d07101a2136a0c2c34908d20a9c8028f050b423ffa0c1c6191096015c027874b0d220e5c66040d181a214b200cc0191b460a9c7fb401980320a846d2417786be3a020b8c69109c1054e1ab929507da0d620a1c30f02720b72099c23b0551035e019821d01ad02ee05d80451d7a0aa205dc13306220aa405d82d50016050c14d808f223a0afc15e9123161a0f7a05dc13306220b84154819d012e02ec0a9827d06ea14b469391f504ce34aa0abc183004d054e170809702ad04ce17082a902a60b5404b8133017605661d3815786ea14b471c4133855201141e2813282a7002c14d82a902a601140a1911d011e0af48918175015e06c20a9c00b05361234154414380160a6c17082df223a293426341238a7229ac1264121844e0ebc06b40df8576391c105855e8017002c34080068193053c10b8d97059223aa052c5bf01221772029c0f100a60e1c6dc40a18b820572034c20500d1022e1448139052d01a62fc81230966092a021d12102ea168458a81b08017001c00480250016006c0218157031206cc1e6807300d2064c44c40698e963dec1d8404380120f0c012867f00160414021806903ba08b470240698e96006c0d981b902ea061402a80a1214e15b41a385bf201d010e00483c3003a009433f81050086077476f40439c0a2684687851d0179002e0058f6500120094003867f008617fc00e80690e5e0aac0b381ad0661002e1e1804f00120094003867f0e96010c00e80a5008a1c3c44786bb0b7e38243cb83b90776443400584870b4a048416240438086020610b839d0089010e019804325260d440404043814a011400483c3009e00940a9818903f603247b280810286037c0ba8043014e022c0bb408180120f0c02781fb003a02940228153035a03240ac91eb1a6a02020acca2b019d054e0278009008a07ec2f4801d02a60df41b4861082a70f0c0fd801d008a029463082cd1a6a0bf20a3c21b02cd04ce6e78290824328ac06782cd026640ea082c1a7033103b602782cc817f36840fd40ad80121a0c01240a58012001c0a982ff004a1a04022803306c61d2c15480a5055e01cc21283cd015a1afc3b18283145a21e40c940ad9cf6217a052c009000e054c17f802500660d8c0c481090b820a0a00ec1f10e96001e0048025000e055c0b7801d03860f3404689fc803b1d641d8400b828e066c101400782e20024012801d090e002c1628007079602fc0fd8033009e24b433a80450bce032405691eb00da3684052822681930a9463082cc803b0074004800b058a00942d5817507821c3433b80bf8eae05ba00ec04f0016002416285a50b5605d400e83c3000e07ec1e58025006605bc3ab892d0cea179c05682b51b3a0b32056c04503f6029c8f5808b00da367411340a78522033c1be9198811732dc2ec903a80bb40d40cc401d801601cc1e183cb000e40dc0048025228a022c33983cf077208bc02e8ea90ff6007202ec49f01de029c44c81b4803b240419580db074203b47548781122e09fc1818240800f002c0398009004a4a7c7718007077208ba003c009001602fc162804f004a00cc3238ee3090e232494f80730192001c15586bb0bfe00743cb804d02ce10840f99046803b007400385ab02ea06cc02e80ac81930114243837502e60c8430940bf8012009401986471dc6002c0e8833080170f2c00480250066013c568800b253e3b8c3238487001200940c48159008a0a0405f821d10b603241849199052103266e782b4817f00242438025031240d4141400b801200941e5803303f6048405f8293066a1c940058045020a247a005c2a90016068c17f40bf824200240128ad1079600cc02180450016032414882b5017e0c12064c009004a2b440908033008601142fc81e32332085c00581db0c3a0dd4170840f0882130406482b283c748ac00480250016068c1714189a526055c12682030286285c0cd889482432b4402782cd07960b04004822712ea009418a87590eae0e642a185c1014a3b6449640a583f61c94019804f019e0c241a5804523da247c8f585a507be357c1a0833f07ea012c27a81eb03c61a7c0e74089808a010e63081fa80130f2c0218691016201f43a980a5011206241de83bb001102965018043824206cc02185bf0456011405285eb009e008c0ba8157076a0ddc175412183fe010c1e783c3014a013c011822b008a0adc1d782790eee055c09042798066139c1df819282434a4c1e6875f079e029432c822b008a1ddc090842b049a080c457822f0772275416b41ff808616fc1e783cd04560294027802300660cbc0ab8193024206d40ee889911c2177a090c0871519010e052804f004600cc11581ff065e055c02183b104f2051c04682f502410cbe02285eb076a0c7c1758325084a178a0ffc3c30456011405285eb009e008c01982b7075e0e641d983b503320c7c197831b05d60f641869199091e0f6c86981ff03c61a643f643bf8bd60ecc1da8199063e0cbc18d82eb07b21474186919907b604240ff81c10fd90ed62a18e731d2a0c121d9c5eb1de2123c1828b1305d50296052800c8013168c004822484570f2c328822b113a013c006802300ca191c0fd85ef07660c1457782ea8693)))) (q (q (ReplayFast.packedGroup 6 0x21450382931d120a0a042c40b0011020e00487e10bde081c141869100ca165c0224007800a00cc189829b0532001c11d86d2800f00241808309053a2e5c2d440058106001402782ca800b020c00380ad0009020e02782cd058244d40ba90390502020c00483b7135a234a041c2cd0066033c915822680df47bc18b402589a20c8a004c025000a01bc004804f010a020c1d7803305fa0aec6998093036e14ec2b08b21071a011406481aa804b026c0378085013201ac00480050106025c19b8025078a0ac43939135210a067c0a090c2813701bc042809900d600240028083012e041c5494099801201bc0418085012e01cc01285871621025e18780bd028642ca04ac40705a90216146802481070014027806f004a1da41928315080e08440bf406f804a01bc041817f000a013c18a833d0ed242f446d824f2241020e03782eb00660c7c28e80250ed22b440418221001a04242df866f0181020e012800500de0bac027831500660c7c14183c5063646646e78217008a053c042800c80df00943b4806f15a207d449a808304e624148f983ee810701bc01281f51dbd01be03785430b8200140198e4305aa026416e406f80de08b40198375004a17940ee826480df00cc03782ff014a0aa2037c005010600cc04a809705ba026c92781a500de0cb204dc00500660af48918175034209742df83750bc1025e0198095012e029416a4095849a233c012803302b1020e0278033019e0bf4052804f000a0ebc0b04043a14a05fa012c009012a00940278043062a02641268277004a013c004809500860c5404c824d045a020a04cc22d10f1010e04a80250012010c8168199050e21e42df824d04e609b420783a28087001404a80090a3a009404c8273013616145498287187e21e40ee804302fd026e2b780248133001404a83af00121474012840f1072121c04c832d1c9a00340a88045235e247c0fd8ee30d0a42648864099881e20e424385850ace0a1c2df91210b4209b204ac03306ea0b8c02782fd000a0bac1168d2b05ba00d611a85e4804b013c004802505fa0aec06f8191041614e4065826f10710096012800d073e0014004803306ea00940068035012a07b404282af0d1e03da04ac191043e082c54982870aca353c41c84c72122157c0e080f50b7e04ec243848b0b9a14e441581f70f2205d47b18098806b0c3c10f80951c2e0e3a012c005066e00d41a9830f06ba447410f8143042e009404ac04502e61bd2012c03306ea087c2f281dd0646103c9779091004a041201ac009000a05440198005001205cc41c8657090e3654886400980660b840048027063e343c105909080130024019832d0b0a00d42df83750bb900d6004804f0066033c002826b04b900260278033019e0014170831f068a419424782d5001a02ec2d385851a1e046c2b54005813e00241e18005001600cc093803505520b541888157017602ac006403580120f0c1e58095001a028401a409580120f2c002809b00160f0c04f8127009e14740198095014a0e3481d8358813f00241e1809e812b0dcc04a8361252a032403640a1813e002400580330156027c04d80330149027e004800b000a00cc17082ff030e0b72029c19304d900d602780050012002c0938035013e014c15a409f8012002c0278127000a00cc94a812f071a0d6428e8153018d026e04f809b000a002405082d1078648ac14740a18016002204fc09b001200cc00582d4813702bc002819d0066049c04d815d013e02a415282ff01420a0a054c30905c6066405489a1225601140cf9308813f027c1b1415d800a00cc17080bb07360d1204fc51d06120b8a04dc0af000a0674019809f013614740c383628137067400280af013e057404d89a1034244aa04fc033013d05760ce80af000a049c368869502ba0bfc0c3c3ed05c505760ce80330986121c247800d020a24b44d080450ff200fa093c04f03d102be1e18008815303241cd8d9680130a7c002829d009e0b2c019829b0a3a0024161829906b6091c0d1800d071e1a5c48982b90da10026019829b0a3a0f1481d8312800b0014004829f0066003414d851d0152003432380450e6e257a054ce1703f500261e1800880d300cc1b84041a52a0ad2004c041001a00240198069015602a40bf81990a3a063c196860b1c9902ae16a8311031e0cb42478344815301a40198943014b0934196856d0b0a103c1ba84c1090e020e4e5826c80d300240934041879600240278023001a010401a8083090e01a4004804f004600cc09780a91072082c03540838012013c0118033010604bc054838b0a3a02948cc821704da008c19a800900d614e443d817f012207ec590909104ae103c2fb4083809e008c034c06923de4a5418d4069a52a0ac2020c009009e008c1e580350012064406240358286020a002c0050d0a001c027802300d200d2002c005015e0992002c005053e00cc14d8313062e14742e0912b134205740ba81dd03660a22002c033000a0104119829b029e0a7a002c685008a02ac14f8005030e09640fd4005808a02ac14f800503f6061e0c38297049a279c48f418796420c5a002c685008a02ac14f803305361aec39785ff1dc620fc0028487030e0a5c2128838830f013c126816703de0d52055c685000e00d602783cb0046011475d821706de185c180831d006a) (q (ReplayFast.packedGroup 6 0x4c00682e2802712dc004400b8012002c0018005001b09348dc400b8012002c00e800f001a0b44002801305050036005800d000a0c7c00e82d50027000c37b85851861003600180050876004c10b8de7064607ec183800c80270c240018005058e40ec047851303a9002e005829d044e007c004400b8012002c009801f80060014553911c80270c5c019800905362314001800500ce4252001c0330cae007c0048033009e0114003800303320c5418b831f002610641418a070019004e18b80070046002402780130629000e39780090066000c01286910162138c013800d0bfe1aec10790a104c616a2013c00906160112012c01f001200cc0228419001600346e88133045a3afc002824d0055000e00f8009000610640068007003e002c022822d004a08ec6e8803f0bc90096027803301f1000e004869100063b8c243903503a1000e0048691006600143438045009e003400185eb042e0094306840f00b215b4068865f035a1c2c34a8254804b001c013400b801200cc027800b0595007e004801d008a0094006804116da007a020c0070047010c0cc401f8012007c00e804f0046009400680450bd6010474a822d079600cc003829101e203cc15a40419c360012013c311214a0b52012c0090066007c00286910d0e01f400e8911023a23e4151812b0096127c2b6822509a204c44c382da803f001c00480050066011400f871b0e5e07ec01380410b0a0094082823113e50096341870503a2058c0124041800a1cbc03a81fa804f007c3838040803f002400e8045000a01240138567009a003400f848700ba3bc200fc0450066013400680050a9a1c2c004801d00ca01a400f814d00961d8c22b8e3112ed01a63878b6f110e2842032c69516ca0176140804a809b1c2c0048033000e1a0c082804d00ba121c1d2867509b6028c35f853480bb048c002404d801200740028033000e041434180cd090e048a013c005009209342a7870b0066001c00480650d0605143d1801f0556013433d8695090e01741a28d5f004d019600280451dce0032025c70f264228f2024c0330012001402280410d061a1c52d856d11ba1e5c20781670bfe0b62020c005008a0034015c9e712bd001e0038647078601140278009000a084c019804106fa035c169800904260a0c116803302660d0c015800d07ae0b442f280270da6079c0f0869905ce06a2020c045075600ae0048213000e0f0c20c400780660f0c003800500120b4c468402782661b32003c0270d02001a013c0051bde002400281370cad00960e88318800f19fc32b4005800a009400386c9009e0024090802705950016002821300110096012802787860012012c027052e0094045806e804f00140048213004e0104004833724be00ac0e8800c808300941ab82af071a47bc1414027804e16fc01282c50b4a390c24382d100570cdc752925f0502003488688210111009e0028073000e26d434a80d4804b0a34002400780660024003801d004e001418f91ef1ec204ba003c10f0536009c04a829b0012001c009810e800f001c022829b009e033c1be911c800f00144a48008800b00cc003810f000a00cc0038379210a0a6c1e58068800f00ac1ab8005000e0d64842831307960102003c005000e009491582d0804b0024012804911f2244405a80808093001c00280090056009434180f70511001e0128009096e00ac02481390ac6421420783612512351410b804b06760ce40038323008a02cc20d8a2d025a0a540d78793013a36e2024c025000a01ac0248065042e002447c83ed055d0196024802b23320f2c1584049805600140358297020e0f6a015c0ed009e001411f4025804a0014027823f001a00ac2f580450bde0e3a015c005018a00ac37c853b06ba001409c817e806b030c37a402b800a00ac09c817f1d2a0e2c1e58289040e07ec32380dd008a030c2af402b800a158404890a5004b013c002835903da47bc0cc4007861a07941ef40058012007400280070626102c915829c800f013c0198007059a002c1bf8065008a0aec72380fc8017013c0904007a23a00cc0098005000e002c0998a830069002e10b821d196e01140ee81b3037205d48918f63050200340128820800f00146cd823b00690016019804f0012033c00e829b002600cc02780cf223a00cc02780cf066e0ebc154802700e60024002821706fa01141ca8d0f000e144c2f281dd1aca044c29a80e524be0032003c3271aee001c2079091063d001e346864700560e5430e8fb500e22434134834e800b002c003800500660024024831100da01142058357014d01b614883110012019407382a8809300240038005009207b4158840b055e0c2481c8dcf050208f409e8044809300140048007009201b400982a480db001402482b5026a0124003800500da003404182170646103c6cd90910331020e002911d000d01b604b82a50fc207ec6e883928093001400382c3009214f4041808500da4c5c43d81fb0c8e01142f58e95050501b6149828b20560adc3f0838f00d9020e29e8005001a020c6ca8092812f004c00440938012447410b85a3052604fc036408380120034341919920724a5411b922b008e0a047b7929f017d012600280070012020c0249135233240e494a83d907b6362c3e291fe8107001c002808303f60e4c00280070bd6) (ReplayFast.packedGroup 6 0x8c00d802d003e00f4224400d80660034043808d01a603844378535006e18fc11d892e801b024c00383d30066005c03880190a5a0074002800d01b604340088013065201b40078253004a342c42782d6804b001c1e5806d0d2a0be40b4803301aa00942e08a5c8027005c038800d01b6001400c8013010616fc012cdb30045004600383d104c2000400b8071001a0434008876106da0f2c06d83d30eee004c404802900ce0d3c08b802503724782012c023005600940bb402985da001c1b58250804b1f6c86f87c10f06362c2288d568023005c038800d000a036c019852d01061a0c04a400d800a001c00b807100660d940068010802f008c0af800700ce01e403d826906ca409c43f838900de103403a40118a0601b2005c04f00e22cc430c80571bf62a7c121400980be018c76640078066008c0248069002e0014014803d02b647ec00f800b002247c401287a900123c44094817902ce426c8c780070025009600b8023003e00140128029007a01c40bc935a8023005c0118005004a00f4014816c8017007c017801f002e008c0028025001600f4014804f006a09fc0aa80110f52077c038402f8046005c0028025005200f4040803b02aa43640bc80708017001400b8023023200f4014801f005e055407487a90016096a017c01f0046046401e8029005e05e412d80d900e100d6027801f153a09fa018c18503ed00a600b802782be008a012c46b08da00c40758154802f007c03580650066009401b87a9002e009c03990cd02d5009e0198025006e14b400b8089011605aa012c02505be08ec019804f25fe2cac62e8c151b9e021452e4025806a00940b58017806600a400b806c804b009c118800500863b340118585006a00940df803d00be00dc081816b00f209a413d827500023f647b98e8303fa0b94023811f00823fdc022825f04920762022c2e503fa0b3c0e740419bf605e44b0887707e22e7c7ff4035804600f40028043006605940b68023007a059401a80050086009c1188da5039a00cc02784b70112022c03b807f254601c41c88dfb1c6a0bec21f827f056e45ca01ac1cd000a010c0358065006601cc00390cd032601c46fd80b905f6006c02b83dd04fd009e01380050046010408880350b0a2cd401e834d16390106011804f15b200f40a48aba806b008c01e806b006600d463c823b006e14b4042922b14c500d602080c3189248ac01a4041804616146e79091006b3124527823b006e01f4296402780b6008c025800500461614013803d006a0162013c023007a00cc011858500b201140268027047600dc848840f0026010402e4013806614b4035868300250116022802280971614025803d069a016204ac06b02dd003e29a90d9171100260078008800f003c00340038306000a049c219000502460a58002811f450c001408b801e2d4a044c2ef000502163958002810702dc0014081801e2d0a03fc00f134d01de007817a80eb003c22f4073801e46d2037ca77000501b6505800280d71d9400140698e7e000a033c72d00050196394800280bb003c5da405b801e066202cc00f03d9014e00781f8809b003c5db404b801e2bda024c741000500f62cd80028077003c4a64039875a000a01ac00f006a2eca01bc003006e008c2cd804f0e521d94329864d04ea2a8c0388b311bf601f4901403780061954001803b20123ddc01b81fd00461ca43b2864d1546400401c815f02ca09ec7688e871e963f740df8047023e040417282848073000c00787290eca008c3268aa30ca600ec7bb803703fa09142cd8da904fe01c401e844300923d2c08a81cd007207e2024c00f096e36a4804900107ee13c407d917f0f06437c40a805b092a405432c873b01b601f42f8403b80063ddc01b81fd048a008c2cd808d20e2194c53b80491b5209fc03883dd152e3d2c71c803b1d0d01260119071200202340af816500f609ec7688e871e963f7408f81bf02020b9403f90150666404c27b857f039100de000826900063ddc011859b1b521cfc131864d0ca63f7493787850f2201240388443096e346c71c805501c6065c1c08036809304641c082288073000c0b28da9033a1d043298443096e012401c8e38809313640b7403b800603ec01d865322fe110c03b8784808726cc001402b800616143a28125160203fc7a24025800626cc11881248047466c001400f80060ea4007401580462652007c0030ca6010c007803300560f0c5b3801514a6009424681d88087000c012804309be161409c8e0f004a4a24021c00300660a34021802b0092194c4fa40498006003c01989e109be01162c2834c8087007c007828d13ca05244ec401383a20bcc00940418e4a1a5c2f782310c510056001876d23d2084c00a403f800629dc2af92ef0a72014a013c5c10e4608c42c0402580060094329800309be013c39480330b0a2b7411d8026804b00cc012802b838a000a013c6cd12321772012c003009e003c55f80c309be16148488aca804727d44d1848d136d007e3298002803b23dc00140139cda14b2007c855000500368318e8b00e1002e6fd807080131ea45a98a12800f46d436d8776800b1934001c003000e0014006800b00110036001800511820022005c5fd1512496c1198200800f013c003800b001a003c1888007033240b411d8ebe801b002c0038003000a))) (q (ReplayFast.packedGroup 4 0x86c0b5816706f6000400c80330046059470580308003004c00485010a1e003400383cb00de110c000805108a609c2000c007000a004c01180090a0200dc287800d1cee0f2c27380eb01b600640bc8dfb088601ac0198f5300420e0424280010052006c0b2805300fa002c01d827e8053040c01440218012064c006801302f2001c0338197030200840a3402980c2001c1b5802b005206f40df8ea08057001c1b58ec11dfa3f1c17687728013001c1e5806f003200340098dfb00da023c730820900da140c01b80eb01b624f403784e7000e0dac011818502be059413480091252000400d810300523efc04885a11df900a617491148037001c1b58ea71e6e1ee47764019801a004c0bc8443081e01ac0118585003600640c9806d011e1b0c03e8025007e0762012c04f13bd00660e9800d002605e400380190796065200cc019001a004c2218179003637ec03581f100fa0094136870b000a2d240414025801a004c221801902f2006c0e88005010500660068013088605e400d817d0031006e0e982150112481a00cc18d003200140038013001a10044b080670e1a065c02a8239088637ec01986070d061384705800f070a05aa00cc013001a05e4008800700ce071c8f0801707a22264106816a802f001c03d8364802700f40114011801a) (q (ReplayFast.packedGroup 3 0x1601380028003001c00181d7009e000400c801100660f74178801d130e03bc01b83cb021606c4111823b0029000e003800910fe0f4c006800518aa000400c80130886004401980170016080c3bb81850006003a005c0110002005c004800d002605e46fd891b04fe0f740b54009800e0f441e583d3000a000400c800d002637ec221840f0066019c0118585009e09a4131838104c2065c0c08055001201b43bb86cf02d643340058539037613840b88683055a05a401281d9141235fc4c7400b800e019c0b3820303a2181a004c761003200340098443000e0014019800107a21b1c17b8067070206041348c5502f2) (ReplayFast.packedGroup 1 0xe400f8009000a000c0038001070a09fa004c00700ce000c006801302f237ec00883830395)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38920 : (runProg 6 (evenMask 217) (s38920,get4 s38920 0) p38920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h74 h76 h84 h94 h95 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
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
  have good : Claims4 f s38920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7749 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z819 1),Z5054,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1695 65),(R Z5702 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4231,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5325,Z1023,Z1023⟩,⟨Z1833,Z5860,Z1833,Z1833⟩,⟨(R u126 Z2803 126),(R (R Z7129 u28 28) u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4478 u100 100) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R Z5446 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2012 71),(R Z6554 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),Z7346,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z621,Z4713,Z621,Z621⟩,⟨(R u95 Z1378 95),Z5584,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2210 u171 171),(R Z6808 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3326,Z7548,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,Z7820,(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z5223 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1725,Z5741,Z1725,Z1725⟩,⟨Z2629,Z6966,Z2629,Z2629⟩⟩,⟨⟨Z284,Z4303,Z284,Z284⟩,⟨Z1056,(R Z5355 u100 100),Z1056,Z1056⟩,⟨Z1902,Z6014,Z1902,Z1902⟩,⟨Z2838,(R Z7178 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R Z4518 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5470,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u48 Z2047 48),Z6723,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3022 57),Z7399,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,Z4948,Z654,Z654⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5614,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2310,Z6835,Z2310,Z2310⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z910,(R Z5256 u100 100),Z910,Z910⟩,⟨Z1758,Z5775,Z1758,Z1758⟩,⟨Z2659,Z7010,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),Z4372,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5380,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6210,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2866 127),(R Z7228 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z464 u12 12),Z4574,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1251 57),Z5506,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2093 57),(R Z6744 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z3114 116),Z7438,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u7 Z714 7),Z4989,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5653 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2402 48),Z6866,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3443,(R Z7647 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5290,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1787,(R Z5807 u107 107),Z1787,Z1787⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7075 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),Z4428,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z6422,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2917 116),Z7275,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u76 Z582 76),Z4641,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5545,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6779,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7494,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u48 Z762 48),Z5018,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u95 Z1637 95),(R (R Z5674 u100 100) u107 107),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z6890 u74 74),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨Z3505,Z7706,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7754 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5202,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5711,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6936 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4245,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z5336,Z1030,Z1030⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨(R u126 Z2812 126),(R Z7145 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4489 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,(R Z5451 u100 100),Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z6638,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7357 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z631,Z4723,Z631,Z631⟩,⟨Z1391,(R Z5590 u100 100),Z1391,Z1391⟩,⟨Z2244,Z6813,Z2244,Z2244⟩,⟨Z3355,Z7554,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7837,(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z5237,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1731,(R Z5753 u107 107),Z1731,Z1731⟩,⟨(R (R Z2634 u52 52) u179 179),Z6977,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z289,Z4308,Z289,Z289⟩,⟨Z1064,(R Z5360 u100 100),Z1064,Z1064⟩,⟨Z1911,Z6046,Z1911,Z1911⟩,⟨(R Z2850 u63 63),Z7195,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4539,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R Z5477 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2059,Z6727,Z2059,Z2059⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7405,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4955,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1438 84),(R Z5621 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6843 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3413,Z7611,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3927 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,(R Z5268 u107 107),Z932,Z932⟩,⟨(R Z1762 u100 100),Z5780,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2697 116),Z7018,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4376 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,(R Z5386 u107 107),Z1103,Z1103⟩,⟨Z1951,Z6358,Z1951,Z1951⟩,⟨Z2878,Z7243,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u12 12),Z4582,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5521 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z6756,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3200 126),(R Z7447 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4994 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5658 u100 100),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u48 Z2408 48),Z6871,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3469,Z7661,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5305,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1814 u100 100),(R Z5814 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2748,(R Z7090 u74 74),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z330 71),Z4447,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5415,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z6478,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2923 116),Z7289,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u76 Z592 76),Z4679,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5549,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R Z2183 u110 110),(R Z6783 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7512 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u48 Z774 48),(R Z5027 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u95 Z1642 95),(R (R Z5678 u100 100) u107 107),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u57 Z2509 57),(R Z6895 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z7714,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7759 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1713,(R Z5719 u107 107),Z1713,Z1713⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6941,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z263,(R Z4268 u100 100),Z263,Z263⟩,⟨Z1044,Z5344,Z1044,Z1044⟩,⟨Z1883,Z5974,Z1883,Z1883⟩,⟨(R u126 Z2818 126),(R Z7154 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4498 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u20 20),Z5458,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2024,Z6674,Z2024,Z2024⟩,⟨(R (R u121 Z2964 121) u125 125),Z7372,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z641,Z4932,Z641,Z641⟩,⟨Z1424,Z5598,Z1424,Z1424⟩,⟨Z2250,Z6822,Z2250,Z2250⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R Z5247 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1737,(R Z5758 u107 107),Z1737,Z1737⟩,⟨(R u116 Z2644 116),Z6986,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z293,Z4330,Z293,Z293⟩,⟨Z1073,Z5369,Z1073,Z1073⟩,⟨Z1921,Z6086,Z1921,Z1921⟩,⟨Z2854,Z7209,Z2854,Z2854⟩⟩,⟨⟨(R Z436 u74 74),Z4547,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1232,Z5484,Z1232,Z1232⟩,⟨(R Z2079 u100 100),(R Z6733 u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7416,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4964,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1464,Z5630,Z1464,Z1464⟩,⟨Z2336,Z6856,Z2336,Z2336⟩,⟨Z3420,Z7618,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z5273,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1767,Z5786,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7030,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4408,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨Z1957,Z6378,Z1957,Z1957⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7252 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4592 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1279 121),(R Z5526 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3242 127),Z7468,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4999 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5663 u100 100) u107 107),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2443 127),Z6877,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3473,Z7673,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4204,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1010 84),(R Z5315 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5830,Z1819,Z1819⟩,⟨Z2761,(R Z7101 u74 74),Z2761,Z2761⟩⟩,⟨⟨Z334,Z4462,Z334,Z334⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5432,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u7 Z1990 7),Z6510,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7301,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4687,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5557 u107 107),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2191,Z6788,Z2191,Z2191⟩,⟨Z3317,Z7517,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z790 76),Z5042,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,(R Z5684 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z6900 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,Z7720,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7798,(R u65 Z19 65)⟩,⟨Z869,(R Z5213 u107 107),Z869,Z869⟩,⟨Z1718,Z5729,Z1718,Z1718⟩,⟨(R u116 Z2602 116),(R Z6961 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z268,(R Z4278 u107 107),Z268,Z268⟩,⟨Z1050,Z5350,Z1050,Z1050⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨Z2828,(R Z7159 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z370 71),(R Z4506 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),(R Z5464 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u48 Z2041 48),Z6716,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7383,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z649,(R Z4940 u100 100),Z649,Z649⟩,⟨(R u76 Z1430 76),Z5609,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2259 48),Z6831,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),(R Z5252 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1746,Z5764,Z1746,Z1746⟩,⟨(R u116 Z2649 116),(R Z6996 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z297,Z4340,Z297,Z297⟩,⟨Z1077,Z5376,Z1077,Z1077⟩,⟨Z1925,Z6178,Z1925,Z1925⟩,⟨(R u127 Z2860 127),Z7220,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨(R u57 Z1244 57),Z5497,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R Z6740 u74 74),Z2083,Z2083⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7427,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4977,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u95 Z1484 95),Z5641,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6860,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3427,Z7637,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4076 u100 100),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z952 84),(R Z5280 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,(R Z5802 u107 107),Z1773,Z1773⟩,⟨Z2719,(R (R Z7058 u28 28) u74 74),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5403,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1969,Z6398,Z1969,Z1969⟩,⟨(R u116 Z2911 116),Z7268,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4613 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1296,(R Z5530 u100 100),Z1296,Z1296⟩,⟨Z2140,Z6772,Z2140,Z2140⟩,⟨(R u127 (R u95 Z3247 95) 127),Z7474,(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5012 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5668 u100 100),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u48 Z2463 48),(R Z6886 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3498,(R Z7690 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4211,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5319,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,Z5854,Z1825,Z1825⟩,⟨(R Z2769 u125 125),(R Z7120 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4473 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),Z5441,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z7325,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z611,Z4702,Z611,Z611⟩,⟨(R u95 Z1372 95),Z5574,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2198,(R Z6796 u28 28),Z2198,Z2198⟩,⟨Z3321,(R Z7528 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z808 u112 112),Z5047,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1680 u161 161),(R Z5695 u100 100),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u121 Z2538 121),Z6913,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,(R Z7742 u28 28),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z5193,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5703 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),Z6932,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4239,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1024,(R Z5328 u100 100),Z1024,Z1024⟩,⟨Z1836,Z5863,Z1836,Z1836⟩,⟨(R u126 Z2806 126),(R (R Z7130 u28 28) u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4480 u100 100) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R Z5448 u100 100),Z1184,Z1184⟩,⟨(R u71 Z2013 71),(R Z6566 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7347,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4715,Z625,Z625⟩,⟨(R u95 Z1379 95),(R Z5587 u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2212 u171 171),Z6810,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3351,Z7549,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,Z7823,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z5229,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,Z5745,Z1726,Z1726⟩,⟨Z2630,(R Z6972 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z286,Z4305,Z286,Z286⟩,⟨Z1058,(R Z5357 u100 100),Z1058,Z1058⟩,⟨Z1903,Z6018,Z1903,Z1903⟩,⟨(R Z2847 u63 63),Z7181,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4520 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,Z5471,Z1222,Z1222⟩,⟨(R u48 Z2048 48),Z6724,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3032 57),Z7400,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,Z4949,Z657,Z657⟩,⟨(R u84 Z1435 84),Z5615,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2313,(R Z6840 u28 28),Z2313,Z2313⟩,⟨Z3388,(R Z7596 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z5258,Z915,Z915⟩,⟨(R Z1759 u100 100),Z5776,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2665,Z7011,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z4373 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5382 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6306,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2868 127),Z7232,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z493,Z4576,Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z5509 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z6747 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3115 116),Z7439,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4991 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5654 u100 100) u107 107),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u48 Z2403 48),Z6868,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3445,(R Z7648 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5298,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1788,(R Z5808 u107 107),Z1788,Z1788⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7081 u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5410,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),Z6430,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2920,Z7278,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z589 76),Z4643,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1336 u94 94),Z5546,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6780,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7495,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u48 Z768 48),Z5019,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u95 Z1638 95),(R (R Z5675 u100 100) u107 107),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R Z6891 u28 28) u74 74),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨Z3506,Z7707,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z7755 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5203,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2570,Z6938,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5338,Z1032,Z1032⟩,⟨Z1874,Z5954,Z1874,Z1874⟩,⟨(R u126 Z2813 126),(R Z7146 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4490 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,(R Z5452 u100 100),Z1198,Z1198⟩,⟨(R u71 Z2021 71),Z6654,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7359 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4724,Z632,Z632⟩,⟨Z1421,(R Z5592 u100 100),Z1421,Z1421⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,⟨Z3357,Z7556,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5241,Z897,Z897⟩,⟨Z1732,(R Z5755 u107 107),Z1732,Z1732⟩,⟨(R u116 Z2640 116),(R Z6982 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z290,Z4316,Z290,Z290⟩,⟨Z1067,(R Z5361 u100 100),Z1067,Z1067⟩,⟨Z1914,Z6050,Z1914,Z1914⟩,⟨(R Z2851 u63 63),Z7196,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4542,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5478 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2072,Z6728,Z2072,Z2072⟩,⟨(R u121 Z3046 121),Z7406,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4957 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1439 76),(R Z5623 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3415,Z7613,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z5269,Z935,Z935⟩,⟨Z1763,Z5781,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7019,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4379,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5387 u107 107),Z1105,Z1105⟩,⟨Z1953,(R Z6362 u28 28),Z1953,Z1953⟩,⟨Z2888,Z7244,Z2888,Z2888⟩⟩,⟨⟨(R Z517 u12 12),Z4583,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5522 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3201 126),(R Z7448 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4996 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5659 u100 100),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2414,Z6873,Z2414,Z2414⟩,⟨Z3470,Z7662,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z5307,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5823,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2751,(R (R Z7097 u28 28) u74 74),Z2751,Z2751⟩⟩,⟨⟨(R u71 Z331 71),Z4454,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5419 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z6494 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,Z7293,Z2924,Z2924⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4683,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1341,(R Z5553 u107 107),Z1341,Z1341⟩,⟨(R (R Z2185 u74 74) u110 110),Z6785,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 Z3301 126),Z7514,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u48 Z778 48),Z5030,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1651,(R Z5681 u100 100),Z1651,Z1651⟩,⟨(R u57 Z2512 57),(R Z6896 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7715,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7760 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5210 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,(R Z5721 u107 107),Z1714,Z1714⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6949 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4271,Z265,Z265⟩,⟨Z1046,Z5346,Z1046,Z1046⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨Z2821,(R Z7155 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z367 71),(R Z4502 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1207 u20 20),Z5459,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2030,Z6698,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7377,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,Z4933,Z644,Z644⟩,⟨Z1427,Z5602,Z1427,Z1427⟩,⟨(R u48 Z2253 48),Z6823,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,Z7580,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z5248 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1738,(R Z5759 u107 107),Z1738,Z1738⟩,⟨(R u116 Z2645 116),(R Z6993 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z294,Z4332,Z294,Z294⟩,⟨Z1074,Z5371,Z1074,Z1074⟩,⟨Z1922,(R Z6110 u74 74),Z1922,Z1922⟩,⟨Z2855,Z7210,Z2855,Z2855⟩⟩,⟨⟨Z446,Z4548,Z446,Z446⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R Z2080 u112 112),(R Z6735 u74 74),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z3059 121),Z7417,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4973,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5638,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2339,Z6857,Z2339,Z2339⟩,⟨Z3422,Z7624,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z945 84),Z5274,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1768,(R Z5790 u107 107),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7045 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4412,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5393,Z1118,Z1118⟩,⟨Z1960,Z6382,Z1960,Z1960⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7254 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4603 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1280 121),(R Z5527 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u95 Z3244 95) 127),Z7469,(R u127 (R u95 Z3244 95) 127),(R u127 (R u95 Z3244 95) 127)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5000 u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5664 u100 100),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6878,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3489,Z7675,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4205 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5316,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨Z2764,(R Z7102 u74 74),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),Z4463,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z6514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7313,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4688,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5562,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z2194,Z6789,Z2194,Z2194⟩,⟨Z3318,(R Z7524 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z795 76),Z5043,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z5685 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6910,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,Z7722,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7799,(R u65 Z20 65)⟩,⟨Z873,Z5216,Z873,Z873⟩,⟨Z1720,Z5730,Z1720,Z1720⟩,⟨Z2605,Z6963,Z2605,Z2605⟩⟩,⟨⟨Z269,Z4291,Z269,Z269⟩,⟨Z1051,(R Z5352 u100 100),Z1051,Z1051⟩,⟨Z1898,Z6002,Z1898,Z1898⟩,⟨Z2829,(R Z7160 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z386,(R Z4507 u100 100),Z386,Z386⟩,⟨Z1217,Z5467,Z1217,Z1217⟩,⟨Z2042,Z6718,Z2042,Z2042⟩,⟨Z3018,Z7385,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4942,Z651,Z651⟩,⟨(R u84 Z1431 84),Z5611,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u76 Z2284 76),Z6832,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R Z5253 u100 100),Z907,Z907⟩,⟨Z1755,Z5765,Z1755,Z1755⟩,⟨Z2652,(R Z6997 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z298,Z4362,Z298,Z298⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R u127 Z2862 127),Z7221,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z460,Z4566,Z460,Z460⟩,⟨(R u57 Z1245 57),Z5501,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),(R Z6741 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7428,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z705,(R Z4979 u100 100),Z705,Z705⟩,⟨(R u95 Z1485 95),Z5645,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6863,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3428,(R Z7644 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨Z969,(R Z5281 u107 107),Z969,Z969⟩,⟨Z1777,(R Z5803 u107 107),Z1777,Z1777⟩,⟨Z2731,(R Z7061 u74 74),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4421 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z5404,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1971 u110 110),Z6406,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2912,Z7272,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z579 76),(R Z4614 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5536,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,Z6773,Z2145,Z2145⟩,⟨(R u127 Z3254 127),Z7476,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5015,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5669 u100 100),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u48 Z2472 48),(R Z6887 u74 74),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3500,(R Z7691 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4212,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5321,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1827,Z5855,Z1827,Z1827⟩,⟨(R Z2770 u125 125),(R Z7121 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4474 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5443 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u7 Z1997 7),(R Z6542 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7326,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨(R u95 Z1373 95),Z5575,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2200,Z6799,Z2200,Z2200⟩,⟨Z3322,Z7540,Z3322,Z3322⟩⟩,⟨⟨Z811,Z5048,Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5696 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7751 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5196 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5705 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),Z6933,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4243,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5330,Z1025,Z1025⟩,⟨(R (R Z1839 u52 52) u164 164),Z5864,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u126 Z2807 126),(R (R Z7131 u28 28) u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4482 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1191,(R Z5449 u100 100),Z1191,Z1191⟩,⟨(R u71 Z2016 71),Z6602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7355 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z628,Z4716,Z628,Z628⟩,⟨(R u95 Z1384 95),(R Z5588 u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7827,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),Z5233,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,Z5748,Z1729,Z1729⟩,⟨Z2632,Z6975,Z2632,Z2632⟩⟩,⟨⟨Z287,Z4306,Z287,Z287⟩,⟨Z1060,(R Z5358 u100 100),Z1060,Z1060⟩,⟨Z1905,Z6026,Z1905,Z1905⟩,⟨Z2848,Z7182,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),Z4531,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1223,(R Z5475 u107 107),Z1223,Z1223⟩,⟨(R u48 Z2050 48),Z6725,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3033 57),Z7403,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,Z4950,Z663,Z663⟩,⟨(R u76 Z1436 76),(R Z5617 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6841 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3390,Z7605,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3898,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5262,Z917,Z917⟩,⟨(R Z1760 u100 100),Z5777,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2693 116),Z7016,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4374 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5384 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6318,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u127 Z2869 127),Z7241,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z512,Z4578,Z512,Z512⟩,⟨(R u121 Z1268 121),Z5517,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2097 57),Z6749,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3117 116),(R Z7445 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4992 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5655 u100 100),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u48 Z2405 48),Z6869,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,(R Z7649 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4106,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,(R Z5809 u107 107),Z1791,Z1791⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7088 u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4440,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5412,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),Z6434,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2921 116),Z7283,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u76 Z590 76),Z4644,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5547,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6781,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7502 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z772,(R Z5023 u107 107),Z772,Z772⟩,⟨(R u95 Z1639 95),(R (R Z5676 u100 100) u107 107),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z6893 u74 74),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3517,Z7712,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7756 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5204,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5714,Z1706,Z1706⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6939,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5340 u100 100),Z1038,Z1038⟩,⟨Z1876,Z5962,Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R Z7152 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4491 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1202,Z5454,Z1202,Z1202⟩,⟨(R u71 Z2022 71),Z6658,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z635,(R Z4925 u100 100),Z635,Z635⟩,⟨(R u84 Z1422 84),(R Z5594 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u48 Z2247 48),Z6815,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,(R Z7568 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,Z5243,Z899,Z899⟩,⟨Z1734,(R Z5756 u107 107),Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z6984,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z291,(R Z4321 u100 100),Z291,Z291⟩,⟨Z1070,Z5367,Z1070,Z1070⟩,⟨Z1919,(R Z6062 u28 28),Z1919,Z1919⟩,⟨Z2852,Z7197,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z430 65),Z4543,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z5479 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6730,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u121 Z3048 121),Z7412,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4960,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5626,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2332,(R Z6845 u28 28),Z2332,Z2332⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3939 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z5271,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1764 u100 100),Z5783,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7023,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4399,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5388 u107 107),Z1108,Z1108⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7250 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨(R u121 Z1276 121),(R (R Z5523 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z6758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z7461,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4997 u100 100),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5660 u100 100),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R Z2427 u63 63),Z6874,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3471,Z7667,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z4191,Z141,Z141⟩,⟨(R u84 Z1008 84),Z5308,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5825,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2757,(R Z7099 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),Z4456,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z5429,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6502,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2928,(R Z7297 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4685,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1355,(R Z5555 u107 107),Z1355,Z1355⟩,⟨(R (R Z2187 u74 74) u110 110),Z6786,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3303 126),Z7515,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z779 u12 12),Z5032,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1652,(R Z5682 u100 100),Z1652,Z1652⟩,⟨(R u57 Z2515 57),(R Z6897 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z7718,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7762 u28 28),(R u1 Z17 1)⟩,⟨Z859,Z5211,Z859,Z859⟩,⟨Z1715,(R Z5722 u107 107),Z1715,Z1715⟩,⟨(R u116 Z2589 116),Z6953,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z266,Z4272,Z266,Z266⟩,⟨Z1047,Z5347,Z1047,Z1047⟩,⟨Z1894,Z5986,Z1894,Z1894⟩,⟨Z2825,(R Z7157 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4504 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),Z5461,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u48 Z2035 48),(R Z6713 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7378,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,Z4934,Z646,Z646⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5606,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u48 Z2254 48),Z6824,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3376,Z7582,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R (R Z5249 u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,Z5762,Z1743,Z1743⟩,⟨(R u116 Z2646 116),(R Z6994 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z295,(R Z4334 u107 107),Z295,Z295⟩,⟨Z1075,(R Z5373 u107 107),Z1075,Z1075⟩,⟨Z1923,(R Z6126 u74 74),Z1923,Z1923⟩,⟨(R u127 Z2856 127),Z7211,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z450,(R Z4554 u107 107),Z450,Z450⟩,⟨(R u57 Z1239 57),Z5494,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6737 u74 74),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3071,Z7418,Z3071,Z3071⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4975,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5639,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6858,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3424,(R Z7633 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z947 84),Z5275,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1770,(R Z5793 u107 107),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7047 u74 74),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4413,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z5394,Z1121,Z1121⟩,⟨Z1963,Z6386,Z1963,Z1963⟩,⟨(R u116 Z2905 116),Z7265,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4608 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1282,(R Z5528 u100 100),Z1282,Z1282⟩,⟨(R Z2131 u107 107),Z6764,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 Z3245 127),Z7470,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z746 71),Z5007,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 Z1600 95),(R Z5666 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u48 Z2459 48),(R Z6884 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3491,Z7677,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4206 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5317,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1822,Z5835,Z1822,Z1822⟩,⟨(R Z2766 u125 125),(R Z7106 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4470 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5434 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z6518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7314,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4695,Z599,Z599⟩,⟨(R u95 Z1368 95),Z5564,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2196,Z6790,Z2196,Z2196⟩,⟨Z3319,(R Z7525 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z796 76),Z5044,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),(R Z5693 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z6911,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,Z7729,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7800,(R u65 Z21 65)⟩,⟨Z882,Z5218,Z882,Z882⟩,⟨Z1723,Z5739,Z1723,Z1723⟩,⟨Z2611,Z6964,Z2611,Z2611⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨Z1053,(R Z5353 u100 100),Z1053,Z1053⟩,⟨Z1899,Z6006,Z1899,Z1899⟩,⟨Z2831,(R Z7162 u74 74),Z2831,Z2831⟩⟩,⟨⟨Z387,(R Z4508 u100 100),Z387,Z387⟩,⟨(R u84 Z1219 84),Z5468,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u48 Z2044 48),Z6720,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3020 57),Z7387,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z4946,Z652,Z652⟩,⟨(R u76 Z1432 76),Z5612,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6833,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3384,(R Z7592 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R Z5254 u100 100),Z908,Z908⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨Z2655,(R Z6998 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z4363,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨Z1931,Z6202,Z1931,Z1931⟩,⟨Z2863,Z7222,Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),Z4568,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z5503,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),(R Z6742 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7434 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z707 7),Z4985,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1487 95),Z5648,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2347 u125 125),Z6864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7645 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z5282 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1779,(R Z5804 u107 107),Z1779,Z1779⟩,⟨Z2735,(R Z7062 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4422 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5405,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1972 u110 110),(R Z6410 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2914,Z7273,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z580 76),(R Z4616 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5540,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z6774,Z2151,Z2151⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7478,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨Z758,Z5016,Z758,Z758⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R Z5670 u100 100),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z6888 u74 74),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z194,(R Z4220 u107 107),Z194,Z194⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5322,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1829,Z5857,Z1829,Z1829⟩,⟨(R Z2771 u125 125),(R Z7122 u74 74),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4475 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z5444 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z6546 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z7333 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨Z2204,Z6800,Z2204,Z2204⟩,⟨Z3323,Z7546,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5698 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7747 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R Z7753 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5198,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5708 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z6935,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4244,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,Z5334,Z1028,Z1028⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R (R Z7132 u28 28) u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4484 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1196,(R Z5450 u100 100),Z1196,Z1196⟩,⟨(R u71 Z2018 71),Z6614,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7356 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4722,Z629,Z629⟩,⟨(R u95 Z1386 95),(R (R Z5589 u100 100) u107 107),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u48 Z2243 48),Z6812,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3353,Z7553,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7829,(R u65 Z27 65)⟩,⟨(R u84 Z892 84),(R Z5235 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1730,Z5750,Z1730,Z1730⟩,⟨Z2633,Z6976,Z2633,Z2633⟩⟩,⟨⟨Z288,Z4307,Z288,Z288⟩,⟨Z1062,(R Z5359 u100 100),Z1062,Z1062⟩,⟨Z1909,(R Z6030 u74 74),Z1909,Z1909⟩,⟨(R Z2849 u63 63),(R Z7192 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4535,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R Z5476 u107 107),Z1224,Z1224⟩,⟨Z2053,Z6726,Z2053,Z2053⟩,⟨(R u57 Z3034 57),Z7404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4954 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5619 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z5266,Z928,Z928⟩,⟨(R Z1761 u100 100),Z5779,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7017,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4375 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5385 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6350,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2874,Z7242,Z2874,Z2874⟩⟩,⟨⟨(R Z514 u12 12),Z4581,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),Z5519,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),(R Z6754 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3120,(R Z7446 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4993 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5657 u100 100),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u48 Z2406 48),Z6870,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3449,(R Z7651 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5303,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5812 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7089 u74 74),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),Z4446,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5413,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z6446,Z1977,Z1977⟩,⟨(R u116 Z2922 116),Z7284,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u76 Z591 76),Z4675,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5548,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2164,Z6782,Z2164,Z2164⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7505,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u48 Z773 48),(R Z5025 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u95 Z1640 95),(R (R Z5677 u100 100) u107 107),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2507,(R Z6894 u74 74),Z2507,Z2507⟩,⟨Z3519,Z7713,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7758 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6940,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,(R Z4266 u100 100),Z247,Z247⟩,⟨Z1041,Z5342,Z1041,Z1041⟩,⟨Z1879,Z5970,Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R Z7153 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4494 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R Z5455 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6662,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7371,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,Z4931,Z637,Z637⟩,⟨(R u76 Z1423 76),(R Z5596 u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 Z2248 48),Z6817,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3372,Z7572,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5245,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1735,(R Z5757 u107 107),Z1735,Z1735⟩,⟨(R u116 Z2643 116),Z6985,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z292,(R Z4323 u100 100),Z292,Z292⟩,⟨Z1072,Z5368,Z1072,Z1072⟩,⟨Z1920,Z6074,Z1920,Z1920⟩,⟨(R u127 Z2853 127),Z7208,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4544,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,Z5482,Z1228,Z1228⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6731 u74 74),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7413 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z680,Z4962,Z680,Z680⟩,⟨Z1447,Z5629,Z1447,Z1447⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z3418,Z7615,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z5272,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z5784,Z1765,Z1765⟩,⟨(R u116 Z2703 116),Z7028,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4400,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,Z5391,Z1112,Z1112⟩,⟨Z1956,Z6374,Z1956,Z1956⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7251 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4590 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),(R Z5524 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7463,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4998 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5661 u100 100),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2441 127),Z6875,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3472,Z7668,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4200,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5310,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1817 u107 107),Z5826,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,(R Z7100 u74 74),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),Z4458,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5431 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7300,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4686,(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1361,(R Z5556 u107 107),Z1361,Z1361⟩,⟨(R (R Z2188 u74 74) u110 110),Z6787,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 Z3305 126),Z7516,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z785 76),Z5034,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1658 u94 94),(R Z5683 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6898 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z7719,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7765 u28 28),(R u1 Z18 1)⟩,⟨Z864,Z5212,Z864,Z864⟩,⟨Z1717,(R Z5723 u107 107),Z1717,Z1717⟩,⟨(R u116 Z2598 116),Z6954,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z267,Z4274,Z267,Z267⟩,⟨Z1049,Z5348,Z1049,Z1049⟩,⟨Z1895,(R Z5990 u28 28),Z1895,Z1895⟩,⟨Z2826,(R Z7158 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z369 71),(R Z4505 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,Z5462,Z1212,Z1212⟩,⟨(R u48 Z2038 48),Z6715,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨(R u84 Z1429 84),(R Z5608 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,(R Z6829 u28 28),Z2256,Z2256⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R u84 Z905 84),(R Z5250 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1744,Z5763,Z1744,Z1744⟩,⟨(R u116 Z2647 116),(R Z6995 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z296,(R Z4336 u107 107),Z296,Z296⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨Z1924,(R Z6146 u74 74),Z1924,Z1924⟩,⟨(R u127 Z2859 127),(R Z7217 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z457,(R Z4556 u107 107),Z457,Z457⟩,⟨(R u57 Z1242 57),Z5496,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2082 u100 100) u112 112),(R (R Z6738 u28 28) u74 74),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7424 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4976,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5640,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6859,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z5279 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1771,(R Z5794 u107 107),Z1771,Z1771⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7048 u74 74),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4415,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5395,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1966,Z6390,Z1966,Z1966⟩,⟨(R u116 Z2910 116),Z7267,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4610 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1288,(R Z5529 u100 100),Z1288,Z1288⟩,⟨Z2136,(R Z6769 u28 28),Z2136,Z2136⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7471,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5010,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1606,(R Z5667 u100 100),Z1606,Z1606⟩,⟨(R u48 Z2461 48),(R Z6885 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R Z7689 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4207 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R Z5318 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,Z5853,Z1823,Z1823⟩,⟨(R Z2767 u125 125),(R Z7112 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4472 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5437,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u7 Z1995 7),Z6530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7322 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,Z4699,Z609,Z609⟩,⟨Z1370,Z5572,Z1370,Z1370⟩,⟨Z2197,Z6792,Z2197,Z2197⟩,⟨Z3320,(R Z7526 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z801 76),Z5045,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1672 1),(R Z5694 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6912,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7741 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7808,(R u65 Z22 65)⟩,⟨Z884,Z5220,Z884,Z884⟩,⟨Z1724,Z5740,Z1724,Z1724⟩,⟨Z2613,Z6965,Z2613,Z2613⟩⟩,⟨⟨Z272,Z4299,Z272,Z272⟩,⟨Z1054,(R (R Z5354 u100 100) u107 107),Z1054,Z1054⟩,⟨Z1900,Z6010,Z1900,Z1900⟩,⟨Z2832,(R Z7163 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u1 Z389 1),Z4516,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z5469,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2046,(R Z6721 u28 28),Z2046,Z2046⟩,⟨(R u57 Z3021 57),Z7398,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z653,Z4947,Z653,Z653⟩,⟨Z1433,Z5613,Z1433,Z1433⟩,⟨Z2295,Z6834,Z2295,Z2295⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5255 u100 100),Z909,Z909⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨Z2657,(R Z7000 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z4364,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5379,Z1088,Z1088⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u127 Z2865 127),Z7223,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4571,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1250 57),Z5504,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2091 57),(R Z6743 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3105 116),Z7437,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4986,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,Z5650,Z1490,Z1490⟩,⟨Z2401,Z6865,Z2401,Z2401⟩,⟨Z3441,(R Z7646 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4086 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z5283 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1782,(R Z5805 u107 107),Z1782,Z1782⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7072 u28 28) u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),Z4427,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5406,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,⟨(R u116 Z2916 116),Z7274,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u76 Z581 76),Z4640,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5542 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6775,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7491 u28 28),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨Z761,Z5017,Z761,Z761⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5672 u100 100) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z6889 u74 74),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3503,(R Z7694 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1017 84),Z5323,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5858,Z1831,Z1831⟩,⟨(R u126 Z2800 126),(R Z7123 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4476 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5445 u100 100) u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u71 Z2010 71),(R Z6550 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),Z7337,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z620,Z4711,Z620,Z620⟩,⟨Z1377,Z5582,Z1377,Z1377⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5700 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R Z7748 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38920 ok38920)
