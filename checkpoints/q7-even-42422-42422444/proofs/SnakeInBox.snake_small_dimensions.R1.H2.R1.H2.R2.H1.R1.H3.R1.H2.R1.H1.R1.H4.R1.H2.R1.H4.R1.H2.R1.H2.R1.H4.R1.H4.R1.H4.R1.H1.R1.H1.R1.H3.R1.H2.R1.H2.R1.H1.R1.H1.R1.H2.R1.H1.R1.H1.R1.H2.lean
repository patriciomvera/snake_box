import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 828755799991205910) (lf 90117)) (node (lf 125906229502117) (lf 125351037042712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 112162400469046) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 876589) (lf 1130534357749841932) (lf 876589) (lf 876589))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 1044949475108126800) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 100066027552796) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 1144037459110920250) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783927) (lf 1130500274902138922) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 139647037456442) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 1035922479140782124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054807) (lf 1117018059967332424) (lf 6376054807) (lf 6376054807)) (node (lf 3293449) (lf 747678904554258440) (lf 3293449) (lf 3293449))) (node (node (lf 156132597514260) (lf 868363) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576148527) (lf 9371810779537410097204) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 9372063002007264231514) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 1071984262045827080) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3539321) (lf 936849887898239002) (lf 1138823)) (node (lf 15503646887) (lf 981902372551442456) (lf 15503646887) (lf 15503646887)) (node (lf 1468229559387799618) (lf 1026920777712959542) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 131407076245678) (lf 1130500273559961622) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 963864884028997643) (lf 1071984262045827166) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 85769021095964) (lf 12819243183) (lf 12819243183)) (node (lf 130855844045002) (lf 1144019866924679232) (lf 130855844045002) (lf 130855844045002)) (node (lf 2056411) (lf 138000521216048) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283283) (lf 981896874993221643) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 126457528238156) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 882787994900283400) (lf 3277077) (lf 3277077))) (node (node (lf 121506572181645) (lf 954848888546885656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1144019871287656622) (lf 117659824472116) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108474425509) (lf 9372063008604333998182) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 6272586616372495335436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 85763786211339) (lf 855785095410728998) (lf 1409392645)) (node (lf 127555698294950) (lf 1117018059967332376) (lf 127555698294950) (lf 127555698294950)) (node (lf 99739700883462732043010058) (lf 1008911876090232890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 1130511268944838682) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 1026919680415924276) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 8412697168098940895260) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1026926275271098432) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 1130534361105285182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 1008923970718318603) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 1035922479409578028) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 136353669906516) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 936839987327189000) (lf 3293467) (lf 3293467))) (node (node (lf 15033958544) (lf 819754091852234776) (lf 15033958544) (lf 15033958544)) (node (lf 17248559295) (lf 136351522422836) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777123) (lf 138000118136840) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342667) (lf 7010438369321756573716) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188963496839159812) (lf 117653515730955) (lf 936849889374634032) (lf 1188963496839159812)) (node (lf 26941055131685) (lf 9150359765465805717532) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 981901273039798330) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 137999715909668) (lf 8523817079) (lf 8523817079))) (node (node (lf 1712273) (lf 105557411708939) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 8486313016404165951532) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 14227767368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 1103512766159634536) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 15033171979) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 100067638165556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105784551419033653416149022) (lf 136353804124246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 12348801032) (lf 3162411) (lf 3162411))) (node (node (lf 55528894275589) (lf 1035927976698888216) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 7527136373262611120182) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 138004682096648) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 1044936278552674324) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 936849887629803542) (lf 155659)) (node (lf 1368103) (lf 1026932871938015256) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 1130496974890811412) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 981870486713761803) (lf 1071984267011932264) (lf 95117487743109)) (node (lf 3288719403) (lf 981870486714007580) (lf 3288719403) (lf 3288719403)) (node (lf 663631) (lf 1144039658134208570) (lf 663631) (lf 663631)) (node (lf 2039929) (lf 1130514568553513002) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 12886007872) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 1144008871808286764) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 16643981384) (lf 15101255893) (lf 15101255893)) (node (lf 3244301) (lf 855765297221763080) (lf 3244301) (lf 3244301))) (node (node (lf 10537361557) (lf 139647037456490) (lf 10537361557) (lf 10537361557)) (node (lf 69823216705567) (lf 1116991671688036404) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504023779) (lf 136354475212896) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 6124985642184786214924) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3359103) (lf 7674755346455666966554) (lf 1204363)) (node (lf 15637733541) (lf 1144031961552699416) (lf 15637733541) (lf 15637733541)) (node (lf 7047094345) (lf 126456051843126) (lf 7047094345) (lf 7047094345)) (node (lf 974947) (lf 1130511268676403222) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 1116987274648551468) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 112160655638556) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 116561118134336) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105589) (lf 138001864130628) (lf 2105589) (lf 2105589))) (node (node (lf 117110136283269) (lf 1117004865827602443) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 963864885371519020) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 139651667968076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 101165404733448) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1035913683047514136) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 9150566944242804670516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004452) (lf 139654620758136) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162439) (lf 828755799320117260) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 98965106622488) (lf 101166210596902) (lf 4630683653)) (node (lf 58827026571307) (lf 868376) (lf 58827026571307) (lf 58827026571307)) (node (lf 113813212455107) (lf 12885426234) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1130531060154433562) (lf 2056419) (lf 2056419))) (node (node (lf 927837190414745734) (lf 1116991671687872523) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751766673) (lf 1026906484061798428) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933395) (lf 126456722931776) (lf 5704933395) (lf 5704933395)) (node (lf 1153061709118554302) (lf 1130534361507938372) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118209782145171) (lf 14362001419) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1144008871808679980) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 119861129461846) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 101166478606344) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 918833285130780696) (lf 2886000675) (lf 2886000675)) (node (lf 12953526449) (lf 918834384642457654) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 16845832200) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342673) (lf 6272631656766815633428) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188989885655154697) (lf 125353386082328) (lf 936845485825196080) (lf 1188989885655154697)) (node (lf 3020251173) (lf 8043591149838238384156) (lf 3020251173) (lf 3020251173)) (node (lf 5167947789) (lf 981902372551442490) (lf 5167947789) (lf 5167947789)) (node (lf 8523800679) (lf 1130500274633703462) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 117653516009483) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 9371756731943835041836) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 186922681647124) (lf 14362001480) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293443) (lf 693631310173929480) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 15301959780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 981883680853540916) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 1026940568922259546) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 936853181466918920) (lf 3178801) (lf 3178801))) (node (node (lf 12148056227) (lf 119852807700504) (lf 12148056227) (lf 12148056227)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016103) (lf 1130493675819008012) (lf 16712016103) (lf 16712016103)) (node (lf 3277151) (lf 8560145015501272629268) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 8560145016600784257046) (lf 548883)) (node (lf 1324114368627269666) (lf 963886874261880856) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5839118409) (lf 117659958689846) (lf 5839118409) (lf 5839118409)) (node (lf 69826438291535) (lf 1130514567077117972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 10469212171) (lf 8560226103384309628990) (lf 95118293049477)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 868410) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 1130531061228175402) (lf 25233924200) (lf 25233924200))) (node (node (lf 46731190542357) (lf 117656804573256) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 105564659515436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354475983060) (lf 116561923440716) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162383) (lf 81370168852488) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 16643981323) (lf 103914386186381) (lf 103914386186381)) (node (lf 96114251522628260181950494) (lf 9150503893848021368884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 15301689444) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 7010429357724455305228) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3506559) (lf 828759099465662500) (lf 1597587)) (node (lf 12416589989) (lf 1117012562409111576) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 1144014369366818870) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1130531059885998102) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 98965375221812) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 954848890023739420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 8486466149786613104704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 16845832286) (lf 2007229) (lf 2007229))) (node (node (lf 954862087049461892) (lf 14228185172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968320663) (lf 981879283881033772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820175514) (lf 9150566961834990714964) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375385) (lf 84668703784968) (lf 3375385) (lf 3375385))) (node (node (lf 12953297041) (lf 1144000075715018776) (lf 12953297041) (lf 12953297041)) (node (lf 106115691421881) (lf 125356405981236) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892455) (lf 137998641561608) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 828759097855049740) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 3892510731) (lf 936839988267057190) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 17046683672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 927853687049044106) (lf 125351037042746) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1130500274499485732) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 954863182198259723) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 126454307012636) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1144019866924957760) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 1130531063375659082) (lf 17249018081) (lf 17249018081))) (node (node (lf 117659959222406) (lf 1008926169741606923) (lf 117659959222406) (lf 117659959222406)) (node (lf 16711688377) (lf 819754092120686644) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 8486529212276024311894) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227941) (lf 101166881308680) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 1035926877187244056) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 1008906378532044854) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071984270166999206) (lf 134703730999304) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473749) (lf 7674593213570546450452) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 196619) (lf 1044939579503476798) (lf 352267)) (node (lf 97318390292645) (lf 98966515908636) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 1026940568519524410) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 125353654517818) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 7527091331768779194412) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916741) (lf 14630469704) (lf 14295916741) (lf 14295916741)) (node (lf 3416479) (lf 792710503452475400) (lf 3416479) (lf 3416479))) (node (node (lf 120407060603027) (lf 1144039659006836836) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 1144013269854797876) (lf 1564735) (lf 1564735)) (node (lf 15101305041) (lf 1035947768177016922) (lf 15101305041) (lf 15101305041)) (node (lf 3326257) (lf 936856480001851400) (lf 3326257) (lf 3326257))) (node (node (lf 125906229436579) (lf 954868679756480536) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115943860034904068) (lf 105565330604086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7449960491) (lf 138001058463756) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 7674755343157132083220) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 8781695096670051434518) (lf 1138821)) (node (lf 12282290339) (lf 116555346771992) (lf 12282290339) (lf 12282290339)) (node (lf 1468220762757857346) (lf 119858981978166) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 140203773452495) (lf 1130488178931875862) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 6346382602072256233604) (lf 810742494416699403) (lf 8560226106682844512324) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 17046683706) (lf 7449862223) (lf 7449862223)) (node (lf 17249018041) (lf 1130511270421233712) (lf 17249018041) (lf 17249018041))) (node (node (lf 83417800140907063963435012) (lf 1105992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 94565114118188) (lf 101717107957927) (lf 101717107957927)) (node (lf 16644833494) (lf 9150566957436944203852) (lf 16644833494) (lf 16644833494)) (node (lf 3293455) (lf 747680004065902600) (lf 3293455) (lf 3293455))) (node (node (lf 14832345237) (lf 819740897712504856) (lf 14832345237) (lf 14832345237)) (node (lf 140200551833775) (lf 116560312827956) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047258149) (lf 139653278580836) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 666609716973174796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 112159246352395) (lf 7674728330355460833316) (lf 872488965)) (node (lf 101166882275492) (lf 1144037459110920216) (lf 101166882275492) (lf 101166882275492)) (node (lf 50032947060803) (lf 105557948629050) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 1130496975293464602) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 954862086377865268) (lf 1187975) (lf 1187975)) (node (lf 1369121227842879504) (lf 8486466129995403804700) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229322190992) (lf 119859653066816) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 1130514569895690302) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 30238247673875) (lf 1117009263874179083) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 8486529189186280128556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 126458065109076) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 765703198936973320) (lf 3162395) (lf 3162395))) (node (node (lf 12886179984) (lf 1035922479140667416) (lf 12886179984) (lf 12886179984)) (node (lf 12953575609) (lf 9371981916323250487348) (lf 12953575609) (lf 12953575609)) (node (lf 6913024039) (lf 134701180551176) (lf 6913024039) (lf 6913024039)) (node (lf 3195211) (lf 1044936278015803404) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 1044936280029069354) (lf 1237127)) (node (lf 95669055742090) (lf 7822194192156302082076) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 981896874993221690) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 1130511269615927332) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 100062672109579) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 139648446742556) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 112157300195400) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 1130531063778312272) (lf 3162371) (lf 3162371))) (node (node (lf 153933305790472) (lf 14630871130) (lf 153933305790472) (lf 153933305790472)) (node (lf 1414164371814629418) (lf 8043600170231632674868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 126458199326806) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 104465953177608) (lf 3227943) (lf 3227943))) (node (node (lf 12013887651) (lf 1144013269854748696) (lf 12013887651) (lf 12013887651)) (node (lf 614467) (lf 12214288438) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 16442441736) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 855785094202769428) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1400971) (lf 810733698323546123) (lf 1071964475802632260) (lf 1400971)) (node (lf 103915728511117) (lf 7822239228152575868956) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 1117012562409111610) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130775) (lf 137999850127398) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 1105978) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 9371765739143089799212) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832803989) (lf 1144037459110920264) (lf 14832803989) (lf 14832803989)) (node (lf 3178761) (lf 76972122275848) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 15436177510) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823350956091) (lf 8486367063997741006900) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843409) (lf 1117012562409242714) (lf 1843409) (lf 1843409)) (node (lf 3506485) (lf 1044946171204288520) (lf 3506485) (lf 3506485))) (node (node (lf 12148056197) (lf 12885426200) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1116992771199664182) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 1103496267310956556) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 1044916484390502420) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 7674638250666331865110) (lf 155653)) (node (lf 125905692565637) (lf 589848) (lf 125905692565637) (lf 125905692565637)) (node (lf 954875284410613892) (lf 9371864823832450269238) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 827469) (lf 1130485979774369812) (lf 827469) (lf 827469))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 1071971072872398928) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 9371765730346996776988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989720716) (lf 1035953265466703930) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781975) (lf 138001058709546) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 139647305891898) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 94565114003500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 15435874376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326217) (lf 765693303332175880) (lf 3326217) (lf 3326217))) (node (node (lf 156132597514252) (lf 1138794) (lf 156132597514252) (lf 156132597514252)) (node (lf 34638576148511) (lf 954862082686779444) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181475939) (lf 125359358771296) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 5534689831825006821388) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3187075) (lf 1044936278955327514) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008923970718318616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 125356540198966) (lf 5436416069) (lf 5436416069)) (node (lf 139654017433774) (lf 138001058545686) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 139275) (lf 94567328989228) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 10469572636) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 112163071557696) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 1130534360165761072) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626117) (lf 13691314252) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 13691076684) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293461) (lf 936831191234035720) (lf 3293461) (lf 3293461))) (node (node (lf 8117414155484147122316) (lf 963856087935844376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139650796011694) (lf 9150548929844295155764) (lf 139650796011694) (lf 139650796011694)) (node (lf 125909316706469) (lf 16643981418) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 828752500785184780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 85771235328024) (lf 882806693175001126) (lf 2483134469)) (node (lf 127555698294948) (lf 1144039658134208536) (lf 127555698294948) (lf 127555698294948)) (node (lf 99740291179273090748661770) (lf 1026926274868150330) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1035926879402246196) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 8486484144393913319452) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 125357211287616) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118619886) (lf 1103496271069052996) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10256632915856673923090) (lf 1035945571099918422) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136901614297269) (lf 126455380754476) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 139652204838996) (lf 15101304989) (lf 15101304989)) (node (lf 3326235) (lf 91265773649928) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 98959939239960) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 139650057355316) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 134701985955848) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 7231799298206673846292) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143287027277828) (lf 119852807421963) (lf 1044936280431722544) (lf 9740205143287027277828)) (node (lf 26941055131661) (lf 6715425576528734748700) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448837) (lf 14227767354) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 1103509463061299236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 4832313355) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 810742498040643628) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 981902372551442504) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 1130534363923857512) (lf 3252619) (lf 3252619))) (node (node (lf 50029859659795) (lf 1117015860944044043) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953559221) (lf 9371765743541136310324) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664186910) (lf 139652339056726) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3195179) (lf 127555697704968) (lf 3195179) (lf 3195179))) (node (node (lf 10773132750418740527108) (lf 12214255640) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235375299) (lf 7822284278442500816950) (lf 15235375299) (lf 15235375299)) (node (lf 1621353597059760200) (lf 1103463281961631756) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490139) (lf 1071957876316946452) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 101165136855062) (lf 286731)) (node (lf 56628540137507) (lf 112157300195352) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839556) (lf 8043744286519220420662) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438324327) (lf 1130500273425743892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 981870490002604060) (lf 7674728344649111994430) (lf 95118293082253)) (node (lf 3288719399) (lf 1026906483658801180) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 126450951569466) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 1130517867088445482) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122323) (lf 12885426187) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170161687) (lf 7896071249239915102252) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711868629) (lf 17046683720) (lf 16711868629) (lf 16711868629)) (node (lf 3260685) (lf 882786895388639240) (lf 3260685) (lf 3260685))) (node (node (lf 10537361549) (lf 139646433312779) (lf 10537361549) (lf 10537361549)) (node (lf 96111964126363120197550110) (lf 8412634130898297126964) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 139653010145376) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 6272559594774731063308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3383707) (lf 828753601907441700) (lf 1335435)) (node (lf 12416589991) (lf 1008926169741606936) (lf 12416589991) (lf 12416589991)) (node (lf 5436416009) (lf 9371981917422762115126) (lf 5436416009) (lf 5436416009)) (node (lf 974931) (lf 1130514567211335702) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 1116987273641295883) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 8043735265026314502172) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 9150539929242110165056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 138002266783818) (lf 2105565) (lf 2105565))) (node (node (lf 810733704834072708) (lf 981901273039798283) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 117659287601196) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8043744303011894837332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 882790193923571720) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 85769020735512) (lf 4228112407) (lf 4228112407)) (node (lf 21475369022) (lf 9371927873127721943092) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 134699569741832) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 7010528436916257636364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 98965375057944) (lf 1044936279760633894) (lf 10000375941)) (node (lf 58827831877675) (lf 136347495776280) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1116998268757737530) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 1130534358689366042) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 1144013269854748683) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 125354795368476) (lf 12953460881) (lf 12953460881)) (node (lf 6107619411) (lf 9371981922920320254016) (lf 6107619411) (lf 6107619411)) (node (lf 17249067257) (lf 1103496271471706186) (lf 17249067257) (lf 17249067257))) (node (node (lf 100065692762246) (lf 14362435670) (lf 100065692762246) (lf 100065692762246)) (node (lf 12953526453) (lf 136350985551916) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 9371927891819419615318) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 909820588183601160) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 963869282075574296) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695665) (lf 954863182198292534) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 138001460477960) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375445) (lf 6493992585651732906004) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 125351036649483) (lf 8781695110963702595632) (lf 1138699)) (node (lf 26941055082509) (lf 8412526031313100505116) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 1026938369496236090) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800663) (lf 134702523793446) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812127763) (lf 119855827861562) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 819749694074175532) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 1144031961552699464) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 738667307118723080) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 1117018059967332363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 98963160514612) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 125358956118106) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211569) (lf 104459913379848) (lf 3211569) (lf 3211569))) (node (node (lf 15369281699) (lf 7114014744) (lf 15369281699) (lf 15369281699)) (node (lf 55530505183301) (lf 8412580088802280210486) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016101) (lf 1130494775330652172) (lf 16712016101) (lf 16712016101)) (node (lf 3318163) (lf 8781505944386189901844) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 7674728322658879438870) (lf 548899)) (node (lf 1324114369164197927) (lf 981901273039798296) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 6912860233) (lf 9371909859828724056118) (lf 6912860233) (lf 6912860233)) (node (lf 13503516619794991923246) (lf 1130517865612050452) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 10470121500) (lf 1044939574134685758) (lf 112710479093893)) (node (lf 4228243499) (lf 8043645193033766928412) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 136347495776314) (lf 7449731147) (lf 7449731147)) (node (lf 16712130793) (lf 1130534359763107882) (lf 16712130793) (lf 16712130793))) (node (node (lf 29138736029701) (lf 117657073008712) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512780695877238806) (lf 9371810775139363586092) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034138836) (lf 8412679180088710447180) (lf 15034138836) (lf 15034138836)) (node (lf 3211535) (lf 1044916484389896200) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 16644137080) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372719) (lf 8412670159695316156468) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 1117018059967381604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 7231790286609372577804) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3539327) (lf 7010555471708161441828) (lf 1597603)) (node (lf 15637815461) (lf 1144034160575987736) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 136351656640566) (lf 57729796874249) (lf 57729796874249)) (node (lf 679987) (lf 1130534358420930582) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 918833285130780683) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 963875880487796800) (lf 123709085573325) (lf 123709085573325)) (node (lf 1810621) (lf 134705745166440) (lf 1810621) (lf 1810621))) (node (node (lf 7822230220957683957892) (lf 14227767307) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 119858310889516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 9371927890719907987540) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408153) (lf 765702099425329160) (lf 3408153) (lf 3408153))) (node (node (lf 15100780689) (lf 810742494416699416) (lf 15100780689) (lf 15100780689)) (node (lf 106115691421873) (lf 9150611980239078457396) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 134700240912392) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 7010555458514021908492) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 828759099868315690) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1144050653250650136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981897982156300426) (lf 589882) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 134702523777060) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 963870381587218443) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 10469851164) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 136352327729216) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 1130534361910591562) (lf 17249018049) (lf 17249018049))) (node (node (lf 13745439023113) (lf 1026940568519524363) (lf 13745439023113) (lf 13745439023113)) (node (lf 1116998273120780468) (lf 7084369478396991160372) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701911) (lf 1026938369899003990) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309861) (lf 882802288551657480) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 98963160465432) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1026920777309962294) (lf 1597507) (lf 1597507)) (node (lf 1108013067185963174) (lf 138002265882632) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490133) (lf 6494019607249497178132) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 136348502523928) (lf 1071961177267748926) (lf 614411)) (node (lf 97318390292621) (lf 9150395794262824747036) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 1035947767908483130) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 1130514568285077542) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 9060565050) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 8412535047308448284716) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 1117012562409111624) (lf 14295916693) (lf 14295916693)) (node (lf 3449251) (lf 101164465094664) (lf 3449251) (lf 3449251))) (node (node (lf 85772310036618) (lf 126453166194790) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244535) (lf 7822284277342989189172) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843421) (lf 126458467762266) (lf 1843421) (lf 1843421)) (node (lf 3375413) (lf 107758448312328) (lf 3375413) (lf 3375413))) (node (node (lf 12148121765) (lf 981890277923356696) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 9150449851752004452406) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459499) (lf 1130507969470382092) (lf 7181459499) (lf 7181459499)) (node (lf 3440993) (lf 936830092662407188) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 828753601236353050) (lf 1204357)) (node (lf 15503515811) (lf 14227767320) (lf 15503515811) (lf 15503515811)) (node (lf 1468229558850879554) (lf 9371927874227233570870) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 140203773452463) (lf 1130493676490096662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 94561892663307) (lf 8781695121958818873412) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9150449837458353291292) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 1144050653250650170) (lf 14027448523) (lf 14027448523)) (node (lf 16712016057) (lf 1130514568956166192) (lf 16712016057) (lf 16712016057))) (node (node (lf 83418980732527781374738436) (lf 1138760) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 11543314476) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644833492) (lf 8486529206778466173004) (lf 16644833492) (lf 16644833492)) (node (lf 3326223) (lf 792716001010696200) (lf 3326223) (lf 3326223))) (node (node (lf 12684861581) (lf 85765799510040) (lf 12684861581) (lf 12684861581)) (node (lf 105565935550638) (lf 9150539922645040398388) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778560549) (lf 15435907174) (lf 6778560549) (lf 6778560549)) (node (lf 3375425) (lf 8559955859918876213260) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 117656804573195) (lf 936838888755429412) (lf 1409359877)) (node (lf 1044936280432230564) (lf 1035953265466703896) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 58829979623499) (lf 954868679756480570) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 1130500273828397082) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 963869282075574283) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 963856089278496796) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 114912791199888) (lf 9150566950839874437184) (lf 114912791199888) (lf 114912791199888)) (node (lf 1720444884563640414) (lf 1130517868430622782) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830433718291) (lf 1144030862041055243) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 1026915280154820652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 9371981933915436531796) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 101166210138120) (lf 3195163) (lf 3195163))) (node (node (lf 15033663632) (lf 94565113888792) (lf 15033663632) (lf 15033663632)) (node (lf 141300197744825) (lf 12080463924) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 137999715434504) (lf 7449927719) (lf 7449927719)) (node (lf 3244363) (lf 7674728317161321299980) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 116553869885451) (lf 1071957877793341482) (lf 1368199)) (node (lf 94569476931722) (lf 8412490002516081475612) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 112157300195386) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 1130514568150859812) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 12214919222) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 810742495758942252) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 13690830920) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 1130534362313244752) (lf 3187075) (lf 3187075))) (node (node (lf 153933305774088) (lf 1144034161180262490) (lf 153933305774088) (lf 153933305774088)) (node (lf 1414164371814629402) (lf 8412535051706494795828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451407) (lf 9371981935014948159574) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 107764488110088) (lf 3260711) (lf 3260711))) (node (node (lf 15235113123) (lf 954863182198259736) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1116992771199549494) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 16845094920) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 882806691967041556) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1663115) (lf 810733704162213916) (lf 936859785516154954) (lf 1663115)) (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769924) (lf 1144034160575987770) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130743) (lf 1103509463195516966) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 475147) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 864785690750566444) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 1035953265466703944) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 1044912086343319560) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1144040758250029158) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 864790091615698996) (lf 69823350956087) (lf 69823350956087)) (node (lf 2105569) (lf 1144034160576118874) (lf 2105569) (lf 2105569)) (node (lf 3522869) (lf 114355518177288) (lf 3522869) (lf 3522869))) (node (node (lf 15369412773) (lf 1116998268757737496) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1144014369366540342) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164155175485482) (lf 1130517865075179532) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3457383) (lf 7674584207470803320854) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 855785094336987158) (lf 286725)) (node (lf 125906229436549) (lf 136347495497752) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026932878448541828) (lf 8043735279319965663286) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827437) (lf 1130488178797658132) (lf 827437) (lf 827437))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 127555697705054) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 864776894657544220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 125351439925306) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 1130507971483648042) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 963875882433953856) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 11543199788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 868424) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 792714901499052040) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 136347495776267) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 1026919677798449204) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 126458870415456) (lf 7181492323) (lf 7181492323)) (node (lf 3391803) (lf 5682263784414951669772) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3219847) (lf 1071957876719599642) (lf 1335431)) (node (lf 11879637157) (lf 117654858416152) (lf 11879637157) (lf 11879637157)) (node (lf 7047028805) (lf 9371972910223507357750) (lf 7047028805) (lf 7047028805)) (node (lf 1144045712428351662) (lf 1130507970141470742) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 253969) (lf 11543830572) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1116978477548503068) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 8043735284817523802176) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056413) (lf 134702926594110) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670533) (lf 13690830859) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 116559775957036) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 1117004865827848268) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 82469680496648) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 981870486713761816) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 9371909858729212428340) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 17046683754) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 94567060045848) (lf 909828290939273254) (lf 4630618117)) (node (lf 1400875) (lf 126450951569432) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1035933474257109050) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 1130517866014703642) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 12080021515) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 119857237147676) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 9371972915721065496640) (lf 6107603027) (lf 6107603027)) (node (lf 9445881521099734106302) (lf 1130517868833275972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777031044749778962) (lf 1035945568885194763) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12953526455) (lf 11543593004) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 8412697199984778100822) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1044926379994693640) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 864790088797028376) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 864791188308705334) (lf 12953559225) (lf 12953559225)) (node (lf 135805726957799) (lf 138000520839176) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178833) (lf 7674521155976508391444) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188989885118226436) (lf 123154362794008) (lf 1071957878195994672) (lf 1188989885118226436)) (node (lf 3288703019) (lf 7084360458003596869660) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 1117009263874179130) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 1130534359360454692) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 9328721978) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 98967589650476) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 1008923970718318664) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 666609712007053320) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 15301927012) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 864790088797077556) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 123159932829786) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 130854232637448) (lf 3244331) (lf 3244331))) (node (node (lf 10773348923200854310916) (lf 105557411708952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1017928978064244931) (lf 7896071254737473241142) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 136904835916005) (lf 1130484879725854732) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539291) (lf 7674701299961603538964) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 1044936278686892054) (lf 548875)) (node (lf 56628540203047) (lf 13690830872) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839069251) (lf 8486466144289054965814) (lf 5839069251) (lf 5839069251)) (node (lf 61030076833839) (lf 138001058529300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479126669) (lf 1026906483658555403) (lf 882809986878046270) (lf 112710479126669)) (node (lf 4228259887) (lf 10469457948) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 15435874362) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 138000118562858) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 15944596496389) (lf 12886040640) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437260579116744491030) (lf 8412580083304722071596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950551) (lf 1144050653250650184) (lf 16711950551) (lf 16711950551)) (node (lf 3293453) (lf 909808493555515400) (lf 3293453) (lf 3293453))) (node (node (lf 12684861595) (lf 139647305891946) (lf 12684861595) (lf 12684861595)) (node (lf 96114251527134608856825886) (lf 918833287144243252) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789603) (lf 126459138850916) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 6493920523659648335884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3408255) (lf 828755800930730020) (lf 1597579)) (node (lf 15637815463) (lf 1026940568519524376) (lf 15637815463) (lf 15637815463)) (node (lf 7047028745) (lf 12214681654) (lf 7047028745) (lf 7047028745)) (node (lf 974899) (lf 1130517865746268182) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 864790088797028363) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8412670146501176623132) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 9371900858127027437632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 134704134553680) (lf 2105533) (lf 2105533))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 9371909854331165917228) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126020867820241098) (lf 117661971955796) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293463) (lf 909811792090447880) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 10469212184) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 123157382692916) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 137998104625160) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 100059182202891) (lf 1071957877524906022) (lf 11074117765)) (node (lf 58827831894059) (lf 139646433312792) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221763) (lf 1144019866924613690) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1130494776941264932) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 100059450884107) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 9371972895929856196636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151171) (lf 12885770304) (lf 5839151171) (lf 5839151171)) (node (lf 17249067233) (lf 1130517869235929162) (lf 17249067233) (lf 17249067233))) (node (node (lf 117657878806662) (lf 1117010364392734806) (lf 117657878806662) (lf 117657878806662)) (node (lf 136902151184565) (lf 139649520484396) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825498701915) (lf 8412724221582542372950) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 93464796938248) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 981883680853491736) (lf 11476967587) (lf 11476967587)) (node (lf 17248559289) (lf 963870381587251254) (lf 17248559289) (lf 17248559289)) (node (lf 1108016365787996386) (lf 134703328296968) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391829) (lf 7674584206371291693076) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 126452897726488) (lf 882809992917844030) (lf 106507)) (node (lf 3288703013) (lf 8486313007608072929308) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082885) (lf 14362001466) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 138001058676774) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422740499) (lf 119852807700491) (lf 3422740499) (lf 3422740499)) (node (lf 169328347856932) (lf 7084369473998944649260) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531270608053633044) (lf 1008926169741606984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 747674506507681800) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897477251082) (lf 1117018061242564708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12684992669) (lf 12080070708) (lf 12684992669) (lf 12684992669)) (node (lf 23623114846) (lf 9150612001129799385178) (lf 23623114846) (lf 23623114846)) (node (lf 3244337) (lf 1044939574134423560) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499043) (lf 475160) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042054213) (lf 8486367065097252634678) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 1130496974353940492) (lf 136355080093924) (lf 136355080093924)) (node (lf 3342687) (lf 7674728321559367811092) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 9518817198302440800260) (lf 3375481) (lf 8560172038198548529174) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 1026937269984591896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912925769) (lf 8265123229802647207990) (lf 6912925769) (lf 6912925769)) (node (lf 13503584176538449985582) (lf 137998642167828) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552835717) (lf 1116978477548142603) (lf 8781695118660283990078) (lf 112711552835717)) (node (lf 7449468971) (lf 8412580074508629049372) (lf 7449468971) (lf 7449468971)) (node (lf 778319) (lf 139646433312826) (lf 778319) (lf 778319)) (node (lf 16712130745) (lf 138001058758704) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801155093) (lf 119852807815179) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 918828887084433452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354475983060) (lf 117661435084876) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244303) (lf 1071938082556772360) (lf 3244303) (lf 3244303))) (node (node (lf 10537312397) (lf 17046683659) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117047) (lf 8486457135990288580660) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 1144039658134257764) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7453151215494289850380) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 936849888569327652) (lf 7158066364012550996100)) (node (lf 15637880997) (lf 1035951066443415576) (lf 15637880997) (lf 15637880997)) (node (lf 12101532530700077006856) (lf 139650191573046) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1666396739890462770) (lf 1130493676758532122) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9961593105864873607178) (lf 954862086109429812) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11215908654132681342992) (lf 9150539909450900865052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556881) (lf 117660629778496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058959936684220) (lf 138004682702958) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 954862087519248516) (lf 14228217940) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 9150566939844758159404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 123159530176596) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490073) (lf 101166075904008) (lf 3490073) (lf 3490073))) (node (node (lf 15101075613) (lf 94562832187416) (lf 15101075613) (lf 15101075613)) (node (lf 12953575613) (lf 9371972909123995729972) (lf 12953575613) (lf 12953575613)) (node (lf 61029942616103) (lf 137998775795720) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 7674638245168773726220) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 105557411430411) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 6641602571436743295004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 136347495497786) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 138001058660388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 1008906381149601846) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 1116978477548781596) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 139650862661696) (lf 14295916691) (lf 14295916691)) (node (lf 17248821441) (lf 138002668699728) (lf 17248821441) (lf 17248821441))) (node (node (lf 153933305790484) (lf 1035947767908483083) (lf 153933305790484) (lf 153933305790484)) (node (lf 34638576115755) (lf 7822239241346715402292) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690001951) (lf 125358687682646) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162407) (lf 936845484885409800) (lf 3162407) (lf 3162407))) (node (node (lf 12013854883) (lf 12080021528) (lf 12013854883) (lf 12013854883)) (node (lf 565315) (lf 1035927976698921014) (lf 565315) (lf 565315)) (node (lf 1108016365787996326) (lf 134704133701640) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539285) (lf 7010555462912068419604) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155211) (lf 774704900767711243) (lf 936856486981271620) (lf 1155211)) (node (lf 95119232770189) (lf 9371756723147742019612) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 119853881704506) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114800375) (lf 1103496269055787046) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 7114014731) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 819749697295401004) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1144034160575987784) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 882782497342062600) (lf 3514795) (lf 3514795))) (node (node (lf 119857237680266) (lf 15436144742) (lf 119857237680266) (lf 119857237680266)) (node (lf 35738356244527) (lf 8043645206227906461748) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305041) (lf 9371981937213971415130) (lf 15101305041) (lf 15101305041)) (node (lf 3391797) (lf 1044942872669356040) (lf 3391797) (lf 3391797))) (node (node (lf 11611185285) (lf 1008911876090232856) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311491) (lf 100062672257078) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181262891) (lf 1130511268005314572) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 8560226080294565445652) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7453250302382673575962) (lf 1335429)) (node (lf 12282355879) (lf 1117009263874179096) (lf 12282355879) (lf 12282355879)) (node (lf 1468229559387750466) (lf 123157516910646) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 139654017630414) (lf 1130494776001740822) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7527046280383705464964) (lf 954857684640038923) (lf 1044949469739335760) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 9371810766343270563868) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 12885491776) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 1103496269726875696) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99516339626131) (lf 139647037456456) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 8412634126500250615852) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1026932872340865100) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 101165136265224) (lf 3178773) (lf 3178773))) (node (node (lf 14832345229) (lf 864776894657298456) (lf 14832345229) (lf 14832345229)) (node (lf 139650863194294) (lf 9371900851529957670964) (lf 139650863194294) (lf 139650863194294)) (node (lf 13134550210374361710628) (lf 136354877866086) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408193) (lf 8781316788803793485836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 828755801064947750) (lf 2483101701)) (node (lf 127555161342116) (lf 125351439925272) (lf 127555161342116) (lf 127555161342116)) (node (lf 58829979639883) (lf 963875879145439290) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 138001058578458) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 981883680853491723) (lf 1695889) (lf 1695889)) (node (lf 1369129474381414416) (lf 117658213859356) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123159329751184) (lf 9371927879724791709760) (lf 123159329751184) (lf 123159329751184)) (node (lf 1720444884563640382) (lf 138001460740158) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 30238650343447) (lf 981902375571374166) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 125355869110316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 14227947604) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 882796790993436680) (lf 3244315) (lf 3244315))) (node (node (lf 15033958556) (lf 11543085080) (lf 15033958556) (lf 15033958556)) (node (lf 12953575601) (lf 1116991671688314932) (lf 12953575601) (lf 12953575601)) (node (lf 7986798631) (lf 134701314785288) (lf 7986798631) (lf 7986798631)) (node (lf 3260747) (lf 8781695091172493295628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133852209157) (lf 116557561364504) (lf 8781695107665167712298) (lf 40133852209157)) (node (lf 95668988559498) (lf 774704904928591900) (lf 95668988559498) (lf 95668988559498)) (node (lf 44535388921869) (lf 13690830906) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007221) (lf 1103496268921569316) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 12214255627) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 7527082324569524437036) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 1117004865827602504) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 138004279394398) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1144034161448697946) (lf 1269787) (lf 1269787)) (node (lf 1414164371814563866) (lf 8486322028001467220020) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451359) (lf 14362165334) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 111063023042568) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 981884780365135896) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1144014369366425654) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 134705744510984) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 936849887495585812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 85765799510027) (lf 1044946176573243466) (lf 1155085)) (node (lf 846773498580123812) (lf 8412535038512355262492) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 936861435992506508) (lf 123152416636986) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783975) (lf 1130531060959739942) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 1138746) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 981879282807029804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 125351439925320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 675621309442588680) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1144040757645852683) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 105565196386356) (lf 69823350956079) (lf 69823350956079)) (node (lf 17248821457) (lf 136354072559706) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 1044949469739221000) (lf 3359031) (lf 3359031))) (node (node (lf 15369281669) (lf 112155286896664) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 8412634131997808754742) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 137998105296908) (lf 876645) (lf 876645)) (node (lf 3228009) (lf 828753600967917590) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 882806692101259286) (lf 548869)) (node (lf 8412526040113556504708) (lf 954875276826345496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 116560447045686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 630829) (lf 1130494775867523092) (lf 630829) (lf 630829))) (node (node (lf 81000834017453136398098442) (lf 963856087935844363) (lf 130854232637534) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 954848888547131420) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 15301640250) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 1130511270018580522) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029715) (lf 105562445267008) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 1116987273641410604) (lf 1499191) (lf 1499191)) (node (lf 135254360342678) (lf 136347495776328) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195149) (lf 101165002031112) (lf 3195149) (lf 3195149))) (node (node (lf 156132597465100) (lf 136348770959466) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705583) (lf 12080185396) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181459523) (lf 15033253984) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 6051198665889813790732) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7674728324857902694426) (lf 1597575)) (node (lf 12416508069) (lf 14362001432) (lf 12416508069) (lf 12416508069)) (node (lf 4899512329) (lf 1035927976967716918) (lf 4899512329) (lf 4899512329)) (node (lf 1144045712428351662) (lf 1103489670912180246) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385041) (lf 11543863340) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 918820093004709916) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 8412670166292385923136) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056381) (lf 138001461477438) (lf 2056381) (lf 2056381))) (node (node (lf 117110136348821) (lf 13691347020) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841239) (lf 9150539918246993887276) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 136353133035596) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 1044917583901540360) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 119858847760436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004484) (lf 1144050653250650218) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195205) (lf 828753600296828940) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 94560952975371) (lf 936849888703545382) (lf 2483200005)) (node (lf 32438747504683) (lf 15435874328) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 105560230330426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 137999044821018) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 9150566931048665137180) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 1035933474525855808) (lf 5704933443) (lf 5704933443)) (node (lf 1153061709118619838) (lf 138001863393348) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10256777044239291965458) (lf 14362402902) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 136902151184567) (lf 1116987273641803820) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 981902373625217110) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1071947978161569800) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 98960878764056) (lf 2885984291) (lf 2885984291)) (node (lf 12953559217) (lf 100060390441014) (lf 12953559217) (lf 12953559217)) (node (lf 131407277777063) (lf 16443179016) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 8559964871516177481748) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989885655097348) (lf 123151744958475) (lf 7674728336952530599984) (lf 1188989885655097348)) (node (lf 24741897609229) (lf 810733699665920028) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1144030862041055290) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 1130496976098770982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 116553870163979) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 9150395803058917769260) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647172) (lf 117654858416200) (lf 186922681647172) (lf 186922681647172)) (node (lf 3285391) (lf 675616911396012040) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707987) (lf 15301640203) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 954862082686664756) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 8486529214475047567450) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 882809985133166600) (lf 3260715) (lf 3260715))) (node (node (lf 11611185315) (lf 116553870163992) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 1130488178260787212) (lf 15638257893) (lf 15638257893)) (node (lf 3211615) (lf 855765299369590804) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 1071957876451164182) (lf 286739)) (node (lf 1324087980348203042) (lf 1117004865827602456) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6912811075) (lf 963870382929657910) (lf 6912811075) (lf 6912811075)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552868493) (lf 1035913685262712860) (lf 936853182406590526) (lf 112711552868493)) (node (lf 7449485359) (lf 1116978477548388380) (lf 7449485359) (lf 7449485359)) (node (lf 647243) (lf 1144040757645852730) (lf 647243) (lf 647243)) (node (lf 25233924214) (lf 1103509463463952426) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004497941) (lf 116557561364552) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 864785693569187884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950549) (lf 8412670172889455689804) (lf 16711950549) (lf 16711950549)) (node (lf 3326221) (lf 936830091722391560) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 16644104312) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608588390430) (lf 112162266251316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 9371981942711529554020) (lf 15504007363) (lf 15504007363)) (node (lf 3162431) (lf 828743704692031500) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3441023) (lf 7010528450110397169700) (lf 1335443)) (node (lf 15637880999) (lf 14630469656) (lf 15637880999) (lf 15637880999)) (node (lf 44535120437257) (lf 1116992771199942710) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 137998776385558) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 98960878764043) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 8486457122796149047324) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 8412679173491640680512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 138002669437008) (lf 2007261) (lf 2007261))) (node (node (lf 954862087519248530) (lf 116555346771979) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322647) (lf 8486484153190006341676) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126020867820241050) (lf 119860995244116) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326231) (lf 936833390257324040) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1116978477548142616) (lf 6375858207) (lf 6375858207)) (node (lf 21475369008) (lf 1026919678201331764) (lf 21475369008) (lf 21475369008)) (node (lf 1099005867796758692) (lf 134700106678280) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260743) (lf 7674611223571009454092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 9060171800) (lf 7674728331454972461094) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 16643981336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 119852807815226) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 1130496975964553252) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 100064618414134) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1035913683316555804) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1116998268758081600) (lf 14430150867) (lf 14430150867)) (node (lf 17249067201) (lf 138002266046538) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870385950048390) (lf 1144031961552699403) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 123159664394326) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195173) (lf 1044928579017981960) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 1026919677798285336) (lf 12013838499) (lf 12013838499)) (node (lf 17248559281) (lf 981884780365168694) (lf 17248559281) (lf 17248559281)) (node (lf 9076870068535266394278) (lf 138001863180296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424597) (lf 828753600833699860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 1105944) (lf 936853188446388286) (lf 221195)) (node (lf 3288702989) (lf 810733701947621404) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 1144031961552699450) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 119856096297018) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856916) (lf 819749695013699628) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681532436) (lf 1026940568519524424) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 765688905285599240) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 1144039658134208523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864795044384964764) (lf 1116991671687921716) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 23623114832) (lf 9371972930014716657754) (lf 23623114832) (lf 23623114832)) (node (lf 3309873) (lf 909834881834975240) (lf 3309873) (lf 3309873))) (node (node (lf 125905692565667) (lf 136347495383064) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 864791191127326774) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960523) (lf 1130500272888872972) (lf 7449960523) (lf 7449960523)) (node (lf 3375457) (lf 8560172037099036901396) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 8560226081394077073430) (lf 1106053)) (node (lf 11745419427) (lf 1035944469373550616) (lf 11745419427) (lf 11745419427)) (node (lf 6912925763) (lf 981884781439172662) (lf 6912925763) (lf 6912925763)) (node (lf 13503584176538181550126) (lf 1130534358286712852) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552966797) (lf 1144000075715018763) (lf 936856480941473860) (lf 112711552966797)) (node (lf 4228243495) (lf 864776897476165660) (lf 4228243495) (lf 4228243495)) (node (lf 909391) (lf 16643981370) (lf 909391) (lf 909391)) (node (lf 17249018089) (lf 1130507971886301232) (lf 17249018089) (lf 17249018089))) (node (node (lf 46732801187861) (lf 123154362794056) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 963864884029227052) (lf 105015777091763) (lf 105015777091763)) (node (lf 16644751572) (lf 119860458373196) (lf 16644751572) (lf 16644751572)) (node (lf 3260687) (lf 738672804676943880) (lf 3260687) (lf 3260687))) (node (node (lf 12684861589) (lf 774704900767711256) (lf 12684861589) (lf 12684861589)) (node (lf 140200686117039) (lf 954862084163272756) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778806309) (lf 136354743648356) (lf 6778806309) (lf 6778806309)) (node (lf 3309887) (lf 7674512144379207122956) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 94567060045835) (lf 1044936279626416164) (lf 1089541)) (node (lf 15637881009) (lf 15033171992) (lf 15637881009) (lf 15637881009)) (node (lf 1663051) (lf 9372062982216054931510) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1130494776270176282) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 954862082686615563) (lf 1187979) (lf 1187979)) (node (lf 1369129474381430828) (lf 9371900838335818137628) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123159329751244) (lf 9371909865326282195008) (lf 123159329751244) (lf 123159329751244)) (node (lf 2089087) (lf 1130511271360757822) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 9371927868729675431980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 125358553464916) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 90166262005768) (lf 3522841) (lf 3522841))) (node (node (lf 15101075601) (lf 954857684640038936) (lf 15101075601) (lf 15101075601)) (node (lf 106115691389105) (lf 126455917625396) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 137999044263944) (lf 7047274535) (lf 7047274535)) (node (lf 3162443) (lf 936849886958714892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 882795696851353733) (lf 9328721944) (lf 936849888971980842) (lf 882795696851353733)) (node (lf 783720904639398026) (lf 774704902646890524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 139646433034298) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 1130507971080994852) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 100064618692662) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 136349911810076) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 9372062987713613070400) (lf 14698602707) (lf 14698602707)) (node (lf 1157564758855778496) (lf 1103509466014089296) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1261021641035644936) (lf 119853881704459) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 9371972927815693402198) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 96763331870728) (lf 3211559) (lf 3211559))) (node (node (lf 15235080355) (lf 1116991671687872536) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 100062672142390) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 138002668584968) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 7674638249566820237332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1269899) (lf 810733703893778460) (lf 1044942878038360132) (lf 1269899)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 14630469690) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 1130517866820010022) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 9329000506) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 100067101294636) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 15033172040) (lf 14832804037) (lf 14832804037)) (node (lf 3383707) (lf 936825693675814920) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 15435874315) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244511) (lf 8412580087702768582708) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821457) (lf 14630600794) (lf 17248821457) (lf 17248821457)) (node (lf 3424565) (lf 936859778536783880) (lf 3424565) (lf 3424565))) (node (node (lf 15369347237) (lf 1035933474257109016) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 12214403126) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801067) (lf 1130514566540247052) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 8781587009179482718228) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 909828290133966874) (lf 1597573)) (node (lf 15503581351) (lf 1144030862041055256) (lf 15503581351) (lf 15503581351)) (node (lf 1468229559387799624) (lf 9371954895824997842998) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 139654017630382) (lf 1130496975025029142) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7527046286980976582794) (lf 963864887317676076) (lf 8781695128555888640080) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 954848888547246108) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1116998268757803072) (lf 16040714443) (lf 16040714443)) (node (lf 2089211) (lf 1130517867491098672) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670547) (lf 963882479503720524) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 918828889097732140) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 125358016593996) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 855766396733407240) (lf 3195157) (lf 3195157))) (node (node (lf 103914386137229) (lf 85766739034136) (lf 103914386137229) (lf 103914386137229)) (node (lf 139650863194286) (lf 8412679166894570913844) (lf 139650863194286) (lf 139650863194286)) (node (lf 128108474425541) (lf 139653412798566) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 7674521151578461880332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 85770966892568) (lf 828759099599880230) (lf 4630585349)) (node (lf 127555698213028) (lf 15301640216) (lf 127555698213028) (lf 127555698213028)) (node (lf 58829979607107) (lf 981890277923356730) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 1130507970409906202) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1026919677798285323) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 8265123215508996046876) (lf 11879702701) (lf 11879702701)) (node (lf 123159329734800) (lf 9371954901322555981888) (lf 123159329734800) (lf 123159329734800)) (node (lf 1720444884563509310) (lf 1130531062570352702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830836387863) (lf 981902372551442443) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 9150611975841031946284) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1144030862041235540) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 909818389160312840) (lf 3277083) (lf 3277083))) (node (node (lf 123158188490896) (lf 1144008871808172056) (lf 123158188490896) (lf 123158188490896)) (node (lf 141300197744817) (lf 1144013269855191092) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118798886) (lf 137999849668616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293515) (lf 828744804740546580) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852274697) (lf 117656804573208) (lf 882806693846089776) (lf 40133852274697)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1144026463994478650) (lf 5167996997) (lf 5167996997)) (node (lf 2023543) (lf 1130517866685792292) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 12214951990) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1026937269984591944) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 138004682096734) (lf 3219847) (lf 3219847))) (node (node (lf 50029725442067) (lf 15033491552) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414162721943142426) (lf 819754095341912116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 1144031961552863318) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 114361557975048) (lf 3326247) (lf 3326247))) (node (node (lf 55528894341157) (lf 1026920777309929496) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 864791188845625398) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 138004279394312) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 101165002637332) (lf 3440987) (lf 3440987)))) (node (node (node (lf 42334217805837) (lf 864776894657298443) (lf 114361558089808) (lf 42334217805837)) (node (lf 792728653582860428) (lf 8486322014807327686684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769868) (lf 15033172026) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783959) (lf 1130534359494672422) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 136347495383051) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1026915279751823404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 15301640264) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 693635708220506120) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 1106026) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956063) (lf 9150449850652492824628) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 139652607492186) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 127550328913928) (lf 3408183) (lf 3408183))) (node (node (lf 99517413499013) (lf 116553870278680) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 918834386655871030) (lf 125908377182341) (lf 125908377182341)) (node (lf 876621) (lf 1103509461450686476) (lf 876621) (lf 876621)) (node (lf 3391851) (lf 7674593214670058078230) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p37260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ce06b80d31bad46c60e5804d00ea1a9c326864b0c9218e404e915b05fe040c10390db04520fd42d351a9855601d48d0805b0b061a7c1cf83a3074a0c7419580d9019246748d48e831c463a5471e8295034a01bc2429165235f034c6e451ad9c76069471051ab9c72069470f51a99d2a46a472a515b80ea06548ad51a984c23a0a392c8230e49469e03080b522c3458437c51a58a02051a8d1c8070e7d396672c84271b7546860e9825ca33f1a7c1db831d07392ba618383a521d1160e2c191711d45160e57485830d4e0acc13e82a722a63ad28cdc28b0d3e02d48b28715074a1b8c1ce8759060e083a8cbd16b074a0c1c1ce4b3196621d528c6c1a502852ba68cd8307232e160c13b8ea31bc2034c13a8e930512463434f8ae9073e06e415581951cfe385c8b5803b0eaa1b6c37c80611d6a054c18f8e32a33b062c8b3519b8d3e2ba41ce50e9856a43a4107519990461d528cbc583232b45c48c85193904a1cea8c8c6a7231f0a041428079054e46228c6c5830d4e1a7c05b80bb073e0b2406c828123170a148c4c1cd04b9461e22c847308de3b2476d83d50846460c76f518590461ea28c1c489035202d438887150db61b8c3e287ad0956152c20c517f8e7645f64128712a2ef05ac39d86df22eb1c4c05a51718d3e45a615083bd073d160e2c18eb4a2cf1a848aec07702e94566326864100b2016c19c91588b07160c8a9c69f22a30ee41cf45838d3e160c8b84b4f81e2052a2c1c0bb017e457c749858305423a8c1308e6504c638040268099060e0c7c719818b032a2d3a8a4c72b100e1d6a5a7ce4b01d6069470b8de102a600ec0698b378286018459ac7251663208c37c4b29904a1c7a2c1c69f16520e748a4869f0d42160c59b8b29073e0aac1ce915d22be3a4c326864106e238cc19c9151069219ac59a86bd216642ba594c3a522be3a4c350858315fa2cc4126915d00e245fc15091691d45160e2c18ae987723ad22c1c69f073a45248af8e9316521a7c1cf82ab073a2d24584915d22a62cf432686411c660ce48a883490682132c5a78ae90cca42bc1698583102a20ac406515f80f245d2594cedf00e245dc1d28b2922ba1a7c24a915f07460c1c1958e7f03920a4410787590dc61c5405a83bd22ce3a8a8afc4950d4202fc0638287054245b47518e4b22ca14848af80cf22fa3b4a8c0c46f08a545de8bb8b28a2fb114c76d846f1c012ca65948edea2a345f407280eb22a145fe34f83a3068a3ad28bec69f073a0e7c18382870556051c73f872d0392083c8bdc6eb0eb92ca62ac9153167a192c32085070bfa2ca23ffc8270ffd45e63ae80b50dd61c628bbc69f22920e728b6c6a122d945d61538258a2bb457472581a51c663ad48b9c69f063e45c61dc839ca2bb02ac05286a100ee05d40c4817b0316385c700804101021c1c36f876b015e029434f915d073e0e941de82b51d4545be057916b8392083a8aec0bf22dd454e34f9153073a457405f828705420a9c7518e9300e245ac8b7cedf0d4206b40d48e331c9645b607c8178a2d70e948b4cedf092a45948b3c0d31bc1459615a9163816a1da48b0c8230e21457e06b82b50ed21b6c3888489016945768a9869f0745456e0258098a2b31a7c06183a2a2af1a7c8aac0bb0745454e8a986a30c8218e42f583490d39454e8a98b4b06e2176485b869f1699454e5a58b1b1dc6177c5a186490c8208842e75151a29a392a8a7c1fb21dd4536350914b80ee05e285bc661216d452618f8eb4a22f0bbc0ebd1170f0507560ea81d70ca9451e27488298fa61a3c37ac6f5103d1bde37b8828a28b0d6c3198524811b0234241514387ce120a8a0c6630bbe1a2a89fc161030144f63e982d30dea1de4177513b8cc21afa885d10b0f0544e61779137902e44d64138774a267205c347512f8cba44ba37bc6f7102a1a3a898c4c309d144be16f82fea25b0414177512b8c660bba894c6610d1d449e86c8034a24b1bdc3cd51238f9e13a2890c7f50dea1e841d5511f8cda1afa88ec6f70f360eaa88dc79b0efb20ac3be47778f9a209c3f846f38eee0eac379879ea23320a488bc82b0ee5445616882eea227050418851118e921f3e40d87cea21f1a7c33a86c48e6b1bd439a510d8f961f6e41587daa21720ac40a51098de61e0418847d790561f5a883d1010ca944163a4910390361dda880c02f0062164a87fc6730282140a87ec2a504ad1fce2a283f908f512fe40c881b0fe512de25b80bd097d43ee32c85a6a1f31b2c34e50f78986139a87ac01b0062100a879c541037543c617a80f5025543be32e834b06c60bf2876c0f1025543ae15c90e98eaa439e41187688f1f208c3c750e58d3e1b3c871c3650d69438605e81baa1bf1ebc86ec8070e55436e06080c5006943660e781d10ca9435e34d851aa1ab150423f50d381e204b2868c5410905433e05c81bea19b1a7c64a457d81be0b322bac57d0aea1ad2865cdd30a42376a864c65d03f616ba863c07b07b611b424d844ea18b08140f88034a187192c31e90c18a920db435a50bf8a921ad285ec2a904b11fe641387f8a177150435a50b9887614a22c1c5830c6942de34690b58d7a42ce40a90b1905620a2857c6650d1d42b6333868ea157134c26a8034a15342a430081fb177542a60fb81fb15c9429e16c837306b142960e982a50445428e2a584cb0a45) (ReplayFast.packedGroup 6 0x9843898e550dbe013439d809902f605aa378d1a90de239b290bc03b00c147160d68e788de3160c8d480a3056e484473385f91c3a1a9c34f837107720e741a483410de2176411a8dbf04fa39341308b49168e2c0c4dd8ae30cc2054c89cc2d30eeb44e434646f18c92190431c85cf1cfa366c6488da3177647142ed82d3075636443ce85a90de207743ba82eca4230a9c8fbc69f0c9a19048a9833907450ade8d491f7056d0e4e2dd8e72856f0e4c8b6858301460a3c8d491b524220adc8f892171ce6125c90d92130c16487290fc8250e0d4876350869f1afe3264125816522c7458c15c5213a352028c90d85830b66484c73e521b81ae033c90cce77230237aa909c58323521a8424b80a3051e486415c87690db6484c6bb521984c2393411a8e6ca42f0e4c2dd8582a42b0c1c8b542b7a2da0e4c8d48583056e47c62dd8e36856f160c90885f923520adc73c86a123e1484e388876104a6059405a80d31b7d0ade2c1921122da46d40518265039217e4147869f04a21d843b186db0dbe1da43ab916b060e0e741d282b6a4230e4c2c191a9241f16ec7335201874a0aea8ffc0dd009a02628fec071039211148edc2510eae47064128762a35b47043ac4393814647fc13283928abb05942ae8e46965f479c6cd4393872647fc03891a90c8219242eb916d0b06028c1478b2f1c6e072422287550eae1b6c36f87690ec609442fc8e432302391406b91dc965f47fc597839300e246a432086490bae160c05191fd23b6480403a828f0d421a7c9038d9b1ae632346cf80970c1e46cc22980c72359480603886a11d9a125c73980d70392466c6b98165191947f68ff83932352190432485d70b06028c147918121d6476e2fc8d9aa1d739cc6e9844501a643aa597d1a90c8219242eb91d50b050e4e05185831602125c1c94b0181a6033c6d64393a32247fc03891a90c8219242eb916d0b06028c147839301762c041318b2e872746448ff91a90c8219242eb916d0146160c8ed807122da0a3c597826307262c02597c0711bd6379c6fe91fd08892c0614786a1165e46b458051ffa352160c051828f23ee399c6e0849701a648046f6920508563a2c07091ff072745b402c86a70d4a15e40e081bb07262d3c0d1520d8e22208c3825201a41a46a48fb8dc100ea480421584271d163a1c06e8477009e0272906c0a3235247dc6e080d30b06125c733828f2322480421584271d163a1c06e847723fe031c905c579097147de03c82a704b247dc8c85209819e09ac15c52078d4235cc646816115a1481601c91bd00ca084437c80130db61ea420d518189364602901c7b30ddf02d4377871aa37b1d543ae86db0dd61be43d891bca40346a48fb86410c92175c8b6858301460a3c7338dc1092e034c8fa91ff018e460474483d908361ea43d886db0dd61be43ae8065000a08428ffd16d1c7246d434f83a3060e084c74691fd8eb206a48fdc6e323f31c5405a51f780ea1a7c1538259074609d418f8238a3eb46cc14786a1236a38e46e084971ae632340b291f3816a1c4438a86db0dc61be43d691bda37a01928f7c8130f5946b68b6869f073e0e8c1d2830705761da436d87110eaa02d410991aca3c71d743f587b0a3b7190432485d7051e476c22287550db61da48eecd9b191a092c15c51db80e20a3c73b8e371cf212340d48d9b191a02d412587190ede0ae28d6c1651c6d45ce0e1825c8dcf45cc758444583920842051d1a90b06476c8d686e71cd247bc74081c922da38ec06580a30532371406a8e9f22e608e4750804d088a1b7c3ab91f2888b01d424b87630f7247748c08e9b0bf21484128844504be116404e518180ea1a848c046e7a35a032c05291db0b0646a473482991c4247bc74081c91b8a46748f18e3b041e03ac3ad86e70e56050c0a98e951c160ee48f5c1950371479e1258c8ca3b30f642808420a35b476c03a91a91cd2160c8f591ef1d0247648d691e6a3b3072414c91d923e716ec10851f18a4235da8ecd16d1c76125c14c87590dc61c548ec80b4a3df01d434f82a704b209d41cf83a323db0d1411c51eb80de01c471d8e81229a0a9c8f4c02f04b9479e24b8299016a1c54371875923c64796107916b03863a04153825ca3c71a7c18391e2a35b46748d651dba3b61a7c8f1c39d07723a528edd1a90b0639a48c8915f1d02072414c8307041e1d64371871523b637bc0368ea1093202d40668dc4a3c303848efc5790381477624c849b1d3617e41ec8521088d476e8e9916d1c7647660d48ea0a2db01dc8b651d39c4206b475051a98b061a7c15591a92322474c1cf83a3068a088474a8df104c6475634f8b4323aa2d128ebca4714a2182c52451d58c162d328dcc07104c6033c8dc51d3a35246448af82ab0d3e3a0c18e83a2a3a30394075914d1c71473e03080030285473604082b50e0e1dae412876aa39701ec8e4c49b019146c65ec8af7049630b28d4d1a9044e46c28e3c8130e51471634f8cd5199a182c66451c38e5247064098714a37743740a151b1855603648d480752342016c2c1869f073e0e8c06483a5065646748d8825f23751dbe375876ea37746ec8df8e47035a38628dfc1a5035238ba8ddd1bb1d2946f6003841aa37746d424291b901a61a8411482211b6e46cc6ef849b219616cc6b951b9851e45928dbc5f91c5546d603780711c71)) (q (ReplayFast.packedGroup 6 0x2efc526830904c638646f3814b01b201348ad802f013a381410381150b4e0fe469f522f8c721934324869f1c6a43bc1308bbf1c76077c6ca85a9046e38f21aac355245b0e14914c69f1b4946c60ee869f06a20d2c6d38bbf05da1dec3d2882121590d568b6835506e21934320922306f248a40ee91b1044e0cf45f7922106a230bc1768661245546c68b6825f0c9a19048d85229a2da097c3268641245246c619b91b0a4531934914834121de2fba914d16d244618e4324922916be2fbc1a88c2f0cc248b413081df04ce30842d48237233a37ba916c2ed24571dec3d288210d1d48a631c864d0c92190419e8345045e16a43028cc0a44718e432686490c821a7c6188337067a089c11785a90c0a365216ec35b06ba0b7416c82d3048e1c7e38f8dcb243636da38fc6a1244638fc03b916d1c4a05e48ce80f31be6383c0668153244e018437c86fb104620943aa871f22d639bc08c8df304ce098c72b82251d2d046603b86a1244a383c08c817b02e9489603b86a12449489e03b86a1007200ec6f98e0f244b03cc0c78176a4471a7c909921b073e38f4910c34506962d7a90dd2132336454c8b88e94a4270abc908c2a10145466e8b6864d0c821a7c15980a3055e454c1d1919b0671481616c838506b5456e06c915aa3bb1a7c15791d5893a188a8e8c71f104a1bea8d5ce390bf2390a865d0cb1b6d1576242849f093a15748b280d71daa3b342908e449c530acc34f80a3055e0e8c8af8e29234a0acc05182af0c9a190434f830706720e7c1d291b92356471424e91b2a38b1a7c31151bb893a03228dcc2890516399a8d5d16d056a1db44098759236a1a7c8d58213235f16c430f51ab8d3e38dc311848522ca06a473c51a58566028c157869f0746466e110861ea32f3a348e89157835a46928a8c3d9002943ae34f831f07453b46079914c9c5338a473ec2af22a5396634f861e9c530acc0514df585a63962308d1bb0e2e1d6c05a8611042937c641187609bd301e4153825904ba097c0e1919a965f16ec10946f1816a1b8e8d6916a8dbf204c3ac46db9c3e38246e085b582a6050a15bc8130df9099605a91c3028d028e8d485830d421a7c051828f056e09942da8e731c3a486c03d84970db637a473380710dbe0e741839153018e115c018914d1c6e069407580b50e2a1b8c39481470dd7140473c46df8b6a46a41328e730b06028c15b83b90db7125c70e921b051e1a7c326864106720e748fb83a5054e47147338071016a1c44307c6db0ed20aea2dac2b70b06028c14791a90d421a7c32686410b6a0ce41ce91f7017e031c153860f08ae00c41e983db229a1b7c7148e1f092e16ec222875d0dd61ec420d84271b691b7e8da83a5051e3a0c71e81c9092e16ec0d2821123721d646f886e323021c5475780d70169183e2da82651d5516d636f8265056e160c051828f2352192432086f1046a173c3078ed10b6a454c1538e89165e43aa307c23503ba0a3c350869f06e22d042dd8df523aa07cc6cf89771ae632345db860f22c60b4c0b28e5985da39560eb835a9c3720ac3c14df58b7637a45a0828f0d3e367c5238b2f0c1e370470f8e9102a610b4704920522a60ee46f680bb23d537a634f82a722a11bc6132858301460a3c8d486490c82175c3788e5b1b762d0424b85bb1bd2397c2158d029bd336ec3509181218e37a472c92048de3160c0518265051e46a40e286f11ba60e4c24b80d3042246f42158ecd07724782378c5830b76028c5a081c52352190432485d70b060a3c37882109683034c06791b3230236b2378c583092e1d5436d876901461bc42c180a3051e0ae48ee825f22be3702378c7550db61c1403d86a1007a46f421584270de23b148a983db018e115a378c07b0d42460424d90c71bea114c036826b08b2021236fd1a901460adc1328e551cfa091403886410c9a1a7c1ce8339060e160c35386a10c921b7c03d85d71c361bc411a915304fa3934063826108ae2d040189213229a38da70dd1a90c82192470d85828dbf01c414786490c8239cc0e4916b0eae1b7c3b1825104c2396c11a85cf22ae3b4273ec69f073a0c1c2c1828f1cfa0a9c73384970b76084c3ac86e3100a184a73ec69f073d39568d483b90b0639b432086491c37175c2dd8d9a8de339f42d98d9a84cb39541dc86f11c3607242c185f900e6028c147869f073a0c1c8b587570dbe1d8c13282509c9f072434f82510ec21d8c36d86df0ed21d5c8cb82b49c6344dc3464e1b8b06028c15b807309261bc472a8e1b1c6248448d7915f23a20a3c8d486490c82454c1dc80bb037205ec8d5919d031237b4704826b1c9e08d42e78e911b8216d40a98a46a35701cc8d58e39016a1c4c36f873b02d614847465211a2be034c6e051afa2be48448d791aaa4230a3c8b151afa2be45340798e0922ce05ec147919d1bda010404091af0e0d38c62c1849300e60adc051828f04be46447188dc101a6458c8ce91aa9c630adc8d492109c3739543788583056e028c8d48e1b2422387a70dc073051e17e40e48e31046a36d470d80d304c2094490ec763235f1dac15c4e318c9219042e78e3122af16d46cd4e55856e388c72a81ad1d6139568d482b723ee0a9c05f869f0c82193419c839d074a455c3788583092601cc051828f1d0646e46f8919d1c7a03ac7588521235e07248cd80b504be) (q (ReplayFast.packedGroup 6 0x1b4067804101021c1c382882510461c4c3b0848d04ba031c14382a908ae3b0475c8493016a1ba60d68ebc891b37cc0368e971d0a0a2412881c9038e39bc72b82271d4d0e0e8b6855d0d4e1a8432486410d3e1a8c1c18731091a1ba41e88351069605e40ba919d005e06d4140828504ba089c11a81f70552173c3cd88a3177e30c416991b091471e6c1c28c2c8f371a848668c75192631f46428c8b0a9a176c76e47318aba1a9c3268641067a0cdc10e91a1044e0d1413e88d887071574353864d0c820e9446c8383067a0cdc10e91a123a10dde1238e3f11460ddc1c1c3a517de333c86643778232091c71f88a30b3238ec14683771c7246d446b8e37039236dc12880d30ec2439c15a43778d461a9c2cc82471c7e228c37483d106960ddc71d828d02321a7c12282a5055238dc72588f50f36262c5df8a4d18620b4c1c1830906be1e0c41587311c8e12648b280d302b1228e1bb80bb0b3238ec1238e3f051a04643268641060e087471b8335068a0d241a088a3048a0aa4725869f038223d4479879b19a123d6725879b219923ce34f8379177e29346d382d306be1e0c4158773102a0bbc85781151abe142469f48d98d3e2c0c5a48379161d228e71c91b50392476c8b54377848e166408c88a306ee38da451ce3f0aba1a9c34f86a32342235c4518b0316920de4587834507a1228e35388a291af38fc353848d114709f41138e3c8dd32fbc623448d8d3e44945814377823216642ae82470d4e1a8c1048377074a0f441a2835109191576353807900ea0a04451448d8b3238ec1238e3f051a0464350869f091a1ba446b8c3111b2305c73e875510461da415a80cb019215745af46e9891a166471d82471c7e0a3408c86a70d3e0e141848b491312369c70c814b005e097471c827d23fa08d40fb8e490bb63652246c5991c76091c71f828d02321a9c58188f317ae324c1848e19029600bc12e8e3904fa47f411a81f71c92176c64243779c6e166471d82471c7e0a3408c86a70d420ddc8668c75160623dc47a8c4706f62f5c73e8e3d0eba1d641a087eb10262dac4f586e90eca094c71c825d0066070c0e6828501b206e40ca80971c0a115462d8113020e390c21c801486ef091c72780591c6e166471d8e3f02320ddc0698db686ef2fbc183828d0d3e241c1bc8377131a39f43ae87eb0e3212344c580b4891b1a7c24280c90c460384725848d1c89241e48382b50eda204c3ac8e7da2d6083c8b98e389c9f38dc71f864d0c82386419e830917de2f5a123c69f24260e7c2cc8119048e38ec8d28e37051638a48c880750146484c34f83a51cfa456406c83a301920c1c24f849d1c86391403980d71c9e0ad471c876d04ba204c0e18759041d4746113827c9d2b0edc71e4599823245c4648869f0b3238fc8e883791b491666648864d0c821a7c8b68e9504560cf42cc8bef058a44965a4838515e92fbe34f8bef06e60e146684bef8d3e30c41bc8bee8b33192431c8e95046208dc2d4916d0c9a1904115833d1cae3afc8e891250b323082892cc9105660b64892835aa3a347446665125875244943c151d1858a2d1274ad16d19221934320869f066e3a541628b4923a22bd274ac64d0c820cdc648869f1d2a2fbc66891d1870a3a9a74ac64d0c820cdc648869f1d4e0de41b98c30999f0dec5eb4c2f844a0cd208cc11919212dee89b82ec96bf392c3cdc6b91c8d1c7e12a876510261d64307c44505bb16c430e4247a426466c8a98e948233046490d82471c790b6e33585530d7d091e08c921322a5046608c82db05ba1e0c415879b048e3a5c30782311cae0ea4919460f85b63a9a123c11905b638fc8b68e2504be0d54742824705ba1e0c415877304c2098c6f992251c1e039c38f838985a60bb208cc2db05ba1e0c415877305b2183c183838904be0d54742811904ce46746f9435580ee0d5208ccea700ee097c72b82ed0462372c74b81191be6098c74281cd04b50466069922722da38949128e0f01ce054c90b91d102310e2634f83888c1f0c1c16d869f1c7e0e2690983a285b748b416d435584b600bc8a642db86aa0dc416e8783105620543b9825f0d4e193432086a305b62d7c1bc860f071201dc8b6833717de0f4416182591d050e2612f8e39071201e43df4b5f86aa0dc412f869f131a488c8b68e3907121efe0e1825a8c1f18e4324869f0c1e0d141a4834119a2333c5bd86610d1a0bb42ec81dd0b5248c2307c6390c921a7c6188bef24420d441768c2f03ba077c330868d184217642d442db86aa0dc4326864105b6183a16ec64d0c820b741b8835506be0b6c16c860f85a60e248b6922306f2183c3df822724420cf45f747bfa2da01dc35386390d421934320833716be0bfc07981788c1f1934320860f244243bc19b8b5e8c1f1a9c31c864d16f62fbc1a082fc8713097c350869f1c7201e412d8259003a00cc0e681d30176031c143829d0552115c71a8e371c76392c721826b041e01cc2498de70eba02743f584590e321efc22183d71c8211dc72280d7016a0e246d24355848e0d54917922906f248d471e8227046236dc71b8e3b01a645ac3078754a46b38d41308e3b1c7a48ce31c8649046e16a49188bef1842077c9105231868a0d045bd81df198148be1aa825f0c72192434f8307070a0dcc4c6898919a248bc71e8227046a08c41a58e371c76) (ReplayFast.packedGroup 6 0xa1c0638e891d3639cc06981c90d3e18742d8911d0ab632620b2c07f055e0a1c06380bf0a421a840b28eb91d76114c22b845907a6492a0b2c07f055a0a8c14380c7017e14840d4806f0d421a7c0b2923f08a6115c22c83d307b60b74762525b884e48e292cc7c509593b160d4806f24963a7c76280d3092a492621391f2a47f1a7c7668e7301aa122c0e4921b85ba44728a8c60104a901fe34f91d50d3e188c03f91510a4206a4037869f090a127c75c925b1d9a0e8c91f80d5060e03ac2808265051246268b88e9aa2a314840d4869f0c4601bc34f80c1090a127c75c8ecd1d120e7c06a88f304b239cc6f482c51d3501fe34f91d500fd059e03c825d004a486a03fd26102ca0a4c8a8852103520084037869f247e3b3407580d5091602d438887131046209437c87c50e761d8c0b486231d9a035406080bd0856462403f824e82cb14840d4806f0d4205940b3807b093e009c22b51518d3e47548a8521b8d4e01e412c825d0192073492c515180b200840b3829324c21a7c311806f0a423b3406a81a9091602d438a88130f5a1c4c41287630e761c4441187c50df2016406080bd08564624127807f02d203940088eab8832317e27f814c80ff05ec352825f00fe026404f804f08f501fe766848b0d4a1a7c23f8df700fe317c2a684aa82cf06a492441659d9a122c72d402182ca059c0108eab055e454475e4eaba2a23af48a98eb0804305840b2806f00423aac251921b050e0a8c15782a923423a1424a8e97019a00e41318b6b0101494e24e91c4a307009c0644eab804201bc35286a11d5601ec24f845308ae11641e983db090601f490d8287055e460c8d0521ba4c23aae01085211d720abc8a98eaa80431484350835724a6009401080270186031412e921aa4cf43ac75846f19daa01bc24392671d1a0a4437852679daa121c037807904b237a41628ea0a2a301bc34f83571d1a01e447982a924ae097473c8ecf0386073414b8e61007a4544932d1d51da9454606a8487016a1c4c41286dd22a1498e24f8622a4c3127c8e2525b9d720abc92d525f855e188a92ec0d90191496e8758eaaa4b30374142525780f20aa412e80330d42127c22b52558b624472929c3570a4205840b2806f0d42125492484a301c212749278e8923b601ec22980cd0072032422c8083050e2daa924c4950a4201bc35286a11cb601ec24f845308ae116401983d307b6120c92480d9249603241548e8a9cb73a24766807911e60aa406a8e5aa4a30a1c311524f893a493634f82a90c45492e037918381aa10ac8c15249850e0a34064825d01b63a0272dc25d085639cc0e682971cb648de05a803d246d491e76f85011c65491632586410a0e1a8434f8e851c3e3a3474985010d72352a921cdfd23023b52920ce0123023b6a8d0cebd1d7637cc29091a0a3b73a346f68e8b0a424604744471b8e3602d2129c3570bf2476c129523f9c5e1484715523d9b4e3a1414a8ec0a477115c91183db1d6d228e8da86a10d3e48ec63d816f01d6228a91dcc5b06ae387c74686b90a02159a91cc0b5246f1c4441186f900c948d627d851aa4671164229523188b212aa917c153028948b62808e2aa45304648d58e4aa44b17e42234da78526369a911c71110461be4910c03f084e019290dc4571d1148368cf8eb0a3fb0adc3e3425384a6181c22151db85260d5c008801302de10fc12a51d1885a47ca8e7c50104c946c635c8e8ca35b125c2478ed2a34b1c4405a51a1a3023ae28c4c00500c945fe728828d1d0945f68da8e3922f3072488e5161a2c20a6414d8e6ea2c339fc14b8ec0a28f1a8434f8e851d121ae42908d74a24b16ec2224d958b76365264ac69f0d720d5c2f88c94a23b45e41084cd199a202d2407c827101e18d2386c0810e1a1d7265ec5790979306e350869f18360dcc1bd8c7a97cf1a8434f8be7197a0e1461f438b86ae0e2a873c2b70ed9433601e80609dbb16c43134e7d9d2609c47324e5185260a2474b4e4f8bf23b3a702c039007637ac9128e069b4f0a6c7494d95884e106a59bcd5f0fd61d74107800f000a2cda6afc7010e5a473a69fd1ad0425306e350869f18360de45e7438f8d720e3a668c717100e1e52667ce9706123882649c69f05420e8a645c015016a45f436e4c859ca23a0403c918898b7316c7254271839a09c263ec0c70979316e1ab8e92972f069c0378b96988f07341404c31853a399a60bc7990f652fbe03a827304b12efe1518622972f0e2c0b487970fd61d025b5d20d01692d7e1ab80b522fe05a25a4ce8106ae3a5a581c07911e52ac647a83ae84e301e4138825a94df30a41c28d9e9433033450c4a4d82a6383250cc08100c627ae15b870893571a7c4c6c2a1073d262e038824e93130de41d44907853a09723c2c8270f091c3e3cc870e8e1b1fac38648f7a2e238ea47ac7310f3d1bbe37787c891e7074c152825c91b3235c4e98b97022229ba46bc8d7021e045455848d79432045c4d548a39c5e1ae47194819816a458403147dd900e1c5a3ecc4c5228d1bd637a87d28f9b12fc2b6479b8cc21a323c1c8270fb91d8688e87828e63206c40c45998e3202d22aece3f22da3892246ce23070745b471e43778fb21fdc4184247904e1f320bac2d305dd046608c8599048e0ddc2ae838322da389474b86a102f205d48ce802f006203cc0bd8df31c1e)))) (q (q (ReplayFast.packedGroup 6 0x1a7c1b883570562202405a80cd01aa490435c8c8f0b764862404c69f24361c5440987ad0c8219242eb84951cfe3b2487584270ab2106230ac07f23f6185406980cd01aa46848b8843c8c2b021c01091fb0c2a125403781a912020a5405a871510261d6489280a31cdd1856010849500de06a404391fb12020a5405a871510261d643d6871110461f1403f91892446058c03781a9052a02d430a869f1cde3b041cf46158e321fac40482950c29462603d86a12311488e14a869f1cee3aec0e485bb07460c1c10a51fb804201fc04381a900de1a7c1ab921b23f5481e1ed80db090547ee8fd80cd01aa49028fdce7f03920a4c32086a10c92175c03d8495016a1c4438987151046209440986f90f8a1d8c3d6824f23f63a8c8ed826307b638042398454a3f71a8403d849521d6058c76d91898936038c8c1d18308ad058e2158162a1d71a7c64789038b6e3b8c11b8eb482c701ec35085590a9a106425583d308b21152043c021010e058c58192611d09058e0108087120201fc03d8495035201bc35081631206031c14382a7053a115c7378e9707b616ec06992491d6d240e0b18021010e240403f869f192a240c8b0828f05320e7c7348ec1876e39b2481c6a100f60974019845508b2115c24d825904be190432485d7092a06a403780b50e22208c38287c5230e240c23980972312153490384af0b7639da480c5831d81058e043807f004212540d4806f1d26399c7428299120232548fd8162920300847498e67053201fc03d86a1018e114c22b845907a60f6c925923e82c71ca434f83a3060e465c70f90eb1d05021e03f807b092a06a403786a102c6031c143845707b6021c581829f1d0e3a0401f842701a648e2043c07f00f61a840b180c708ae00cc1438901053a096c043922181a6035421ed25b23023a7a043c25f00421a8403f807b08ae0f6c2298495035201bc34f80b50e22208c37c91db0d7246248c08c9900de02d438888230e0a01ec350845308b205840438deb0b7610f28c4c6a50d3e120c04b91890d3e2b628edd2211d91240603f807b0d42058c063845707a6114c22c828700423a4c9258901019a476a0b1c07f004212540d4806f0d4232540b18b031b4e02d48ef90c724463a1a8efcb031d1610ac24a806f0352369c05a871110461f1474986b90d3e36942ff84ac992b01ec06580d3019a03548ed825d004a032424d8e9f17de37ea0b1c02106e24584350807f00f612540d4806f0d3e02d438888230e0a058c35c890104b20974019845708aa126c64a918982c232628c3c0390109325622c825f016a1c4441187050d3e021c481809715b1240e6fd8deb085616ec8f949018d72008424a806f03520dc48b080b50e321fac4048e670c2b16ec30b416380f601bc3508e9304b2097412f8033039a11547328459230e00f40428e0080ff14840b192710a421854744802100fd1c7e27f81508c2b008424a806f0352058c1438521053a3a6c0698614887b02d438c87eb1012185a0b1c163004214847698495035201bc21e8e89052a32544808eb9120602d43898715104a204c3b1875924c21c7a481c0d323112406744869f06ae1ae4481890101c2032264ac0210a423b4c21e8e89052a12540d4806f23be02d40698e9b22e2325475c526d8d7249b28efc0210a423b4c21e8e89052a058c34f871510261d641c68eb907460c1c8b592611ce50e3638b88070f2a02f4769829503520d5c35c838d074a477a936c69f193110f601085211da612540d4806f087a034c0668e9b17de37da0b1c0210a4249b49378e8902c649c69098eb8a4df125403781a91d9a03541438615816a1c643f588091da60a9c14e8eb91d361ae430a860122c549b62908ecd01aa00847698495035201bc21e8e89052a02d43898715104a204c3b187590e3e01fc75c9261a2e246a290dc6b919311c7e14a869f1ce61c7c75c9151a42a0e8a38fce7303920a54037835722a2093a21ec07911e6097473981c305320e4c88e41638a4201fe64a8ed2804301bc350802100fe058c03d849f24ae115c74683db1d8e00fc213843d1daa46046fe80cd24c20a1c15182ad1d4239e413181c9049e019415b8764887b01bc06a8489238a0a1c1578ebd034e48e20b1c07f004201bc34f8ecf02c61274936828705460ab415782a91d4239e475e8e8d01a607240d3921b087a1c7a90dc49d0d3e486a936d25302c5499e069848f23a1058e03f8ecf00de1a7c76a80d5090e058c0638287055a0abc1548e791d7a3a340e481a72435058e34f81630c453b1624383d91ce310ac20d416380fe3b3c76a80c107b210ac7628ebd02c63a347389267237d49a68b591af237939c634f842b00fe3b3c1ec848724d239c2935c3b71d6149a6767848701aa01bc3d688130e2a02d414486f1a2e23a820b1c69f07460c1c1cf8ed501aa01bc479825d1cf2070c0e68e61007a019437c88230db200540b186f09d8b01fc21583d90182121c06a806f0d3e069c0b28e8d052602d438a88130f5a39c68d7841a82cb23cc12e8e79039a0a5c91b8e6080ff0594251807f05520ab41518287018e02fc29081a9004201bc3508ec508a64604236845707a648fc92d869f0c3a16c424a91fb1ce1496e06980cd1bdd39c63d687590836109c2228e70a47f06a403791db1d0e033401c849524b53b1615482ad0546) (ReplayFast.packedGroup 6 0x39fc35c92331aea105467a438d834e01bc05a871510261d6406380c100421a8434f838d0b7631cc6ba8357070a1ae4746917304290e360d3806f016a00843508edf1db61bc424d838d24db0d5c2fa8c74a4d7031c06281a702ca01bc3268641093e12747668ed51cee0f6414b80b50e2a204c3d6926123b2106c2108e2d085a13fc76c8237066a0542930c69f235d494641287b8a49701e414e80c8a49301ec229470f88561c3a921c0df0191490605a871110461be40328005223948fe06f81baa4671ae42b352318d7235fa0b2c02100de1a8432486410d3e12242158165177e45842eb92311d7a39bc48081a90b7602d46ba87110e2a208c40987c50f5a12c42a9870ea46305945df916108561224010806f02ba1a840d380b50e261c5438b88251026201c39d87ad0fd21c3c27f80df246201ec22b80270062032414e814d114548c638a88130f5a1c4c41287b90c8219242eb8489004201bc9188e7124660e4c2dd8441244a117473381631bd548ce010842b0d421bc4627c357189d48c6350869f07b2105c7678ed310131ae46ba470f8832107c1e983d923f60e4c769416588561224010806f0d421924320869f02ca3af473781a90e1e24048b085d70b7602d46ba87110e2a208c40987c50f5a12c42a9841e8e1f031c244802100de1a7c24f8eb907b21c3c3d9d1af1d891c3e3d587ad104a204c3dc8715088202d422e82911be6058c742416588561224251806f034e1c3c8b084a1016a1c4441187c5246213fc0b280c501821a840a687b3006215a4404416580de069c05a8717100e1fa438988250e76031c060802102ba228c923816504ba14040e187951c3948c638a88130f5a1c4c412873b0e22208c3e281a7017a03042158489004201bc350841907a6004422a816b08b205ec25592238ad206ea387c1a7018e0314060848900de1c3c27f9223016a0a4c14b8e791cce140412e8e1d005e05323d9c0bd018a1934320815103820f2419a470f893e069c06380c1085612240379231016a0a4c14b807f1cce0f640b18259083237ac12f87b308ba1c3c8c352318e261c5441288130e761eb49108418a447127c06384890d3e1c4c38a882510261cec3d69221235e39c2910c1a7004201bc00883d902de0d5c03f521b816a470c0a252198d3e497a908c69f24a1325605a87110e2a208c40986f90f5a325420c520d86560e8a8fdc6a123eb01ec22b5159a2b203228d0c28f053239a28cfce811cce16ec8fa50eb80b60a7c0644ec99bf6058c7454ec79d26058c7004ec18c02093a73ec42f09552efe34f8bbe8dcf1a7c3734e61853e471264ac00700c92fbe1c991788de31c5440987591d2601e44798e7f06e2458473e829d038a09741078025005e0c1c184814b1c651b9e156862284a70c2459b415f891e1224744924f1d99021e14682971cd101fe744924f1cb50086010807f010e057c37882b11d7a094c37391be84a73b7c1298295092e01bc0e487958b764472158c6f100de069c1ab82b08de3033406a924285633b7c14a82b1092e47cc34f8c990c16324221cc45508b212b20afc02100fe3b7c043849700f601bc74688f31cf20a642dd86f102be3af40d384388de301fc746808701a6325414e8ea0887347cc158c6a1084e10ac76390c71da9021e010807f1dbe3b3c04380d3019a3a846fe91711d7a058c74685f906ae32420b1c29d17dd021e03f8ecf010e058c75e42539cf248348d44163804201fc051869f054249ac1cf415f8d3e01e447982a722be39e412e83a3073e097c14c81c3060e0e94107875510461da415a86f0810f008403f8edf092601bc0d3829b016a1c4c412873b0ec61ee40438b0304a63a32043c02100fe3b7c249806f034e0a6c05a8713104a1d8c73c80871d1a17e41ab81c904a9021e03f80211dbe124c03781a7053602d40438ea100f20a6c8b1825f04b607341368e60810f01e438988250dba1c44411870500fe01bc14e8bef04b209746fe825f038600e48c380810872057c00a407f804201fc04382b102c61e5406680d524c246823cac087004201fc158816312020a5403d8495035201bc35080b50e221c5441188130e0a1f143d68ec123523a5c21e8ebb0f2a468230ac2630c293b060108495010e01fc15881631d8224026cac42b00f61a846ca4ec1853e462403781a9052a3adc75d919f1d5d3ade05a871110461f1438a88130f5a10f603d86a1085612c4256854b08b210641e9845482c706a40378357087a0a7c910843d053e058a21ec05b00f610f406580d3019a0354064924109361ae474f8eb701aa01ec02d80cb0192126c0698e9f0b6608b476c4eb78c92190434f8c8f1ccb08b42e6443d852610f40b1d26d02c53656738841f07a6152c404d23108a9058e24a8293016a1c5440987ad0e22208c3e287050d3e3a8c40481631931202603d86a124823b6c3cac263093618569199186887b49b48c48495016a1c5c40387950e2a204c3d6871110461f1437c805b1db6058c2158391060e10f42d882230396399401e8064887b10ac8f942b1810e01fc01086150562202406980cd01aa4684150843c9013008403f80870c2a0ac403d86a1018e115c1ed83d3050e12540d4806f016a1c5440987ad242200844808e6f1b2a3ada158c07b0d42031c22b83db07a60a1c32086490bae091424a81a900de)) (q (ReplayFast.packedGroup 6 0x9324aec35706122f3a3dfd163223a097c3df458380de02d438a88130eb200848b2820f060e306a21cc6a10d3e48c2126c165004219243208439049a46a42c185ef8bae1b8a126d27308720934581923d004217ba126c439049a008403786490c8245842eb8c5f12ba02d262fc6410c92175c8b0842b0e221c5441188130df21eb43ac870f0dc6491c02c84ff1cfe491c0328005041e0c1c0a84c5b8c8219242eb86a10d3e3a5c7348ea31d421ea635c85bb1ae910e6126869f24be09343739273049a10ac0b2806f0d3e10e472880b50e221c4c38a8823104a204c37c873b0f5a1d643d483571cde49048b5806500d216c418380070c4e106406184ff028205447124c3180de059472880b50e2a204c3d68713104a1cec12280210d422d24475816f01ca0044075841918be388221cc165087230c4043828b1cdd30c6126842b00de1a7c05a82dd24ae0aa476e8c3085bb01bc34f8e6705ba490221cc1651d2e3a0492b8e5a849b059421c824d235249cc62d4d3f9d7217e46bb4c5b8042059421c8b03049a46a491e85ef885601bc35080b50e221c4c41188250df21cec2f787a906ae24042f88d768f53008403792768bdf1a8434f8e851d2646c46bf424d8872031c34f824d24e648348df424d893e10e458180c70856059401086a10c821a7c32585ef07460c1c18e832b0a0e316c3d48289190a351c1268c688f5310ac03780b50e2a204c3d687291a7e3ac43d4922c990b3a842808e2098b73a347448e1f07b2465c280872f189f305c20c45ef893e031c0b2806f0d3e35ec24f84391606031c0b2806f0d3e3a14740828d189d10e601086490c8217bc2eb843912bb069c48086e38d421a7c6bf8d770c1635ca21cc1650bde028c0b285ef0dc610e4122842b18b6257473c4c5b848a0594371802112ba39bc3788e7e92bb01bc05a8713104a1cec38888230df200840ae924100ca16ec001890118b605ba3d9ce970de23a8a371d1612342160a21cc165018e03040ae84a3085617bc371825d006601bc05a871110461f14250842b0d4210e2371c6410c92175c8cf8e928bdf031c21581650d3e17bc05781a924e639e4750839f07460e9418386e324d23a32371c0c70182097412c81c304be43a22f7c0c702ca01bc34f895d07460c1c2f78e791d420a2c05a86e31cad17be0b285ef048a1ecc8dc82911cd11ece2f7869f018e25741d18307093e01bc05a871510261d643d4916b1ce51ea603780b50e2a204c3d6869f0f6517be063869f12ba127c060842b02ca01bc2f7825d005e073472b8c85051639cc726803d00ca1be441187a90f65321606380c502ca3a6c64283d9007a019437c88230f52106427f8501029a388272bc0c7018210ac34f839f074a17bc12c825f016a1c54409875922ca1a7c06383a3060e03048f28e688bdf1a7c7408e67051617ba4aec49f018e0304215816500de3b044ae825d039a396c7378e971cae0a2c91b4e5b89460594010806f010e396c05a83d90e2620943dc84470bfe1102760c49f018e0594037869f1af73944627d27101692576063816500de1a7c7408e851cce0a342f7d1af248105960b285ef0912121414f84951daa46245df91ac8bdf313c2f746f18d421a7c1ab86b918f517be8b8895d02ca0a7c581802100de1bc48e2923d016a1c4c41287b91af648ec037816516060a7c4ae86f1238a48f405a805b00421a8434f85ef06ae31ec47786b90192038c76d46f192ba0594581806f0de2398491e80b51d7a1c4c41287b912ba4894730c49d1da91bc64ae8165053e2c0c010806f1cc248f405a8713104a1ee43788d7b9d0a3aec480918923be3ae2378c06f016a1c4c41287630e76008435085ef06ae31d40b7800f1d8117be4ae8165053e2c0c01086a10d3e1bc474586b9231235ec2f78e889cc31a8424f849d1d9a3aec9368e8a92bb2574627d17124e525768b88c4f02ca2c0c037895d1cc248f405a8ebd24771c4c41287b9244b059458182b1804201bc76f8e8d0562477c767495d989e0594581802100de1a84912923d016a1c4c41287b912ba3a1448091df1d7201ec91d495d989e059414f8b0300b600840ae86a10d3e037c06488ef12ba1ae462d5225989e39867308164989f45c462751df87b2489269fc41900220f640a38e2a989f059462781a723bd313e6278ebd02ca2c0c69f923d00de02d438988250e761c4441186f9189e10ac010927506ae49de0b7800300c949d65818e8c989f34fc0b28c4f23bf08ac7534c4f885600843508c4f0946477c0b24d3f9a7e49ce0d381a91d7934fe0379273016a34fc93a82931d4d49d60b28b031a7e3a0a939c49f02ca0a7c34f9271a35e30c269fc22b02c930c638a88130f5a1c4c412873b1d8a39c49108eb882cb45c40b2495b9a7e02d21c6c29122d505961c6802102ca2efc4808e6f0d421924320895a82cb05941c68ebb1cde008435086490c8212742eb926f12010e361c68c3124d7125424b8ede986312145df495b8bae49ba1c6c16500421a8434f838d177e49ac73c8e771cfe1ae40718c7b12b625740648357186149ae0d3806f071a2efc8b080b522c2008435086490c82175c935926f8b7635ca935c713104a1d8c010806f0d421bc41ab81c91d8231d21c6c16524d645840d3806f016a1c5c40387e900421a8432486410d3e175c1c691739cf2) (q (ReplayFast.packedGroup 6 0x39848b681791c5a039407988a38a0248bc70947bf8076054c03047b980421a840b38e431d9e45b40bc8e2b01ca03cc280922f1c211c7e8b681791c56039418491ce8de31c6415180210e3e1bc45818e8b1c72122403b87b901be43aa3dcc0211c7245b470f86a100ee05e40798e0902a600ec08c849f0bde3a3421fc43f0f6710ac280806308321d068c286f88e3312745df42dd80421a8471f8e8500ee0b72378cbbf0e3e0a8c01080c1093e1bc42f7824d052e1c6238fc0cd01aa3b2238cc073090a0a8c01080b50e2a204c3d681671c8a3984930916d23b238b2378c0210d4238dc16e8e668bdf00843508e431d120b768f48178849b06ac0d78e2f22da391a0b3c69f014f46bc03fc07324063b12010c07f0196034c06a8021014e496c74f807501460596157849d22a64562053d171004301fc0698021014e059c0b287b31d4105960b3802100fe034c06680d5014e059435086490c82093414f918905ba240475c85f9045a3afc2e685b31ae10b76010807f01a6033406a80a702ca093414f918902ce1a841ab8c7505ba1bc472742dd8042029c12686a10c72192432086a3044a08ac11685a91dc6173434e8c7118e6176c63c424d82ce008403f80d3019a035405381650d4209346f98901230234fa126c02102ce0d5c053869f0d4231ec63a86490c82175c639860b120639fa0b3c07f01a6059c053802124b601d474088f318b5059e010807f01a6033406a80a702ca19243208ec702ce2c0c14f8e8d231208b474885cd0b66451a0b3c07f019a029c7638021014e192432085ee82cb3a7c75d8edb1d921bc476a40a782ca12745df807f01a6032c92d80750d42008406a81671d2e0d5c47580c9055a39a48c08e9b0152029403783d9014e2f3c667815113d2052c27f805f01ca10640b791930f55029e0b2849d177e01fc06a80d302ce3a5c1ab80210d42032c92d807511d603241568e69014a029c037864d0c820c1c19a916b068a0b743ae416580fe035406680d300423a7c75d8ec906ae05941158eae82cb0a8c35086490c82498463985d3046e3aba03fc165049a028c126807f090a48622c1c17b03710b763f581b90e8205ec0b6424d849a160c16e807f092a3af403f8495091e05940108357048a1a9c3508ecf23020a046fe86e384c62bf2126c07f049a125476a461598362f9a2c1c07f02ca125475042dd80fe49ac03f82b1092a3a32158c4852499059e74f8e810552059a03fc16500fe028c34f807f055e09341d18b4905620a2416e91d5060e01bc73b832b0dce38b473080eb034a473a16ecb4905620a2434f807f055e0e8c183824d00de45ac3ae87eb0e3202d40d4926485632d24126807f055e477434f83a3060e0e7c1d28e8b00f223cc8af825d1cee097c0e1828b21d101fe15882dd049a49cc0378b4902ca01fc581917f016a1c4c41287b90e22208c38280210d42160c75d890123be3ae403d9181093618546f94583856200841ab86a118ed0ac603f8b031d0601fc5818e8505ba3a4c939806f169205948bf80b50e2e201c3f48713104a1ee439d805b004205742c188a305621c7c919458396060c8492242dd849a49cc0378b4902ca01fc581917f016a1c4c41287630e761a7c15682dd0b063aec24e86270b62171c8e88ebe8b070ab4126802100de1a841ab88ef02de05b400780e902f6093c12f826304c2494c7098dfb1cbe1b9c02880bd01310b761568b030d3e3a2c24e86270b62171c8e88e9084b701e405a871110461da44ad911d060e070c60d825b04be0ad203fc24d24e601bc03f9161016a1c5440987590e2620943b1873b0e22208c37c8b4900420b742c186e306ae39bc89289008dc7190432485d7004201bc350869f18ea31ec477816f02da31cc00780e902f6182c1278e1723b6097c13180531c02037404c458380fe45849398b4900de160c7378e85120201e42dd87be8b07008403f86410c92175c939806f22c202d438b88070fd21a8434f917300420594126807f05ba190432485d724e601bc8b080b50e2a204c3ac8583165e059c05d86410c92175c01086e30042093416e806f016a1c4c41287b90e22208c37c86a123b6431c76983d91a8d2cbe350869f1d262cbc2dd8c73070a35d22c1c021049a01fc16e86410c92175c939806f22c202d438988250f722d2406080c70936160c12e8c3104b1160e74982b10b76451a16ec6410c92175c3508e7724de3b6a03fd27300fe0b740b28e511692008403786a1016a1c4c412873b0ec6160c737835711de05bc0b6800f02f6093c12f826304c237ac8ff8e4c8b071c544098759093a1a7c30742dd82ca39445a4824d004201bc35386a10c9a19043518e771d7607240d383570b06447413085b71cbe3b6411a833507a2306c61f407f804201bc350869f18be127492792111d0a069c05a82dd0e26109c4128e870e761ee486392210c4601fc05d8d478882116425d4c5f9692093473b8e8b1d760a5c03c82a904ba09640d38c318386097c2c14b4982ca2d240518b49049a05948ee8e9e9693059474b81a700de2d24751829b016a1c4c41287b90042316c5818e810f660ac25a4c165049a3a7c24e86e702ca3a5c0d3806f010e02d438988250e76059474b81a7049a3a7c010806f249e3a045a48c3102de05b421380e501d205ec74c8e0b00a613ec096424d8912) (ReplayFast.packedGroup 6 0x9342dd8073004238ec069911d23a207147248e35046a38f238fc0790042031c12e81c3049a4472053c0a70dce1c7c03f80a70f7e01dc8b686db0d4205e407991c50552021c3958e671c0a38747038e7900e2054c24a91a68e5701fc05387bf00ee45b436d86a102f203cc8e282a9010e1cac40c88090f29206634f861c9013072403885b124aa1114248875d1c5e38543f5830902a6357a395ce090e56387a3dfc0211c86008492687b99c7217d408c47959c563844395c30902a62cda38fc02104991b6e8ce925a82cf0f642478073010e1a8403b817901e603948b680b50e221c4c38a8823104a204c37c86dd0e521d640b386db0dd7387470386eb245d1b6e350807702f203cc072916d0392005401d8e0308a70c248b541678d4201dc0bc80f322da38243df8e1e814f01fc06380c10d42029c0bc802f04ba1284079916d0042093424e81671cb216c42e38452894339448bf8e8088a72f9c76c8e8b1d9a3a7c038926682cf031c06086a100fe029c0bc802f04ba03cc072916d0042093424e87b9090a021c36d8071016a1c4441186f908a6059c71587bf1c21114e3dc8e2d0f7e384a0b3c48500fe021c010824d093a1ee40638166814f0084126849d0f7212140638e3b1c863914146816680ff008408c86a1014e01fc71f855d120201dc0bc9227006203cc707815308a601c414a85f91d72115c242849b0f723aec75e842b035a2062229c07f05ba0a74742407f814e1a9435084a100fe2c0c14f871f10121bc4251807b08a6115c90390ea8e1f46746f6461180420934350807702f203cc072916d1d263b7c60d8071092a1cac40387170e1e02d203fc641014e19242eb916109420084350869f049a01fc03d845700620f4c1ed914d1c82392c72391f1084e125c35c841b12fa1eb44098715016a03343dc91811bcd01fe32080a70c92175c8b084a100420464326869f0c9646b403f861122da1c7c19e8507053a1ecc03888eb0bf20e4c7678e2b0d721e52475c6a100ee05e4072916d0042093471992471cfe0c24132870f819a27a2308c6410c92175c010869f1c8a392c71b8e470de2038c35c85bb00f20a744bd80c880ff029c8d68021049a458425081190d42193432080d500fe01dc8b681790e3e0cf407280f3053a1ecc3088071016a1c5440987ad0e521c3c60d8501236d01fe06a91ad0042392c71b8e430b7601fa38fc6a111d51bc6010922889431bc425080c7018a029c581880922da1a840608179005e1c7c32486411cc9202601081191c8a392c8c491aa8943190405386490bae1bc406380210d3e192c25091891db6391473b8ed50b7645b435c8e2d0a0e1e562808d5a8943008412680a722c2031c06081190d421934320879522da05e419e802f01ca03cc12e84a1019a1ecc4f485f9233a37da3d9c6410c92175c74688090f651e5624280c70182008408c8e4b1c6e390c8d5807302c609746f381c3019a1e52250c4850042046436d8071016a1c544098729183617e47398e2b0942384260dce331c2e128473f46db890a031c06085ef1cce387c0398309016a470c36d4be78856035424280c7018201fc2f78e2b1c2201c401d815310311bc632080a70de245b41c380c50d4203040bc802f0c92031c732871e969306ac7198e2b0b6b17e470f44a1861216d21c3d16d0c9a190419e80c701821a840bc802f04ba369c07980e5006210ac06a84a3090a008412684a108aa11643088387248a01c4597c0b50e22208c92c49e9a33a3802308c021049a190432485d71b4e1a7c76f8e8d1cf238bc70a80710b76072418481530c2230aa1c3cda701aa0e1c40480711d6d20269078e92870f190432485d71b4e03543d98071070d1ece34f8e931cce387c35c830918551bc601081191c961bc458185f11c711bc60108e4b0d421924320869f0bae38dc2dd8e47101210fe0108e4b1c6e16ec32086490bae0a6c06a84a3090a1a7c12684a11c8e1ae44be8387816a1c4438a882310261f143d68d94814f008435082a30e321ee40538e3f1d7601dc0bc8023248600842ae8e3f0d4201dc0bc80f31c1e054c9138485093e3ae475e83d90f65029e34f82a30c4610fc38c87b900421a84320869f0c960304242849f049a029c7228e611d9a45b40bc80731c5a141c07285011a9631a41c386f0814f0084126849f090a030421f87190f720a8c35086410d3e192c05385ef1c863b3c038829322da05e4715850701ca14046a58c690de30e1413240a7814e2c0c010824d090a031406087190f720a8c35086f122da05e401780e501e61c7c2d88ec500fe1ebc14988071d1a387c704872b12071404917471f8c9a1904111822b066d1bc60538b030042093424287190f720a8c71c829302cd029e010824d093e121406087190f720a8c35080a71ce617bc7218ecf052e01c438f40a78042093424280c105461a840538179005e0974378829311e70a5c73346f18e321ee41518166814f008412684850e321ee4151869f1c6e0a5c053443f8e321ee415180210d421bc471f8ebb00ee05e401192430042157471f86a100ee05e40798e0f02a6489c08c8485093e3ae421f8ebc91d701dc0bc802324851bc634f82a30e321ee437886228f73008406680d51bf6467472246f18042093424f848501821bc414980710e320a8c35080b50e2a204c39487b91c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d43ee87e880ff1a9c03f80ad00f20aa412c825d039a0a1406c8025010e069c03782b10192127422b82a900421a7c6df90cb236646bc12d40ad815a01fc1c380a708ae121c070807f010e01bc0108dbf05ba432c0e48393015e20943ab8791049e485430a424f80b201d41ab81a700de008431c8649074a0e2c183814b005e006c072816f0e7e201c3b3824f04be098404e8dbb08ee08d41a585a7040d121e1ab807f0d4e0a0401086a121961b8c6d644578042371221ec579037510e638b80b4870f01fc1c343938d4e193432086a3066a0f4430a4387810e069c03780211b7e375c6e08dc501ae121c1ab81c9016a1c4c412873b0ec6093c12f826304c236b46dd8075009a456c06c8db1013203a40bd816887071a845eb8bcf08762f220b3c0211b6d01fe03f81638042372a03fc07f02bf190432485d700421a8434f8dbf1bc2432c3d48dda80ff00846db80211b9601bc0b3871900fe01e414e825904be058c138824502be00846e980211b7e375c6dd8dad052e010c22e80d1049b2dac042407f80fe059e939824d1c7d01fe03f87b91c8501fe03f816705bb1934320833d00421a846df8db51b96432c4ae41678c9a190419e8e851d12399c70f83091c3e1a84320864b0a0e3a342808521181501fe053807f02ce48a2124c2c30191059e01086a11b96374c6f083570bf2432c63a407f977e00846db8021015a01fc6ed40ad8042374a03fc485014e01fc8da80af104a1c4c3d587570fce02d429084850e32016401086a10d3e36fc6e58dd706ae0f6463d80ad0ac213fc90a8150815b154c05640af8ec600846df8dcb03920d5c2fa8254815b12a420c40a78042370203fc07f05260a44737407f91e63a12010c07f014e466c010807f09420aac34f83a30656474c05640a780fe10e4010c0a7004201fc051807f0d3e0abc93140218042029c03f80af014505964038720815f01fc8b682af23ed008605380ad014a02bc03f80210d3e38dc71d816500f2457c153825d04be0e7c1d181c315d105960108e43015a01fc34f86f11c720abc1d1830722de1d74311861f0fd612742d887b11d8a3912056c07f015a0594250839323510596056807b0d4205940bc803108ae031c1c14165815a029c03f80211c6e38ec1458167014502b603f80ad070e45c436d40ad80fe0b7434f82ab07460cac1cf8b03087a123403b91671da205ec25091a9233a06c40b2855d233602b401081191c163a046f78e9f0076054c124842b1431157671082891c3d123603f80211c720a2447b443d80fe0b7434f82ab073e016c350843d00ee459c0bc8ed101ca06c40648485091a02d403880730bdd123603f869f05560e8c18e83070e2a204c394848d149a050a246c07f0d3e0aac1d1831d00421232250d17100fd10f603f82dd08731a7c15583a3063a008471e42dd80fe193432082dd070e45b436d89ab19260edc19c438781a601fc01088f685bb01fc16e8287070e45b48fb438780fe1a7c143839f004238dc1458e951c750b7603f82dd24260e0e8b691f700fd0b7605380211c76390c71b82dd0922391a16ec0211c8601cc03f869f016a37a438a86f11c72204c157875922a1029e03f80210c9a190434f82a1073e0e8c1db8383067101fe01086a100fe029c71f855d00ee45b40bc86db005e00c407280f3070e3ae422b8455018e121424f849b08b20b7412e923d1d7a01c40d685b501690e1e01080a70aba38fc350807702f203cc707815300fe1b6c9138073087239bc58184a1070e1ba48d344398042029c2ae86e900fe029c74b80210aba38fc350807702f203cc70781530db6485c37c88230e220a2c03980b5070f124475e40a780fe0084053838700b62c0c2508393049a1a8403d843d087205e436d803101ca03cc22b8455090a126c22c85b5016a01c4036870e8b6b1c4438a882310261f1439485b51c5a228c76a45b5885612b221cc0211c7638648da8e4b01a6125c05a87110e2a208c40987c50f5a10e48fd83d307b6390421384190a02391a21ec02122da38ec8da8e4b01a6125c05a87110e2a208c40987c50f5a10e48fd803107a60f6c72084271d5510e60108e4b092e38ec069849b1c8a391c21e84388727127c37343878042093403f80a7010e059c350807b0c9a190434f864b072645b40bc833d0062115c1c3849b1c5a39dc76d8ed50a0e0c2435c850118250e4e04381670042392c71d8e3723e2125c069917d072647ec1ed8e41084e49048de843f801608421c9c0211c96125c8f88e370d42190432485d709361c7c722843f12a9059e010869f093e495c8fd803107b645347208e3b1c6e38e401f842701a6019437c88230eaa183a053c0a700fe008408c816716061bc48b686db1692369c37886a100ee05e407980e522da46b40108119072601cc05a871510261ca42da86110bf2491c9178e168c2338244818e8c8b6b16d471943939d1238ac7088ecf00e2054c280921a82cf008412680a722c201fc395807722da1b6c350817901ca03cc8d68393016a1c5440987290dd6029c03f91610e5645b41c986a100ee05e4072864d0c820cf436d91ad02ce18441aa825f22c50e4e32586410a0e19242eb80731da638ac76783930a022512308ce9b199e3884642807304c9059e395916d0db646b40b387b30c2201c45f7472ba35a00847258e431c6e) (ReplayFast.packedGroup 6 0x37be34385069bdb154c2b64deb86c607ec182431185a20dec1884de986c61ad2180c2df0601379e1b182fe9bc30fe42d64ddf8f0e440c0ba4ddb8f9e1e1a6ebc58d0069149e2a685269ba701bc0398ccf1b9f13146e5d1230fbd37266df82ee9b8b049427e4dc18b1a162c01a4dbf8c5a1a3a6ddc4d10a5936de32c86b49b6b23d41d54db1836603226d6c1270605369e15786209b2b1cac6bdc117030935d61b883aa9ae7386c3a24d7185a60d7a6afc1cd04ad352e16283d09a8f01bc03681829a7f1cc43474cd1893e1882667c4c50a51324e15383a2887f1ec48f7917b087e47e2642c07309261d6263dc07524b931ce027809a98d30d5c1c84c5fa49247d41ed90d08f57487c3d54c5b81aa03340698fb4987f0f642168c318836306e3a080649807300c78f81af1e49300e0d581ad1ed52fbe280878121be051a5f3c03f01a610c40324be181f2052a5e4c0f902e52efe05e80bb0c452d7e2d98612969f03fc0b94b4989ae14dc2964b3581e606240b94b3182e64574080852c8fcf09840e387e6960306640cb87ec95fb0ef40e04a199432456c0ca804b04f209dc0de88130cb615d2574c5730fd929be0cd86b4949b164c32a4a19878e0f2406f915b032a012c13b809b1026151432d890693d306740cd87ec9357151c35a497d85420b324bdc6810d852576038829316bd25561b582fc928b15e425b41438612039c1c691490285241e1e783c70d69240e598820e9203190c34e48f785be0bf21e1c3c30d6923ce33f88eb8d9a1b1a451c039085e1194031882b93d6020a413c2a305990ede1db839a904b097c166482380b2032214ac29523f1206e06384b89033151435a47ad838e09443d681e4902704b409a80f505f920461ea8418901b1ee4203480b865e0c9c32a480985a60d62372c14521ba1b92403c0d903711e8e06c87a284f709ec35a43bb87761ad2401c0330809200608e81e900691fa63f4839a8ffb0c1c13247fba1b2081a3fbc2b700c91fd632e865706a51fb62bd86b48fd70e741cd867f0fd30abc36147e78512487412847e3809a036413d87dd833602623e9c02f01f60bfc10347c98b4a101a3e2c3a507351f0e15b80688f830adc03047bf8e9e0eaa3dcc3df07ba19523dbc061166a1c1a3dac39b073a0abc3d9c6cd0cfe1b0a3d6c7510ec91ea639d856a8f4f0a2c3cac0cf008609ac3ca47a581c212e23d1c57509791e663438334894312840e0433b8dbe083a199c3330c8e0cea243c1af090d1e5e03991768f2b01b48e640af80da02ba126c06d04991e4e06a8e7c8f1b01cc8ef4781892247623bdc54921e51dae2448e708ecf01b48c3416980de05a2042c06d01090946038825082d701bc0b5416f80de05ba040c06d0101110e039844282db01bc0b6444180e61102041c06d010509560388254888f01cc223476390361e023a3c8270e8d1b8640986e08ebb204c3fe475190261d423acc82323491b6641186d88eab208c401475390461eda3a7c7a50f451d363d2878c8e971e943bd473f8f4a1d3239bc7a50e6d1cee3fb87f48e731fdc3f1472d8fee1f4a395c7f70e951ca640588008e43202c3fd471f90161f0a38cc80b0f691bb641586ec8e2f1e643f647158f321f22389c7eb0ea51c4640387e88dbb209436e470f904a1e9a386c8250e9d18d640886348ddb203431a40158dda0052372c6e500291b8637080148dbb1b7400a46d98db20052383c0eb23191bf603c90fc8de3195c87c46eb80a243c2227c07b089d028603a80a0813b01d404e45a98cb216a2180c65d06010c0e32e830288a301ec228445580f61152111c05b0445097603c825c84af01e412b46c98d3e1b22362c69f0d891b0e34f86c28d8f1a7c363452f8d4214ba298c6a10a6114ce35085328a5b1a84296415180b2054204dc0750135026603a8098813f01d404f414f80b2053a0a6c059029916be32c85ae8b5719642d545ad8cb216b227ec65b09f90bfe32e82fe860b197418242fd8cba0bf234ec6570d3905ce03b817282ef01dc0bb45358d4214d2374c05b21491b9e0108dda8dc700846eb46db8042373a31cc0211b7d18560108db48c2300846d8460f804236b22f7c0211bbd16d602c8b4e8b4f11dc25d455d8dfa204c3b682ba8ab7034c90b414b80b2052a2abc36904f912861e686b4891b1dac3b14487871609940a3855b0e5a0e0c1c8438b8ab2155c6688390870f15e40de43838fd61e5a1aac297034e0e2c8b5875910261e4a16ec7990f8105e68b8807e816b208c39c40af8516033c8b582630e1901fe057807f0042374c0108dcb00e6459c0c4817b233a45b40108dc51b6a2c046d68db1051a06ac020817901021c1c4128713016905e6010825f04c60d546e040b5816a12446ed40af80420b7403f916d00421934320833d1b9645b40ae8119233a01dc3508179005e241c0af83c9015d057e0108dc8815f185401086a51b7e374c6da8dc1061210ec2fc80af1bc21c6423f40af82be2f8203fc0211b6e00846e5838706ae0e0c03f8b0300420e4c05782271b9102be0108dc50d4e1a846dd827d015d0e4e01090ca870f01fc58180a6870701fc01082dd8456372203fc07f02cd0ac603c90bc80ff01fc0b1425b84c2458a0afc69f07060de4601407f80fe057a12cca6f1919093e0679164815f098457e40ad80f21a9c8c58258810f)) (q (ReplayFast.packedGroup 6 0x3f7a418c6230ba91ea635f87a91061438e1bd911f21970ea4863c74f1065430e89a82ee8fdf1fbc87f4869a06621a285ec36b217d21de4248389109d20fe43b883ea17314f435a50a58402380e70182fca067016c74dc5890ba51fbe3eb87ee9c7341fc690c0c5017212f2624c05b00b20e5419949cf822a44c24c1c6ff0f5e10ac20c800700c525fe145911c929746f41084935a2360eaa493c29904211fde25587f70f8d248e05e81c0921b0aac906490981d205f40b548fd8d021b1247cc52102dd237e0d280eb028d22d60d6859891270f8c32a462b852208520c7c18f0269117e6da8690886f198c333862b129623cc3d98371055e10dc22f8509191a23f447c8c4918c618646d88a8d13da04441d584e90f9e1e7a39cc5ff180118b662e85ff1921117e78f8bd8886f198c4498d9b129623cc3d9889312120dc4316862b0c3235dc45a8ad302c20d6c3c3878b0f9e1ce4294843711e61ecc157897f1306032431585091a7a117c69184b518f6435222fc45f09cd22d647987b3055e18644bf89831b61229e69186071689224e4a588f30f660abc3318667112630a446f88db0c3222d41cd4893912614fc2a08543121a29aa452c5ff1a41224e4a588f3072a18043d98663112602f424e8619093e2d0c2ff81b91a42025c86a489392961424479862d06e2180448487b3055e1b3434f862b139e229400c802d00ea229c4ac89350bfe249c24083e7080e196435a84e706da1f2c4498e1b1d352296366894b11e61ecc1578909139e14241ca8601114a29ac4918db11219248e2ff892294d717fc688490d929638e447983710cc6199c316862b155a044453584e91bb6243271cc5ff141929ae5358e38955b17fc5544a6b8c56091c27485ff02222aa2452c5790cbe435463d80d900b222940dc90c30a0d273e03d91f52492009c06484b518f6317a484c94b11e61ecc157860906e2199c316862b0c5214dc72c8e0b169214240ae8437093e0d6c3c387890f0a1f3c394879d139e18042fd85ff048a29ac1ca8579075624246548b1119460324273808f228529ae1cd88db15ee300471680c8939f199c4e78ccd1e3e30b24e7c94b1aea23ca4d3c49f07c611424a5c6cd0cc61994333865f1822251c4a58d59134e352436386c3073218640648d5d0a6e19943448601165617f42ff8d551a2a12d4047848307f2145a4d3c6630cca35643338c11139e0e644a589470d9a197c3618619134d273e32f88ea934f03246ae85ff1a2a12d46ae851d0c022cac0478c5f21a924364798371121a269c78f8c1917b214dc705815d06b5269e4798371197214dc705815d06b63122486c8f30f660abc1b889a712123324486861918920d6c0b08db11531269e47987b3055e3c7c61488df11b6186445ac1b70191220644088b5134e045455648b5821e045c50a4881939e29ac0888b92907f20fc42c8117109121de45a8877022a220245ac111021e22d27dac67d0d853ece2678fa58d0e1952792c6d521c53a06315862d1d013c7e34083951cdd3b8e26b85069dbf0d447664edd85c604841814edb86da025c1404ed986f60eaa76ac04f01413b4e79d842720853b4681e90450bf24132767c6771d9b1b4c34e4ec79d8e399a764c07500f208041414ec780ea01e416281f304fd3b060f983049d7f41647dc826320c53af603d8ebb80ea435275cc11122613ade1b182fc9d5709ac7d44ea385221d62750c1412015396e06080b700f601d472d46358c6a1cb42734e9f8a9211fa74dc16106b53a6629b88849d2f205c89a81749d2b0454749d22b05dd3a460fb827e9d1b0b4408782ee9d170e1485b4e8984ce09847d94e77902e44d41c448b99f4a098c819488580f601dc298487b8bb216a242ec4c509d1212e03d80770a7239da421c84310f6212c08b885c90f7044408788b89087210c43d8115110919ce33991129d0f1de439691309d0b131408a8e8189d239fe1778e7d8e961f5273cc07500f20a0273bc4d10a6539ce03a8079050539c626590b89cdf1b3c3634e698b821952730c3691cc130fe2478c3e9ccf260c30088a69ccb0b14140496992d217f44c14e6183e60a0a72fd109105d37a632e8de89cb712f423f45258a9a149272cc07b00ee135c29941db809e02720ecc1d903b6195272bc7f10ad93826704836d01351b660e286d89ca3124c1ec85bb0841393e29d8e0a83c707140f14e4d81b609cc04e4e4b8cd21af2724c2a1077a0e6a20bc0eb034a45d48fc82650dba1b7c20b82149c8f17846814e458bbe176c67f47b58f6a0702721cdb52159005616e80149837038406c8f96862b12242158c1b083d0c36186862d0629390629084409c7f1c140404e3d8da21ad20b4c1a501d605a271dd1fd09591f063e087089c731e741d54e3780aa00d271ac6cd0d8538ce2c78e2f8d0a1952716c2c906ca023c140448d85120ad4246898a84a30a240e3826104a1106e24b85b3083538ae16f836b05fd3896153839a9c4314242014e1fa2061e7a70ec1990d69386616d8e178ada1cec4184e1583e60bf2709c6d30d69384629f86b49c1f19843ec4e0b89ae14ba09ac0f302e504be09a801b025d102e04b82848803100400f840a9c13037404e4e07809e11cc1ed84029c0b190c2d44e038ca216b2700c54d0ad937f626884fc9bf70de41ae4df784020c0a6f9c3f909f9) (q (ReplayFast.packedGroup 6 0x143c2bb89430d6a40cc2c488c30d0a16a40fd83528787009c00b820b080613ec05780c5017201641e184af085612ec1e58fc4895f0f0c00b80270416100c27d80af00b23bf41e5c501128d0f0e00b8027041610142d28f4d0d36100c27d861109ee13c407780af018a030c05c80590a12141c25c86830d0e19fc25783530786189437783cb12e91bbe24a805b00b210ac7e28fd11f9a3f5c7fb81ad038a034c14585bb107a4472257c059004e005c105840309e2141c32384fb0a1210142d290f906050f2e02d8f010b763c52105cf4d00b2009c0118017041613ec203813105f60f2c2d4869b0a2e12bc32586410a0d12be7a6917304150f2e27d86492336263c34c8516841712bc10583cb0dde10b42bc8ff4879712bc10583cb0ddf15e478743cb9e9a1a6c05784af04160f2c28081ad092a016c11b86ef1e0a11dc2398fd11fae3fc403983d901d93c162bc8f968ddf11641e581ad046e15e47858fd6879701642bc8fc4841712bc0578059041614046908fc4841712bc05784951e9a016c02c86ef085a3c1434d8d211f8a3f440d683cb1f2e11cc7f883d9046e3f5c03980ed8516034c2168eef23f201748f780ed0842003c10582648797348422c8f0b22d50f0e1e583c29e17033401c805b1fa209348b64f05818a02e48b846ef818a02e48bb44af815e12547a6842b08523c4c78583f9095e15a486b44af9e1a45fc02c8efd035a116425780d71e0912be37784ae9e1b01b40398ee508e63c32785c42b015e016477e8501004e005c2038f0b12bf257c28489469e17009c00b840709ee3d3430880b90ad207041e68f0aa35f13dc35a51ad878a06340dc51ab838a083a8d4c24b214d467637a8690a33701648cbc64f0c86141a8b9d1730af6263a8b9d2350d32263a7a6cf4d22a7031405c8cbc9e9b3d3427d8f7f9e0e10ac7ee4f4d82be3dfc7ee8f5f085a3d348404f7f82be10ac4b28f071e9b009c00b8403131e15ec34b851a9e671bd42734ef9817206640dd4eef81a60a2c3ac921b0df2000c0304dd9818a030c01391fb22a601fa222c29108890be6011801705f2065c09544138a82100a126c28b038a09ac126808508261c2436f8210833f030c012825f04ae067c77582611ddd235633386e79c6244520cfc26304d63cca077c027002e196c32c8406815f03bc46a8027002e46748cd85710aee1b9c7b080af1efe10948cb8f72815f02bc11b8f56815f1b9c6ec8023002e45cc06280b909761a6c02d8f430dce37640618023002e00944c78f730d6a0be4095835302f60db40cf83071df2095c02280af1e99263e27d898ea337467407788d5004e005c3738f7b0846466c7b951a58046005c32e865b0261467621380ef233a23528d0c42b20e9467e9158174a33b00840138017085615ec84b919789f6465a84bc579212d466e27d84030af6263a8cbc98f0805463617c86b4a31708d481c40ef81de257a7f9c817226a44527f2c24709dd235678880ef1fe6348421580b900b601647e28fdd1fa207041dc83451fca0c2446a4ff39e2210ac7f95189804e005c8c3c5e7080d3fce2bc8ff2a303031405c84baa2ff016c780828b1e0b08dc782517d8d161bb440a5177897a3c3a077c56901dd45ce35a8de906ce04aa7ddc4251ee121a6439868f22821a4432f886d0bb2178443440ef9f76031405c84bd01dd45be2c485a8a2b3016c91a8f3c931f008c00b81310b7304b409cc65d217903be4c78f7a81db0a2c8ba859912fe1b748bd85bd0b7203b4077820f0dda04e440a868b10e53eee4c7915922de45cc8bb8427119e48d47dd47a78172016c8278c3103760f243d34fbb818a02e402d84bd209e08dc61881bb0f4f065483383a502f61e9c7dd5177884e45bc4679235131e031405c917722b208d48b95177897a40e2129c29704a545ce4c780c50172109c2169173097a42628b9d16f119e48d28b8c4bd1fe9175689a82f08ba3175432185d0a2df263c6908ff2a2db08d47e6516b846e3f5a8b0c039234d45664c780c50172456425e8fdca2b3263c467851b09f6451a8a8c427085a41da8a3cd212287109c83a47c9804e005c3e4513b801a10823e0c7c10105449637a90f69be7133c2a28df2a247198435d4e39812e120a4c7c8cf131e10a471c510986f244ea805c3d908813a5e74b86909e17196c1e286b49c731f34348483980da01cc41c8ef308e63d72645c835243531263798174919f233c618c0b9038125962148f62926310a4789491d80260014618491180b210a479346f18cea1bc2467c86f00b60164805869b0d26233c19c86530a0e244248bc42b08463c2a488c51300b2402c34d805b119e0ccc1b88c491c72142c49889171222386448e493188563d82467ce3912ca10ac498850b20161a6c02c88cf1d4224424b2c9310a16402c4a388db02821a6c02c8f1c9263402c6458027002e17ac203869b123224c44b283ed1eb5322e71c842b123104e609e813919151eae3d58082a017402c766c67b068e3b32805d00b1c7243f621584291efd402e46790fd00b20d4480550fd8282244433c8ede9e0704542774eff86e20cf2461c0591dfa016c78080c3004600941d2836506ce0ec412b81731e123c0c77f830906a9223e46190bd111d43c60a990089c7302e48788e38a1f302e4879c1c106ce06ea878c351038143a67b0900b02a6) (ReplayFast.packedGroup 6 0x57c6e391531ebe0eb4244805b1e76104c0da8f61131e06b4779890707263d42389c0b9037615242c143ad84f202bc0a987131de601b4391805b1e7602e40138017091210a44b280d10b4a1f2420284590f2a30c40dc85090a1e05ec7b08905129a020c0d686910e0a20843ac874f05160a5c1d6479584f202bc0a989650b4a1f2427b8279015e054c6e3815f0b06005c012857b1e4a37a4103458380b609e405781531e76371c0af805921f2160c35a471380b609e405781531e76371c0af80b900b21c4a391c05b04f202bc0a98f3b1b8e057c05c8059008201240238ef31eb63cd4389c8490fc61ad42bd81c10b070f041998f590612236a13cc0af00b209e478e80e722a63d7c24489650f2a06b4280883d1ea21c4c2c184590f4609e405780591e3a039c8a98f5f0912108c7ad8795035a140441e8f510e461c9c594921f12ca016c79d8dc702be030c05c88c30f923cd40e286dd07b23d742388473120e3bcc06888250109230e02c8f1d01ce02e4271811b02f606ec427c50910bd160e13c80af00b23c7407391531ebe12242118f5b0f2a06b4280883d1ea21c8c3938b2912ca371c0af80b9004e005c201840509c613dc2d289071e6a011c2c1811a8f471c8c3938b2904f2454c7af84231eb602bc02c8f1d01ce01b400088391de611643d1483d80b23c7402d8f3b0516035c645479584f23d82391c279015e016478e80e712fe3d82389c04704663cd22d3c5011ec109e606280b9085610b441e80cd04f2454484085a71f7109e641e80d3019a10ac213815f04f2418482f87951f6109e606280b9197a10ac8a1883d019a3edc42480af00b24024073805b208e3ab401d815f018602e41199035038a1c4c48382cd012e09e43f690ce8e2702e40138017080a02743d1859504be1c8c38981e49093009c00b8479118520f6057803b00c210b421580af0076031406180b900b6016401286fb243e20f48a8904b201a42042bc80e709721164236847720fa3ee41ec80851092097c12b9058907b1bec48b9153109e02bc21580592012039c594921f0076009c01180171806100c3d184e31f6e046c41e817b13d1300e011845908e63edc041817b02fa27a60b99020909f02bc21580592012039c02d90470df62ca437c803b004e005c83d807307b21b64424903520ae1f242d284e309ee101408d817b109e11fa4bfc1ad0a02051248bc42b084e41d42bc84270856348483a47a38172009c00b809b080605ec48b479581de031405c80170f4611dc70441e384d60714145879512fe0e9438487510dbe078c10782eb060e0d4a4c7c0b9002e06e40dd80990ae63c924bfc26b0101251e1dc839a926302e461889e90371245e271811a918713dc201484f8172005c13a8098909301c40e486dc907b01040be811a8827009c00b853f082520ee75187048f4f43ec17cc64f09f902be06280b905f212f4057420b8a361464076c545099e13f2057c0ed041602bc7ad84231ebd02be10580ed015e12862578f7508463df2057c0af00b203b410584a105f202e40e083b9180606ec0ca83c9074a016c34d8235092a103c275839322b21bbe2118f4089d73bdc2118ef4881f3d4c2118f54872701b414580cf033e459217cc0ed041602bc3778579072613ac20782f909411bbe076820b1eb6108c2bc8f5e8c23016c34185d289d7008c00b85710a7e150c09684a08993016479084231e4512be2148fba8943245c7874393818a016401380230c961904350861523f645342838501072624f2207c023002e197432d81311b5d0be617c87ec878709ac04242fb8b1243ea076c20b0856103c0768579228503b620783c300be10b42158427015e1254105805b00b21284809904f1fda42640d685010d360bec41d8235046e03b2250c579081f10ac21380210416451c25791a501720be477c84a087870f0c216842b084e02bc10580c5017218442079143097a140424a84c8895f34847f6440f815e082c213842b085a0f0c3088501092a031405c84c9097a3fb41058427085610b406280b9015e12541e186110a02132425e909910be466c01084af081d132642f81ad0ad21434284887310b21a4440b824709d6132426281450ac21c5c39744afa34a466c02d80590d06141c2e984f30d3612bc8ce88728c23031405c8059200e404c7e190150d3621cc25e86910a8215dc40b91350c2221240ba884e8c23389c010918c895f008c00b81310a2e2164179919b0d0613ac2608654878710ac213820b015e031405c8059095e0f0c42f85010c210f0e10584270856031405c80590786184625d90128787017c25783c30c221a6c2158427015e1254105805b035a140441d8235046e460482780eda072419c0e280ec8c2310ac10580c5017212ec8a144af8856109c10584af018a02e425d8fec895f0f0c21584270416460483a82fb0f4e462a207c69b0bda08d42d642fb8856109c105805b209e41d427f8023002e1424096813105f640e40e280af0856109c1058059202606b483a869b00b6413c24a8189032a08dc8138c5b20ce01bc076c0ed081e25fa1e1c42d0856109c10580c5017212ec84c420b815e031405c8027002e3d34105840309f60f0c257842b085a482c7fa44af804e005c20184fb0c2213dc20280ef018a02e402d80591dfa3c044988f130a023c3c2db84b91c42)))) (q (q (ReplayFast.packedGroup 6 0x5e02c819f0c2a09e40578159002e36cc8a9833b05ee3c8c48891af21ad005e02c8615018a02e40138017084e03bc0f184b905ee100c19d91ae83c7109c0f180ef00b2185439141e381721e520acc0af21f103be02c80ef1c4d02be2bc8059033e185417b80ef082602e42bd86b5015e3c941b681b8815f067c0f182f701de104c02c86151e4610a413c89110d3602bc11b8f1b00b63c6411a8f17038a15ec35a804701ae009c00b83cb1dce09ac454884502b2227c710850908b2101c1e18595082f1c243a881e4879702e400b87dc82b31994345881f0e6a05620f1c19f05ee016413c80af007610ac21690170d36016420980ef046a15ec7fd82372006034c02c805b1ffe185405c86b5078a06e4498817b03c63e7a17bc0590992109c2159012833f067c17b84270856105c84b81ad0795105e13c82f7084e10ac216819f22a6426434d80af02a6105a207c54509f90f2e2b480af05ee054c216842701ce1254280897f10be213c397850d10b21c5c43985830ac10bde0cf80af04f221bc17b8579015e041413c819f10de0bdc21a8059079618f431b85068797067c057827910de0bdc22785730af60414073843509fe0f2c6ec840e889f3dcc2118f7a881f12540d686ef094202e435a8237078a103c0dc893105160dac275835300da033c3fe44358796376428b865b0a7e13f426885790ab6108c7b98501086a24f421180c50172009c00b891f089e3dbc22e852109d63cac2dec18b0135156e062802700463dec7b88501127a10d448f844f1eee14842308f2f09d6062c0bb44358af61ad486883c512610bde1e582f70a310f2e34d915309410bde08280b905ee146c26784fd0a8e06ea17bcdd9018a02e432b869b0d32142c25084a30972466c30887a2833f0f2c13c82f70d36067c0579153046a10d40a99189082e054c41a803b01ce016c427840d0a02414481d86d90df2156c11b9068886b09e46ec82f722a60f2c34d85d9033e0f9c0138017086a1c6440e85bd1ef6140434a8509230d1a56348894c8b7b03bc34d8694879709e46ec82f70d3603bc1e585bd0d2b146c19d90f9235d16f60cf83e705ee17640578153086a1c6440e805b04f2454c7a0869b1ef6140434a8509128625342de868a8d2b15ec209819f07ce0bdc2ec80af02a610d438c881d00b609e407791531e821a6c05c8027002e100c37b86b50b7a0f1434581b9126e0dac08a88c6879709e46ec80ef22a60bdc34d85d9033e030c05c802510e621b4331868b102e207c41091350e761d3c1e584130af61ad41e281b91262214c1b6836b108a095c43b83af04c209ac7d74471898a139a1e5c56f10c90bde0cf8279015e21bc0a9847105ee016c8a98f410b6e25d217bc2f70af60cea17bc1530d2a0f2c27b8dd901de009c00b86b50f9210142c490330b521a1417b83c506a51f2607781530d2a13dc6ec86b50f92142487c47c981de054c34a84f71bb21ad41e584f10a32031405c802722a60f140dc8931031a435429791f48d2b37640778027002e101c20187c90f46162481986110d2a145a3e4c6990af6146a3d1c05b08e21bdc2db91531e811bde49681150222223a1e5c50f0a160f2c4674471a2a63df220bc86510d20e4e1c9881e849b1bdc35d419f84f2067c07780b9004e005c6ec81bb21f20cec12691af080509366ec80ef217d067e1268429085603bc13c80af082637642bd819f08e23bea0cfc0ef046a1a6c6ec84890172016c35a8237078a06e4498836d06d606347768eeb1de20d4c0cf8ee9008e071406b828b060e20dc20b4471931e06d4498424d815e09e4238824d0f4614242b48027002e1f2420288250bce257c20a8974904b10a42158f7921fa1174280891e8f9301f425190d48f4713dc0778dd90f4509361268027018a47ec057827908e213dc07787a3a1f21c8e35a833b879a30c2126c0af04f211c40688041085603bc07380c5004e143c12690fd0a022094228424d815e09e4238850f004e03148fd84f109ee0344020842b01de039c05c805b046a15ec19d8459217620941e282370a0206e47ab8f431e6e0db4135824d10890cee01380c523f603bc05c844f0a5e46b435a424d838a0a2c1e1824d0e1204f419d447181a2010403e842b01de039c0628027002e100c39191fb08e21e8c3e4869b0a2e13fc412c027018a47ec22c80b90af642ec1e281b902f6063485e808306a61c2418391c711be051c0d68f308f9303bc2158027018a01f439191fb002e100c23887a308b2034403684290912030c05c805b004a3d142bd90bb21fa0f140d681b902f60db404182570e0a3a8c7a747a38a361a6487c86b48e47009c00b8403094602e439190d50f2b15240dd4723804e005c23f84028e270c1c71246ef80b61bbc79e45a78cb23c922c1c691098a3cca1d6c4e10ca90e4e39d856e84f302bc13c805907263c74215915321e10e4e057827902a60eb42d38392875b3d6c21191531ebd0e4e3918279015e054c6e3815f0172454c7af8489075a3cd41c98c310372104c2bd8f61035a160c22c88390d6a05ec02d8f3b018600940cd836d1de6095c068808310763d222c1c57b0826371c0af80c50186009c00b802508063884278891f0d6a066c0c6836d1de614bc44f825708ba113c1338f4a8727009c00b83930e26100c27b858287270e9413c80af02a6) (q (ReplayFast.packedGroup 6 0x3522895c7232232224a5abc66b0cda2d5a510c54d0aa62882887c3ed08e144361d58e1f9c3e0bba87fd1350e65138601984e0a1f304142774e7f822a39fa878c2d11d09435e08a8f2aa16b42d434750d185521b3c36447ef81fa053a2b5c7ef0ad5433e09182050605432e34e86790a25027604e90bd809e068a852c4cb0a9643fa84bc5eb1dbd3c5e08a8f1697ff045442e4af18436174a571cae30c0e17fc57a4ae397fe18045784add95ba2b8a04ec1a301b2027283ec01d0066100a834c6211c5f19642c48e2e8a4b131429250679a7a180459248c78a92024c46343fd8a92007c04983fd1d110236070808ca0bf19843338663185541460a68332a09f16340f585aca077127c59d50398ba6173410f8622a067133c7785027816e0702809c07700ea068a803c1a301b20702744ce890901400e14e82569fff0f9401a4ffb87f23fde1ed84509fe719847494b21844e1a72453c8a70bfe18045904b8d9aee18045994b4b9b4618045a54b2396462e327f8c60115ed3f5e34282210b12179c2e744c1898218cc7eb4feda1961af27efccfb06f6432a7ebd12d09f93f462f4869c9f9b17a47674fc38cfa0cea7ddc5eb0de13ece08782f09f5f0f6c22a4b3b8d962cea7cfcd910bc234127bccd910c0a2d12764cec905e13dde2ec90fa9e3b052c2834a3d902e44d478e8a3d0c0a26ee57a8e8d137528f66108e8d14792c3e3028b0e9ee70dec16d4f6f821e29027abc6851eab164432a4f538096036c04c4f4f8b1a07ac2d4495f8d1e07744af4f4d8d0619525fec5ff17f93d2e29c84d100aa3d1602884fc9e870acc1d7408d8a9202327a0c11509d13cf602a84069e6f0b444079132965b04545de49bf95f22cb40a089be9e67036404c4f3182222762797c5011f313cae73f84ee9e4719ec1a383349baf0b4433886ec95ab16bc2d483fd1bad298656a860114c13c8634283389e3717f478d499f822a267a78eca5d0c0a2b225bdcb7b21593c6e3028a5c94b717f43008a5a9e3301f40c34f179cfe273a692c7d50e6e055268ec3490d392cee33a86c291270b4417643e187c2224a591c5ff0c022c8a56ec6010bfe2b7258fc49f01912c7658e8b3b0c0a180c58f4b3b9676181c68e4b8d968e181c6924b1d8bfe17f43008b1c95c72b8c3038b8c9e1b045c5de4f0b809a026a687c5ff0bfa343a782c2b304f92ef67408bbc94830dec5204f0187c6164a276d12b09d92ebe34185cc97172e2c5d7860317192e2e2ff85fd1715392e3058e4a8f7f1efc4194efb83ee09f25bdc2d116f53be66b986949deb17f44b34ef18d3e19fc32a4eed893612f2775c17505de0b445e9491d86ca24725ebc691102e44d40ba82ef05a22f5a774c95f0d1d3b9e4b290b69d9344dc3484ea38bc22e1a744d1f50936120a25fc56d097e1a2a6e2c54507f6371269fc7870cc234fa723c345066539161b289309c7b03cc0954e399a0a17f467f4905920a368a713c3731c853866365886e9c270dec7214e099a16367c2ee8d989bd700bc018825d018e47d26ecc15d1ae136ce018801f026136be3058d669b4317f46cc4d2386da025c45447d98cc21f62690c6571c79340626c803495632ac434747d9822a1f6267dc66d06f61af2653c3e323e9322e3668fb498d31b3c3614c318b0a198c8be4c0386f21e6c885880897df05d489b879a977b1a3c5d9c817226a091c4274b5f8c6613a257ec0e109792a5e0ee8a9596f61a42520c6f3222927a62f285891361230e2f588c285f7179417d48a9858a22a24d8c6770b99263e3058d029307182c6c2497b8c1634e24bac117022a26c24b2c60b176d257e2ea881692bb136c32a494d898a333c88684e69297045c08a899c92870ebc47a868c927b17f4653493782221f62414c6370d69030e41484ee804b0094061825c9263195c70941d79ae2075c1c4492d8b0a182c2fd492786f231b248fc55306f2386248ec2c50509245e3df87d49223179c2d449058bfa365a47ec055090523e67f990ac91b7080c2d648cf9fb23f8c35c8fde918f0ff424148c383ee16ba45cc1f70b5122a60fb8284914729042fe8a4a913f2a542fe8a96911f21a466648778bfa3552439c0bb04ba00bc0b9486f8cea1b1a436c85f15a521a62fe8cc290cb0b1c142485f8bfa2b2a42cc5fd1a6d214e5db860b1785213e89584e890932ecc2fe8bbc908b2ec441ec5fd17751fde06a87f6900307e4400483b834e25723e9c0f10fa520e606a8982906f3a2445c431581aa0c5241ac1ad17dd20961498c688ffb125c5af41438356050a3eec0df15f90f0e02183c2895f10b425747c9835223e23dac65b1f65176e2ed8e468f470a84921479581a2228a3c6c48f0f191d9e2a48e388e470dec88f4719869637aa37ec0cd0ecd185636786148def0da476446f58d96443a377d24908a213441ed84fc8db316ec2b0469580de01c46b8462b817602f412b803308a1187e37a90ae8c3b17ac1a886f08c2b0e5447e461187721ed22c1c49f055218822b0c91d1295156e0e4862a89d7014409944c9894236443018d22894317fc2fe8d1e889f19bc332866b1b4110d66808e4519f5104e0e28297041d0f2e268852e867719543dc82f78b2200d213cc1d30df9078e06c91ea833f0e7c4bd839a82b30da485240ef8396088a062c61d018e187a057c1bb1e4a06e2013c5bb124d) (ReplayFast.packedGroup 6 0x429c1d482451e0926ae32d836d13554c160828e969007007440150cd81a6433268ec67b1a394b8606992e0a6071a6c91a42b5856a43321bbc66b06ee1afa980d1fb07b601fa97fc38505b20d6297ec0f301ee14ba97dc54709f9332e1a088f6988b1a0c57892cd00692fb66658c45070a2fb236cc4970db1431e06680649db31b1c06249278552097220bc6cf24b21b1a1e1d0c71db1051665a89271ac5010e021826b082e0f0a075c0eb02894be60ec8256a5ef10ac7fa4ff98a023fe2976c46d25d9439e28e8176856b439c15a52f5893612ea979d16702cd4bc601c8062a5df17f468252ed89363fda972c01b25c94bae16c835aa5d32b940ba8b049f4301c40378fa0a5cf168c968448d838e098424652e580621012971c03300620ba43dc52e185120aea96fc46d09754b762c485e50b514b6e07c814ca5b3003496bc0132239184e30086129223162448852d58a6e14ba969c0f1029d430e08a90c2a1ef14e4705461f8c3e43da4afc95f0b5d4b4602a820692030d3c0fd92d105fa1ab448085a8a5a319442d452cf822213ba966c58f0ba54b2e0938e2aa05f1974817455f8abe10e2962c36325894b261b181fb25894b1e19f912ea58b0cfc47b52c381ae122c8b252c180aa48aa892d1252251397e3368e5f223d472603b80e123914afe0dd81b90a82241a537c19d14dd4af60c58173004631ea95dc0d7095948de0b5923700c54ae624783d908310f061e083b50d694ade954879c879714e41e552b58d9e4ace1b3865b13553a1e74381748f9b0dc436347ad81a601922f9c7cd215d09a62f982690b2e1eb2958c66b1cbe0b6a957c2d31fe54ab610685bea5571a2428c52a98f0a4a82953c6890a294a9608b9114a5470b4493252a185a60d6a94fc15d24094a7629e8930a537109c84c52998f0a0d628a0c7cd22814a5e08b84eea52b19443218338a5270b4c37652918b763cea947c09b05094a3617c85aca5170aa4944c1d904b922a61b288a89073122441c4825834e20928dcc0972371433e1b590ce8787033c1e1486f8d9621ba943c5371c1546c629e91b0a3c703c40a64e1d86ce3872728c5bb1ca2478c1095285885e00fc0314e7f939e0b4c73f50f580a643d4096486f8cea1b0c157886ea50707dc8b74e1586d23852940c67d0c361b1293fc11702e949f61b486b4a4f7014c201527985c60bfa899c665226549de3f488eaa4eb0abc1cd5271a27e49be8828174a4db06dc92c526b9b6a1a32934c6cd0d3e1ad2933c2d324cb043c7495261889614b292fc6cd0d3e384292ec4c50222496e2749111227d49661cb80c89c3f387c90a52559b4617fc69342c1850a0a0c160825ca4a7153488f524f80ea01ec240453380ee01ec299524d82920ce2923c6450c8e040a922c3f921f549062c583f721f548f62d785a90b16100a91dc6510c860cda91bd1930df5172e2e58654a4671a142e951eb87fe47aa90ec58d03de16a28b5c0bb038104c60298130a18b0b9c8a55055a43a335a6adc4d907c9113e2278d5aa0a70814862502f85be38ca307c4cf22d5029e22b80a70c1d40b61fb84d309f92576341895c9f5748340e04eaba0a63aac8164837906e41547d5826b205d48ae03d922a95d70dec1bc8aeaa4630de41ad522f86e62d8a916c6450ba546c60b891b09c53015487d40a7a2be38a413180a6a4570f6c01a522988aa162c1ed85aca44f039c0a25225854e09728fdd1fb00fd488627e85090c8a194c26a90ab03961bce0a6833885db1bcc176451f8f0a203c28f835a972f0a4c5cb50c586d643125cbc357172d0c463368310a43b326c1b98c36a42b0de41d54fa585be3e928dbc4df0a7a46dc297845102e2436a862d0c523fe485290ccd070bfe33728f4c68523e219528e9d1d323d1485e14f85cea42b047417f4bc786f22f1a908c339241f03f432a520d81760e7a84ed0fd2139481e2d486510b1616341819203823a00d28ffc2e105c600d28f5c36b07ee47aa8f8c2e523e1189e05d80bd0c4d47de26b91b6a3e30b9c01a50b58cc242d2126c661049947ae09391dea3d3312c1c28bf2a3cb129c2b751df9dba0c0c1708034a3bb049c18244db8d0e136c1738654979b025c74f4a2386f20dec5e647b782a61eda510ca21145615645114a339466152c51451db85d219528eccc3b070a2f8a8e9c37b06f22f6a8e7cd0b094e34a28e6c763105d471633d91bca387150c69051bf81ea03dc32a51bd85ce0cd28dcc549090146de29e852ca36b0b4c1688bd0a36739dc3cd51b189be14ba6adc6631ab546be5a9838516c946b60fb8282a34b1374228517f805245fa8cec6830b9d466e33086651ac5463633086671869453624f914ca31717746ce45038cd6140a8c4d05f0d15461e36a8de8a307456417e518186f60ea28bfc0190262404a8bec229067145de86386bca2e71efc67d44b5896a12cc0644b9781d22e5a77fc6830caa0bde2c782f695e3164457845038fae42c426585590a061afc09b8efea2e30fcc27e516d8cd60504391837786ee140a8b5c683067545660f481f90069454e26c858f1e99364e26c8e32998318046604b3f967e18046c94b458c0a17f45a251518ea61c125a3c6050bfa2d1a79bc6671e6d453603d91829307260c6c5514785a2045417751379c2e1afa7e6c3511f993de67bc86010bfa2cf2896c54d0aa6))) (q (ReplayFast.packedGroup 6 0x4cc60b7848f265b147496bd1f51f29437e31080a88f933e543e4835725151ef68fa84510a7614ba3adc0a901f23e140d3806f0522106c7c4878d087212143ad802f0c4216c4222928a8f1b008c01480cb268e032424e8f96815303e47c281a701ca008c014802f1f3a437c065934701923e5c24d8f991f2a1ae429080a90f7a1e3494540a9a68e3e5c7cc849b1f2a148405491a30e2205ac2b2817b0ad2438286fd0df1f3947ce96b8420a1bf106c7c485bb01f23e140d3841b1f120a44017825d1f164cc43aa441b8f76106a2e5c4971dca1ff4215822d23e616cc7cd441b9bc6379407e80fb005e088c2e48f9d01f23e1414890df1dca172c017934701a63e5c7c6849b045a3e547cc8f9b0a42106c945c25d1f15172e2e58ee4a1bf3b9401480230192032c07e80fb005e088c07c8f850522172e6f18de50b923e7424b85b100de054434186550b863e6c2168c4323e50a4614885cb1f3a0a3c99d490da1be051a2e5c291050e039401785cb093a127c7cb8f991f2a24341118307225e4a2c7c1850122ae437e86f92b8a51700bc1488287121a088c6f28de301fa0cc41958f9125164d2a486c5cb0c3216c424f8f951f320a4414380e5005e09747c582931f220e8c4868307106a3e0a2e5c291050e008c014802f019209747c58621265a4caa2e4c5c90b950a467c482911f160a1c9a8c02f04b94d3e0d78c43063e3e429a6c1ad1f31085614c85010b7608529a5c2931f151dae2d8876aa3770a8c8dd425b80e2096a9a4c71509554d1e06a8ee4a68b108c408534384e23e2a9a0c0d31dc90aee14782baa67f14fc27e533d8a02107a99dd3371f194ce67348f9aa66f08ac7c7533581aa48e2999c0df1045237e11b8f8e842b08548a488dea66312647cc532f9f060cac7c8532d9dca171c7cd80cb007a10b4032870101be1dbc7c6880585122012907c0fb241d1f160a58f82856b0a2413087c505694c7e27f8501263d4c8e0d681a926451d768c2875d0dd216c42e3841f085a3e6a1dbc3b71f1d4cae7c782271f0d4ca6038829323f14c9e2458f989c6f1ee471b53259f1e0c847c153239f062f847c2532198363b94897803d22f14c7e0a78f82a57712547cc517981aa0192258c0d7096144be2158ee4900b098415c47bb86423e3a20dc3d90f1a1eec8f7841b0ee310b4772475d863a3e3a3aac07122f1185e772861381ae0a6421586d88bc70a3c06b8617057216cc24485e3100a184a2f1c28f01ae185c15c85b308521d7430285e28c2f16cc214828f01ae12243b687690ee247bc3aa8715083e185c25885531f311ff67c6828f01ae10ac36c8f890ffa41561138f8e8ffb3e3482a8f9b08560a3c24480d71f0e00f403286f90e061d5438a87fd0bfe4aea82ac28f01ae10ac36c8f891cd308bc7c74c438296310607c8bed9f0a06a47cc4beb9bbe4a822e2c5c51cd12c4e17e912f00a204b2584cbed191e0dcc6154afb984a33141b98c8895f32be45f5838518852be61bd837917a52bb65f6837b06f22f52575cadf15da2bec1c28b1295bf2bac57c837316112966077824294ab474c82a4a1f97d20e1462049b799562a6c08b8b7e936725d450f4997932e26cc52c811514a926ce087811115bd265e4db8997022e26ca204c04f0cb2196c204413380a604ca204c3db08113cc62bc851a955f004420c4a7593522abc08a8a6c92eb25d47988a749b9713146e5852297a30de41bd8bd08287054c0a14bc786f62f1a604cc0918ce0dcc6564cb798de304c1b98cb6a63b10ac2118f74a507007401984069ef710b47bd5013899e3d324bcc1272025215e4b488571ccd246e110824090af246c42b85d90bbe4a0c4bc501386d6151c80951ad83f62442885c4c5022213a280fd0ad2216429a730c07500f239827e5c54507f2493a7a3c1dd12211c8e2a1926887870f0c3914f3f80f601d423f4e1f80ea01e435682829227099c1318fca921f058480f48a98c8e19442e6485790ae01d403c8e611ccd215e4548857132523960a98fd890af399442b48b185a6387a42bc0b703821434287842d10ae2394458890f1cfe244a05fc0bf07353ce605b81b891533ce445485d91e7e3b344c94f3f92d222a42ec8993017e02dc03a80791a3a1ab48d682cc915325a42ec88a90b1222e47334973817e02dc16648a9816e02fc4548f391cca0b32454c969018202fc03a80790bb222a445c81f70c860a0c31086ad07361b144b989789e7325a479c8e6692e716dc4b94f3980ea01e47484973817e030431280bf0056088c03d8f3f00f23ce47a385b312e53ce679c85f91e8d20c61158830a6371a1498d4e6580ea01e473383651cc9352e1b28d4aa637088498cc5d30ca20cd24c3ce1b254125b64c385fd12d94c5e019803105d10be62a283f905f237827aac69f0cfa3d52925c283050a0096012924aa62b137429648db87fe236a989c28301b6026a988c58d03de37828bbc37922ee4852084c2d702120bba4edcddd08563b5a4ccc9c113b6045c4cc530f8cae196c28b530d82f61eaa718c6671c62224a033c0670e831d0495c530b838a4c261458210a50b377411a8dc6881311cc20447ab81a24ae422e87aaa4d703549424a39839a4b02519c45d0fed2846333926a93972ad408a8a729347272c4d18117142128865108a3314714c1e342833c9e0b0d446a543a986e6) (q (ReplayFast.packedGroup 6 0x305c381838c857b3e6c2d884851dca10cc08093410bc63e7424f8f951d8a1ec48f7876f0f8e12c42b481c1074a4b8415e8f8b04be09e220dd34f035a3e0a080c1011f190ede1db8f2509790e3621591788203106c1c685b71dca111402c805b1f0604047c4842d1f1e08c47c381c5007a019437c91852332084405987c8888b0e342228f9d1dca0a640808497085a1582222c8571dca02a41518f9701924d1c24f8f951d8a1ec48bd8c3f007a3e1c1128f89088a4d0a15dcf8905164d1c24280270c2e3e7424f8f951f3201cc1ec912f057616643ac91f922f61be48f78419263e0c1c2238ee48577009c0d68f8305763b9495c87b1182e45ec3818583088d096e7cc9347090a072c0e98f871f160a2412d93230b9706b40d7932e8b070c1c0a5448d8b0601cc7ca443f81c2127465e441b91be3e6a1dbc4bb0a8212f215dc027052313fc0a64101a6823e349a38f971f1e0f248f040a981c646ea013d2bb1f320aec7c4802726824cea013c0271f0a0edc20d8307005e0aec7c482ab0446378c6f2810101fe172421f8f8b00e23e742d880a91f0606b414880230e36172c60b8f970f0247247ca443f9c4a324c3678fb488370aec7c483b7055602a47c181ad0a020a44072841b04ca01c45818f8a88374d043c688351f1a10fc7ce43b785763e240118029076e106c065934726823e5c7c691bb053e3e7441a843f8b6608b47cd441b9f2203940548f83076e455c8e382bb1f1206b4280829104ca4ca47c582a50db10ede15d8f8901523e0c0d6850105220c1c99b8f8d1f1e4d0411383b71dca3e1c01e80650e06123491c8c170b6244ea1dbc22f0ee23e6a15dc43f1f1a1c5c7ce85bb083602a47c182bb076e20d220dc0a91f06039414e82a11f163e44184841b22ad1c5e21f8f8d01523e0c0d6850105220394151878d0db209941dbc307076d1b6601780712515156e2dd8214887f4d0415dc0a91f0606b42808291005e08542dd8f9d057601c44938f8a857702a47c18291035a3e3c28080e504ca0c1c2ad4215887e4b64210402781523e0c148806f034a1d547c480271f1a08549a085b11f32140424a871b182e47ca013c0271f3a008c01482a30f1a490c0138f9d01523e0c0d2806f0522121424f849d0e363e547cc8f97182e0aea10ac0271f3a02a47c181a500de0a447c6934125761c6c60b8215093e12747ca8f991f2e0aee1ec8501225e106210ac0a91f06009c7ce8f8d042a3e642808029004603249a081a5052201bc95d871b0e2e00c431386b70ace147429092d6842b4d040138f9d0eaa3e240548f83034a0a440728031018e0abc1548f911f160c241ab82bb26621d6a013c7551f1202a47c181a5052216ec24b8027042a3e349a0895b06121b647c84215804e1d547c480a91f060a741508f8b1f22072418482151f31009e3aa8f890b7602a47c18adf004e4d0441a8f8d076f0c241db8f90804f125c3aa8f890b7602a47c181a500de0a442cc871b22f6305c4ad80271dca004c00284210282469a4adc49701523e0c0d2829100de1d547c485bb12b52b7e24b87551f1216ec0548f83034a01bc148830712b620d60548f8301ca008c01480cb268e03247cb849b1f3220d47ca475581523e0c0728023005200bc3aa8adf01964d1c9a08f971f1a0a7c87591bb0446126c7ce8f99060e08b47ca8f9b0b6620d256fd2bb01523e0c0d2806f05222b7c7ce8f8f045e3e6c77285b323a12b7e03780a91f0606941488755257610e486e80e5005e0ab411183071153455c7cc47c9a67a3e623aac75526711d6e0548f8300de069407282911e5e09923aac15d0152008c01485d90eaa0ab43ad84850912306c064475b815205742ec8755055a1e342d880a91f060694037829123a23b923aad2471152173432781028db30a841538f8d1f164d043aa455b86123e441578946891b0a443748f8b00e248e2223c44700c9114e3d68447800a083a20dd1490ab50e3699b8f8885771cf436f845284ab0c2410740a9815209547ce82ad1f120aec1548f8b03920a4405d82a31f1a08442db8f9b055e3e441c68f8f060e03e47c283572682054411a8f8704fe09842468adf074a23cc0e042bb815209547ce80f91f0a0abc7c882a91f160d5c1518f8d26823104063806f0522039401887570dbe464c99891f884ab09543ab80a905763e3414f8f89053a3e2c0e4802684ab03e47c280a905763e341508f91053a3e2c1ab829f1f12072462080c70522039401891c1232609540b785f926590aee20d8f8901f23e1405482ab1f220a947c59341188202ec037829101ca125c2cc883b0ede05ec15d83a503710aee9a082ba88374d047cc8499188203e47c2806f052247e48f7859922f616ec013895b00260c1c21084ff02a102a62238f9d0052008c05480c908363e2414880cb183644bc36c8ee4888f00a401180a90192032c20d8f8901f23e1407e8291006200bc7cc81a90f7a3e54248825d1f161d542d886208153106c7c480a926a23e2c24280f91f0a01bc148875b1f3a127c7cc8f95035214841ec871b05ba17d4223475b890a03e47c282911f3216ec0d48754815302a47c893471f2e3b940698f8d077a4782054c0f91f0a039401780a90eb6468c86f849f0f923e6286fc75b234602a43c680f91f0a106c7c4802f21be16c494581a70522039401883570eaa) (ReplayFast.packedGroup 6 0x11166e085aa886b35bc6d78d68883b0dcc508441b9126446467d441386d247fc181440f87f6103a19fc69102aa1cd440f43238b1e173215dc2bb0cc235fa18ed2c524190c661b48df686130da40f98cca85bb0d8c16f92c5067e30bc1e842bd890611fc1ed91f4857710dc6b242b98062007c09542b5856a044408a8a70856b2acc0878b98854b044408a8a6880b701ec02d82ad163d0a4624d846f2491096e46b89d284ab2b5c0878bc084a740247ee81531ebd08562a58d62842735948968d7e841f4b6c28c867b066d07fe08b913d09dd074e1b482e3023a37da0e5c65d24f9072634f81a1a4260e7a080c36b1b5903d61f3912481730b448619132816707fc0948302815700d485583f325f501a606e809880cb1944321833480c31acc75b830501ea012c0d0809b0a8a04b202cc1f71221009e24581af0eb1004e15780c8801b11cc7d7400b8916034422e852102d61d0c8d182dd0e161104003808280130d8c9634005886a176c6844003809e48aa000c0010006037c7c6828d1f220a247c5828f1f3a0a2c7c480b300263e0c77280050df23cbc3ae40058006037c7c6800105163e24990932a8003000c0009327183500060008f890012000c05d8f8f063a251a000c0091f1e0ee477280011f0e071400180cb0176002400286f92332083c183800b00ca3e3415a8e251f15002e0008f87038a001437c9199041e3e3c0048003019601643ac83b9001500160068001800602e477280271836018437c80b11f2600048bd800500e201cc7c58a391f29001600180131f06032c45a8f988003000c0098f830002306c03086f9000a083c02c81410429001677280050719018600480131f063e3c1dc800301964664005934d0eb1002e038800b1f161c4c10740018006032c0328f8d01560e942ae800301963b9403081c9000201a2055c00900263e0c055934d00d301947c680131f06000c0658ee50eb247e48d38eef0df21b7c0028069082a0842055c0131f06000c0658ee500e202ac7c58713166d019606f80028013000c148800301963b940098f831f2206ac00491f90dbe1d6437c80651f120c241298453042601741c6406580263e0c7c881ab0006032c00487590df23e3c113800d854a3e1a004cf9100263e0c00180b9004e01c4039800b1f163e540048f87039a4b047c9800d0df2466412a90551f1100360018ee50162306a004c0131f063e4400180091f120c2420991990df24c82004c0030012306c77280711f16003400080cb0dd23e3c1178f9b0866019437c91850ed500267c881011f12072c12d8f93004e01c47c581d300e63e5400180b925823e1c004830700263e0c15286f90e4a22a2152d3210005096e001825b0523037c7c6425b839601cc7ca80711f16000c60d800301963b94217825b0e021c0c3b78715095a0ae422c825f0c55096e0588ee48397004c7c181ab0006032c77287590df2084c0e580b11f25084e60d80028397004c7c181ab0006032c3ac86f9017202dc0138de51bc63e3c18c832303964c847c341cb839638da080c30700263e0c7c881ab0006032c7728c1b01be3e3421582a50002002c48187ac8027000c06f8f8d05223e24145810109fe096c37c91852332084c15e82bb0422004c20e42bd820213fc12d86f9230a084c7c682911f120a2c8cc80271f2e122420c80130b06083a109c25b0df20a447c4810109fe3b942158f970576084c7cc425b804e052c7c682911f12040427f83071f320a2c7728003092a306c897838d08a6001c627875e842b000c0658ee5042a0aec7cb842b04b50a4601387bb0295096e64a80010719084e24a918500063b9420f842b1835072612d8f988203009c0a640b1807e10bc8bc4003804e000c05881c88007009c00183070f8a4d341484059860e009c09e87c480070a4402c8f971dca04049a080031f120a2c15d843f1f3a15842138f9304260af47288f9509364b7a15ec02709fe04fc15e421380063e2402c8f9705763b94080828b0426466437c875f182e0a449a0802700c2001c21084ff029a4d347c14291804e07260e4829108350aee2dd82ba88374aec02c8f970202000c7c4828b2682156c15d41c980b23e5c0e482bb887e3e720e4c10100063e247c1828b2682125c797855a80b304040018f8905163b949a08613057610ac2448f9d0ac216c40e48f8b00f20aa406480591f064d3424682a58eb247e491c8c950df21b7c00280690282083a0e4c0031f123b9408086131f3a0aec1528f91055e07249a68f83104601dc5f641c980063e240e4807109123b94215810105164d04013875923f2325437c86df09fe01a4107814105790a960018f89039201c42448ee5085604041459341004e0a948fc8c950dbe13fc1078309057b05347c142a589123b94215810100063e24145802703563e0c152820f0ebe466437c87ad000e053427f8c4e854b06ac7c183071885000e08082b31dca000c1568f9d054a1ff47cb42a580060a947c582ad1f3a04049a08ee51cd23e6c82a8f870fce20142fc876d1f2a0adc9768be71f25000e02d80031f2e472c7ca8f9900063e5c0808027087e3e7415e828f268232143b4828f2402478215ec5cb035a1f1212dc41b1f1d000e02d81011dca39a47cd88570866032415e85e31f3a096c24f82231f323e5418385cb264a140448692b90006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26861f383e9139212d4403848286b70d6c5b889c316d219fc363910b06e2245a1adc569134219fc363837106b62ea492e89d693432eac92e89d886b70d6c15d8db50d1d0d6e42e81610f961cb470d881f1b7e0d6a152c36d06d229c41b4850d06da142418582a5156e2a1c55a89c5056a26824e2c437233d0a962b489c5158e269454482bb054a467a4e2c9c51c8e2a3a4e2c99d130e26ba4ced13d10b9261e5de811513591f66284850d06160db41b483650fb2261c5488a9b14ca2cb44ce49878a121ab44e289871e1a32944f88cad1876043c33f86c705a605840ba83711ca927162848b7517022dcc5b289c5098a19fc363816122160dc43e587db1c3614a41ae85f51775261e284850d0d5a32ec65589af19ae312c42e867f0d8e05843e58371130d1f661b2836906da1f644e58b7516e62dfc4e289e58222383a4e5c7d9139632ec6558c4b24ba27ea4e5c7d90cc2272c4f989f113ca2a4e262811724b5272e087919f177a30ea3ecca9315222a6c53287d9133926be4d789cb0222043c5cd49af943a26bc08b89d696a30dec1bc8b50950b48bc5b84a83821e26ca12ac255149d29de1b992ea94e72d3c883817293830fb40ff49b78d12146a3fecd3f1c9d0c2e18584d706da1acc7058bc91bdd111e2fe8c9086170d943568f4d1dca0db41b4836506161ff44db89c106e60de45418c09022e2ef42238bfb03fe0f9c1f688c315f127061b2836906da3b9418589b70ffa135c35983ab0f3a1e1473492a0936f1ff41b2836906da3b94185839d14e62d8c1bc81bd14c62d54286812f06a626dc4e04a738ffa0d941b4836d1dca0c2c1b98e430ffa0d941b4836d1dca0c2c1b9839d025e3d5c28689d714e629dc5cd47fd86ca0da41b687fd150a3e145bf4a8586d20d943fe8b5317020db4772830b0cda1acc34788171c161e1494f4a7786a626de0888fd88ffb0d941b4836d1dca0c2c26b86b30ffa0d941b4836d1dca0c2c7ab850d19ae474c4db48d7a4de235a4dbc3651dca0db41b489b717e60b4c3598e0b02ba445c97547fd8ffa29dc7868be28ffb199c347919f102e1ff43c28e6924090c2e3598afb061631345e2866d16ca2a1416889e524ca312c7c2c50d03790c2e18581bc97b71de439a873b02b610cc2b7430b873a14341a9830b16a22f2c5ed8e4793362ef2185c30b16e2384c5b7430b825e0b444cd8fbf1fb20c2c1bd8e471935266e7c28a87022a266a7c2c117021e279a6d0cda11b493e0e61185fd18593dce51f85fd14913d5e1b6836503793d3633f85e29e5f08b4581827e9e0b2c0c11e4efb852e0a4c81e4eef90e609fa772c36506da3b1628481bc934f269c2964e938cfe2bec7714e7795962ec469b8f0d1b2d2bee5e48e0a95f32be457d4e6982ba14ba728c4d721ee19fc5e485069c9f0de4950463f8c8e18fc32686532511173e32886470c9a194c0ec8b03124e173a723ce9316e139061c282da9c4b0e1488f4e1787fe13221c7c1af071d201633488049bef10a498e4de58cb6404a6f1c44d262936ee1b28f04988300bc6204daf8c9e48b26d6c48f201535ce071876c9adf12249a243238d060c8a059c369016535a62a29170814f46440534d298a6e49820e8c1d125cd340606692f099eb00e48634ced8d064b32227c689089d1c6e366871a99c714e46dd455d832a157265ec06d1f4124062f5890099431a7c32086490ba60312307c65b0c1d325629f9220990b1a7c7e14c4f86d6481a621c2e724210b061b282c09883006c8db4397872e43423e9c01b0fa530fe32e8fa4889f19842274c3785ca3d5a617cce319ea154c6764a5994b2090260dc0d918e516f606c85bc97db014489340eb834a03aa1dfc04f07b611cc202438f85360e3a1d9c3b3077e1ad25f3c125023e0bda5f2d21511ea44a25cac37314d12cde0ae8e4e8ec71d8c1874b218aa6385c7b94b1f82820cfa587c14114e92b7e0e689268f5315343d44a9d8cee45bc1138e9a94eb0e1416c92b094d30b643394a39843a08843104a178a8249a2508c5891bc1274e1f390f893a30884723495b8cee16242f292dd1642174a4a3c6592175243647980130f6511160f58444920742bc47a921491ef0d941628efa91bf179476648d7822e060245acd9d0c16368a454c53b089a0fd4240483580da03348b0476d893a12f236fc6df0eda4822416c5fd161d20162c2860b0b7d1ff6656811715391fa62c8825c8fcf249c13f471389f61c4a3e4c5891e991f1606f81c08f771a8485c423b84120acc11d44b1828212c23d8c5eb1d991eb611c82ab8556088a1a1c34311ed1e360b08373227e35cc9754781872a0b723b8d11b061d12b624484ac8edf1d3c90a476b9cee44a23b4c5f125311d7609284fb1ffd1d6e087811515211d5615c859322020074095474381be4afa38dc67d0c3318643614717905a1e143c191448e27014c6d984068e1701f41318eaa8e0302ec0dc46d9805e00cc83e8ad5080d18ae029880c8c2f17a468e461394ea184c088811713a1184e50b810f1729027e06c809e88fb120c29d91f508f917e633e86c68bc71fa436345db86e60e1465045cb892239022d5c0f71a01160e6e082010b5915861b4820123bd157606c855b8096026a258c10f02aa43fc88a448d8bfe34a2229ca2317c9111e8e98c36800b001422385e10bbe3632223d18b1b2d) (ReplayFast.packedGroup 6 0x1a7c5968d370cb6133c2648dc51b7e2f9c3078c8697cb2f946434ed59b8a3b0608f80349d23047c00b4cc199822c325edcbdb10be2b225edcc871b0639f45d882d319fe28fc0878bdb05dd39f61848f789c9f0b7c0048e4f01e20ce272fcc430de539562a9824c9c9f335c96244d989b2372a38bc38524a615340b0871699cb30bc2a6855919c9270e4bc89c297bf0e1470d8bde99cf05049584bdf97be4baa61cc74f1bb52fee0a085591cbd2f7e0ae83ca978f0b1411c47cd869627ea2edc7cd17be1f342ed8c388f9b1f341b98bc717f52c5e5ca90a7162e092c6734e479db21b12721c4cf1b9538de20780349c570afc16380c89c1f02f40dc4dfd8d3e4ad230cc67f0c3137de8a581a29bdf224c0ee8dda951f0e645474a6986e624d453447d985a61f62307c5190416133c67683fb19d6183c0a48103067a05741b885f49bb73d0c2054c3b86da30ea4cfd2db200d20964e3899e84930b2c1244017802e2092556c0171559137e00b84de89bb005c26e4bed802e2fb24e1c0171385099600b8264921b005c4864be7802e2f9a3aec0170eb9158600b85608827005c2094583802e160a36cc0170db116ae00b85aa85ef005c17b4dcb802e3bfa001c0170005372600b8e369b83005c96040a9802e02a2009c017002502ae00b80aa9b7f005c8f44db5802e3702124c0170491105e00b8416988b005c6224db1802e49626c0c01724d935e600b91c88c1f005c3074c4f802e313a6b6c0172455325600b8c949a7f005c8294d33802e47fa698c01723d512d600b84b49a33005c8ef4ceb802e47c266bc01722b1321600b8c8495ab005c56a433b802e0cea3d1c0170f4531ee00b8c7a9977005c6d84801802e2002064c017019100d600b803493fb005c85549c7822e04444e343ef87de27f2656c095050532ae96a91a50a6131260878c48994b2c6c64dc6011a0931e67fc8fc698cf0d9c34f929c96632cc42984c6583ba247262bc37125410a9e12e8927054e1b12626c1612216376c9754c4b86960b140f982428f031a043c04c3b812e0a0a270c02f09c1300e66d860319fd02860508ed5009613f206dc0db05992fce341851897c7005c8c14bc58a2e19fc7058be11dc52ef6890856e888b005c2224bab802e048c9014ba9805e452a48cd20f0299005e00b8918973b08041424b9b822a467a5b7cb6f0605040609381010ca64bea5bfc66d070a44da5bac5391bf92dce31086c296e31c8c28d4b6f8ca613f25b3c1f302012d961688f1696c71b2c4d5440b86da102a052c0a500c52d4e093836b25f62d1e32982fe967f014c85e4aef9bee4a6c7be4adb916a42523d3c3f90a8a1e9a011c031004627144008cca958f117437e4ab7960609f255acf9f1b452ab603b80c8953709847d14a9184b60a12412d0ab09f91e460d3882506ae1e448c9816c89bf1a8426f4a8f8d9a4a0226fc65509bb137c26e8034950f2ab456944eb81be0ef4166413389d604cc2d64a838bd63472529ca53193929de12a8c9719a62f044588da894d7067c3644a57990e330c8848d9894a734246858b871806314a50ec1ad258523964728f5893f70da476049839306361a41ac153106927ce13c915f066927c626f810293cf15342a58cea9033196c40c49e5a15a42cc67d49d986560aaa4ebcb17136a2bbc56d84b114ad16ee84485bb2095273615a89ad022e2752489c9130001272e0268f329393038c25e48b5916a36a24e2c3411c55270e32984d309aa456408049b3812e3a224d0cb47167d266e1b68ad692eb1a04475491787324a0247acd790bfe34623b8c7710755235e087927090870bbc73e885c907f2e6492e89d4857b1acc15e476186e61d8453b480986e60eaa3ecc37322191f365e38c5684b70d9412d836d03791d6e3ad89f089270de4249478394d634f239bc79d0f9a0eaa398c5890b591aee3e6845e8beb4adc1d545238afe16b2273ca9916fa043c4fc407580ea09fa249c3ab11ea1e6a243c5ff171d0e9e4ba89b3156e043c5ce437f8bfe31721bec1dd22dd0c2e08b88d6854b07dc264426583ce07d401a425b86160db41b4850d0a121f6412d826514e20a9456389af156a267454742a597ca391c543426584b61f6428683690a120c2c27f836d04ca0a944e18be513ad0a96152837d16de27945b4437da4ba2f945d442a597362f945b34265854a043c45883a71ede0df41bf84e718ca239c63086610d1e3fcc5588817102a207c31982d70e8e1e0c8588735030e0554067848704ca448c249852289cf0dfc1be8f6f021e22c45de8e8111fe315463c885d0f961f5485887370e96056c0aa810900be121c13286bb0926372a1d3c10f09ce0d6c1d58c790f3a091c42e42a5854a26bc08b899b0ffa058450942a5854a287495789e6854b2ef451889ef10ba0b4c0b087cb1c3648c212dc7d90a121434185836d06d20d9435986ad054a096c2fa8117177a1cc433f86c706e2045c5de830b107e33cc63c81ff02ea0fb43b98779226a35b470d872b0f3a20240c383a7048a01f41598e90907f045c48b885c8e63294c64d925d1b0117d62fa837111e62a0c63392711a6517d650d84e7821e0d6c63292711a610d6e1d5879d0f3e44d43988dc884b72e641ad883f12ea0444421867f0d861b1c4e689c3138e0abc1b8816113421314273894d0f96386c1ae85f504b5)) (q (ReplayFast.packedGroup 6 0x49125efcbdf00b217645ef80b91eaf162492288a69d2b0fdc1708a5697bf17840118c231b063de45ef8cc31cab389c6434bdf8bc2008c61186670bb202e45ef8d9918962ec4367869f147e4a8c4d58aca97bf17840118c23215a205464390b1070a494c5ef8d6a9c87495c03f4ab58cb6390a18fc429085a3d7a05cc0b900b20c7a4d3c659142d0c7e18f81dd0172008c85483bb96f63fc4616431f877602e218ec471174d02e601186891c72178455a8d37184602e466190ad102e20843c2874f1ef209345d8836903e60c7a05cce390bc2008c6118d37063a35542ec8f79189602e23fecd811cdd02e65d880b9147d1286125901e863b38e42f080230bb23de412d8d3718460c740f98c4b215a205c41087850e9e330c611831f8752321a18ecc230cce2ec43fe8a3e849b42b47868b7b10422b2c0ee874f1bb6128207ac66705a23a52011cf9b01ea1a0434f80230bb20c7402c81f7117216bc7ab864f0ca20fe4126853f0d9a3e3c4d389ab22ba0c7c27d8102863b03d47bb824d1caa0e5418e4e5581ea09343668fc31ca90c760118f9b063a03d429f81eb10ae07f44fe86810d3e19642ec924124d23e7c675836f023e3e2427e4f7780463e6c1dd831d01ea17641268f8f072a0dc47bb853f1f8e196442b8f4f0b523d5c9348f9113fa194418f836f023e040c0ae868f102e1e149508c8d0bbe314a126c24d25553e2632c85a31f11269e32789a71c693e761b68db69f3709347cac6890a2d3e3e3668e549f0f019448c4f77886e03d226dd1bf0259093601180f50d3e3e8426d824d063a3f1a26dc4cf0cb2215c2c484da9c0b121c5dd424d804609347d08e0512bf0fe44af88a5914a366a72ac6811c8d38160118fa101ea0bac3408e0503ee229c076882d1f0e393a702cf9b00450c7e18f832b047d136e61b8f7707ee3e52126c0230cb203d434f858909b617641108ced1f3903d612680f50046176418e8fa31f8d0c761a081fb060213ec0fd8f9a849b03d4011824d07f20c744afc5df1ff10c7612680f51f86366c7028022849b3efc07a8023063a177c6828ce91a16182c72a824d19ee156429f8cf116ea4bf47c7431d9f7e466c18e8fc301ea008c2ec8d9b12be2b44452882d8a8e17643d385af023e20b27dfc31d01ea008c7df85df0cc634147f983f91fad3fe67eb8d049fe703d426780230bb2257c55192fb020a467c6294fbf9f8603d40118d9b1c0a0c747e18d9f0cc203d426780230bb2257c56892fb020a467c646495f821e257a18ecfc3063938161fc88a4863b291c2ef8a0281eb008c2ec80f506820b7c96481fb06120c044aa85a91c0a4324029812d01e248ec19c831d043a0b3412140f5804603d47df8fc7976e177c5c348cf8c022b9207acfc71f86031407a82eb1f42350c69e897b1a5a395469a90b506e2233c654837918c5233e1a281b5025e0ad44674fc7965a03d67e18fa101ea34e42ef8ce081eb29447e385df19d203d46824fd78bfe336a07ac0230bb2180407a8b1a9f8f356401185d91f2e03d60fb80f50b5d137626e852c9f87008c7dfc5d91f471a141108e9a999707ec6654fa180463efc7d08fc30bbe34145c383091f453f0e5db83091f2d3efe0118fbf00463e842ec85af07ce3f0c2ef866314061a3c40b82471e0633827e1cd39165a291a7dfc1f71f6b419c5968fa5949218044de4fa38c022c6a7d0c6590bb216241108fd719da328426d8f9c9f3f07f40f580349f3b215c2ec89111e9e07f401a4f9b8bb216ba7ccc58b0b1a295a7cbcd9b0c022d0a43dc48d1b490eee2c4887a87630ec41dd4f958b120ffc5f34bbf977e1db27c9ca570ac13e4600d83ff1f1f3d5c416c5d92482196442b90fb0c9e1924321882c97db2fb403f4f8d823e4bea7c5cdb521f53e2627886549f0f03c409580511ead3dbe78582809eaf215c2ec85af0b523d361ff8db49e87265c30088d89dff0fd487d4ad58b5e0fd456a44c389864a4a59cc60116713b960ec827c9cfb14dc35a4e4f899e141a6d7d1e306652f6e5ed83389983196c35084d10ca92fb60bc80a697cf196c4fe8dbe97cb096c1414bdb85be0c7c0a680f105fd295e0948a5693e3193c283490382420bda416cbed09f91dae4168cc08c1f17f469e40238046178471c43778bfa3572011c689000a0ddc30780230d12142473e8e7680470ddc30780230a122ec469b8a3f022a1dac6cc86610ffb2e6c643476b886e467c64343778ed6240c1bb8f1f1b310dde4818d55147e1a1433287fd1596215c2ec8221068a321c9338bb105be393c1bb89f11ad5240e6aa86850c1e330c85788210e9e0eac1b888eb198635546cc8903190d295e090803493e31a846d7902e901f2ed4521926719110dde2ac84cb066a0ce41b8813706ed1ff634480050ffa355433285d90442008c5d889f11ad6132c8578c87102e0b4c407857f246527c630786850bb223ac6d78371190e42bc96a8817138b057495447fd8c1e06d40118bb10442355430785430bb242bc40a89c51ad636bc3fe49c5a16236642ac8a568ffb330c6cc8c871cd21ff2307ce7d0c1d20060b889f080471a141b582df10ae17644e280230682332c1108801067233b40a6460f8c1e1dae34480048c1f08845d885d90c1e0d1478f8d99190e1dac0ee823e8c1f08843428bdb0d12215c2ec8cc3147e4aac6768be51b32) (q (ReplayFast.packedGroup 6 0x10745b64c8397762a9e6168a4910be2b4a505ca0b10be2a9a5b7ca250d122dbc28c40b386d23b742c185ad0ca202ca5b7c1f70a7e2dbc2b0c3f707fe13ec2b04b6f86d23b742c1812916dd291637b9241243a16bc1ff8f92944b320c1be8dcb1c723e0c2fe8bbb11f2289420a8acf021e2912512cabb021e28926e5cf830d1214641b4865b0a7e320c2fe9269199a384c6d04c839caa330a606cb951905133632984cc8f033a647eb46d980561b62080cc0d12f20402275c6cf0f010a8615084ea9b7714ec6f14d738da636ea620c031188135a62c58efe9a7f134c6b44bd78d4e0a0a3aec4f30eb91b7e14586de96270b7c5894a9d8bca2a722b0c6f70ac1217e33392a28e170acc38546d9803a1b62005c1a90015160e37b8582824734fc091437d86fa3e0c2f380591ead0df60ab8bd710be0df47fc4bd7908a2eec2438bab8bce3dda1bec5e706fa2dea52ecddb03ba2eaa083c04705a2041a42fc85f1f29236644085fd11b128f605c8a3d0d21217e42f8f790bce3d5a4ddc9bb14b9217e05c80590d22205c89a8d7317ae17f47758f73021e217a5ebc15717ae3dcc087886c9ae7055c02c884497af02e45eb8bba9a63043c7b94ceda0ee108c8404cad80a6204a650d2d3029e0b8c6f34c0d92f234c2432c08f10c92c7e00f809500a63a220abce590b9e055a4e4c04b1e5e08e22e7c2c5069632b20abc5cf1cb20164606815703e60bcc11b840b06120da47cd42f383e60da44fd8e1505c213d4409809505070a14179828289eb30ec20582f3857e09720abce59181a398402c85cf0d1238e40f983691dba2c7c34184cf19421a7c28484f501da041409482f7156a0bcc26683e5089232b44e48e4f026e02e4348881f1ee61cd40ab8427234132b60f98557160632b2650c30906d20e746508e150c9a206428486d69943133c341836903e63b74730865d203e08dc36e855701660bdc6504b1f981a396434483690cba2c7c50b8518963f39641b481f30612303473080590d1202e467686dd060604147b9888f163e3e0a676c3691c2a193440c857b0dad1b7632982f30db932b60f982389943195472185d68a2b285c28a4c858f7a11ea5a7c653169e4b52503c9270ba1173e6428e5903e60da432e8c0d1cc2281c4fd8e150b9e328461d801f1025281e02c8f950d1238e405c81f3203e01646768a070a360da432e901299430da432e85cf195a34ca503c3690cba101c04a80530506173c18143eb87da0fac5034c859cb20da40f980590d1238e432e80b9181a398465089fb1c2a04a432685cf1a66155c1f9900b0a320c8c6b98aee89eb0da476e865d07e60fec6998c8509ea104a650d01f1cc215141b481f300b21a2471c8edd0cba02e47ff8b6f02520bcc17b902f099e32846e5502fa026146280fc1f3160608ac2ab50138bde402e2ba8aee9fff39840f983f307f613ec2094ca199424672606cc0d1cb346b47bc4b1f88be0dec58f8d629b270dac8ee4cd78d42396426b8dca998b117c662490385be1a141a08221067219740a48d9319ad1bb60fc805306091b766b484cc8b0f295c66b8304899b0b8452b840f1a650c4e3669276852f112481c424d8cfa1a7c126834b0cba43bc6f3865503f2240a126c34b06c6194c26a84d317c508466c88cc31a6e09345d84107820e1df40a086730626071414b82110eae1b742c384cd0dd93fe67bc84c9012e199c3478b7b104207743a7891d1bb6223a7f9c2c5114d0816356827c83e317fc6514101824e040497d820503e13f966c88d8d1b32279630589e49faf1c6c645861b1975214e4298bba9f8f05041884fc38d3e3efe3678fa1903213223fec67d0e361ff27cdcf73111e21b47c186671e32044442cc8591a793c663478ab1102e0acc3a38f1905093e3e68b85ff1aed3e3602c88a69b4f23cc6d387b29a2b34542ff8d5c99b3215c2ec864515e227f2625c2d117b1303602c84c897570e244498bd2956f2adc11e4b09803a079c9474aed95da2c2257ac66318192bce3278f8d1b69257e5a7813505fd177e09181f903d2177a091c36b12aa0c140918d328bbf0dac5d58d3305fd030e0618af30bfa2bd2061c6010c0a308205cc68910ae176405c895f000a177c62586671f1e487445c90c90ca2162c1f38319020a295c0618ce08bbf02e4344800512be008c42b85d90bbe30a466c921d11724324328858b07ce0c64856810514ae205c7f28d389e07313c2d48651219d303633286671819257e05c85d91e063e6c71c8fa103ee257c2d74fa19f363292416c3f910593e6e05c85df0bc2363478185d919b207dc2d783f911493c0e05c85d91f1e3c0c71c8fc719c207dc2d783e71f422a8c7cd82b3058a3274625866715613e6e1b68f9a9f43312c1688f9e9edf3dbc13e4f039f1e02e42ec85e10bbe36345db81f70b5e0f9c7814f9f822e3caa781c0231852199c69c868f102e091c7818a469f37102c142809124793e3e6528cd98bbe02e47cb4c4b80462fda05ccf8f00b202e25efc0d9050102e605c8e3883e307c44fe4b1597be2c542ff8b1897bf18043038cd881733e3c02c8f8f01722f7c2f080231846312c6618a3f0a12355485688150efa2e546434e559caa308a625c023184610dc2ec8a3f18962ec495181b515953e465dd8ae516fa12845b64437886e46327c7c8a70bb202e47bc8f778b12) (ReplayFast.packedGroup 6 0x142406142118d12146c81380b901ea1a4440f873b03e212841fc8bf71802479460e41f181ea3e0a0e9ce0f1b4d03d60e980f51c4e32420e9cccd01eb199c06180b901ea1a2c40b874703e2074c333860120ce3e944538a5f126e04445c68b370301074e10881d303f62b3c0f8c0b90cce1a2c10881d303f6030c12d837f102e03d40f8824702ae17fc709841d136e0ea40ac85ad046e19445ce8319009604142c180f3250e123442e8d7f134e345a246c723134e1e0a1d4c0c303a6055c05c86670d16205c12381f101ea0dfc4db8e1307ce1fac1d48723259e294220ec1fb1172432432883e7063204142778f1915650ea60ab87eb13ad0dfe0f880c3042202e433381d303f603d44db868b102e091c54c89f9195224dc0888cb909de4a1c1f38be10b5a190c77141f18422074c73080c304b607ec05983ff07ee13ec68c41d381ea084406181d30172199c3458817226a123405c86670d16205c89a86010bfe07c457241d383a602e4333868b102e44d407a8211018607dc12d837f0cce0ad488a8f1914e10ad64e682b514350dfe05c821101ea074c06181f704b6199c3458817226a17fc0f88a71090e3c640828df283e344540828df31552043c50641d38172199c3458817226a03d45be84e7222903d605c821101ea074c0f880b90c02107458241f183f60dac333868b10421d3c40b87850d120ea44048e131931074e07a81d303e20dfa391cd4313ca34e2246c60120ce3e948a38ae486ff02e4333868b10421d3c3008aeb075507c60e980b90cce1a2c40b913503e2419c7d291471f2107c60e98211018607c445341d38d120d4c07a80b90cce1a2c410874f102a42c440b91350422030c0fb805904b626ec15981d306fe37bc8c0848c86ff214c67d8bc283a71a2412d81f70cce1a2c410874f102e1e141d486590e46146c0f8837e81eb02e410880c301ea155c08081fb06d6199c3458817048e1a244da88691952074c11b8e0313a60c120e9c1d302020dac5ce80910b060f9c7038471169232e2434c1010a352026080836b0cb22dc207ac0f50aaf180458841f1899e19647e58df31b8a0fe408f904f1b6a0ba477840f583e232a44fc80f516f907c63448353042207dc0af89ab1c3e12841fc81f084233de443485fd0422055c7f2855709c6030c344851b0fd723cc36687ea842317f42ab84e30421155e4048f790cce02e434588210e9e21a40ab86890bda07cc1d782b30aae1ba411e49d795b22794568493d814601fa404c93d0ed602e4333868b10421d3c2fe88090c022bfa49ec0b90cce1a2c410874f102e44d44eb893d0bfa2e4c449911503ba22046ed8d0e93af030c76288690172199c34588210e9e205c89a85fd099229745d849c7884e3d8a4dac6f71e0520964e3882514cd030e0618f9491f30a7c11144c182223c621bec5850c1a4ab2061c0c317ee030c53f80c306fa30a2250c1f7020f151c2d6928d209e162c0928ec08187130464e837d0186041c26088f915ea02e434589d718a620543be88170f0a128458b89b493af2bd405c868b102e44d458c8bbb0c0a2dec88a8cfd03ba041417c8b1491f3040471c44c1820e030c1be8af501721a2c40a88f9098227844eb84150c022c2a4f0c10110d123e647c89e1020e0df420a8af501721a2c40b8785165646a463649e191f2041c061837d15ea27844bb80b90d1620546ac8bb716de291a4f0c1010bfa2ce247cc10706fa23e47cb410183f60402083c107193a041c061837d15ea02e4345836d10421d3c40b87851c7207dc1d48c5293af25dc4f08b78820f041c4eb84151969275e1be8af501721a2c06181070982275c5be881512ee27864fb8b6f1961275e0f9810110d113066598415198d041e34480c306da151c32d81070a32384c9348a50820f041c05c837d15ea1a2c40a877d018613044eb854715ea02e434589e1082a16145d085fd14da0fe46aa49e181721a2c40a877d1a2a2e541bf410786fa291c4f0837d12ee02e457a868b102a1df406184c113ae2edc40b9135102a224c083911493c30df46ac49d783e604042fe89d7082a35524ebca3b181a35424ddc27d13531ba411c44c181860df457a80b90d1620843a78817226a13045dd889303ba376c45288f9882a3572260c979024e2d9c0f989fb02021b7426440c386fa2bd405c868b13c22d7447c8817135244d440a8b61185216140618ae30a8a0fe4260929317b126a66138c0f082a2fd247cc6890a320df457a80b90d16205c89a89e116ba23e44d4860113ad26a629f8a25135227845ae837d15ea02e43458817226a23e405c868b0bfe26ec7cb858513aa379c53649bb8d16205c89a8e8d176e10545d048f9977626ec51e8b7b11f2077408282f90c0e282a4d4c6890a3214fc52d837d15ea02e4345881516ba2a844d4858515760fe45388a6d902e44d440a84c11bad26a64bb8a6d157226a45b7cb7b020e23e255dc9e1114d296e1be8aa113c2296a550cabb15412af66f08fcb15792d764f08a2503f62b3e73388a71bc22af67cc82f895772b3c20a8aba944b3de44f0c6890a322dbc512837d15ea320c55e89e117ee29fe20a8c1093c32d744f08a7f24ce2f5255ec53f01721a2c40a877d102e44d46e582d11bc630c455e8e8d0bfe13046f3c3f914192af655e8a99135a2e545464de3948e217c5684dcb96fa)))) (q (q (ReplayFast.packedGroup 6 0x14240968031080e13ac71c420b8696011475b86470ca60d8c2c8830480c30d2c0af806082b31a94350807f2602295a030c20b12020d2c10581591ef20d8c72281f3123a219403045cf935a3e021a6c5ed0429082e28d815906963b1c1b183a90416173c4e9854522b6120a0acc34b008a0d8c0ac92c505be1a1c1a6850b1d9a275c8be42f5818a0bd21a6c15906c6332c38c85ed02b200241b18ccb096e0d3471c471986c6332c96280451206055c4b6415986960564022850b096e24042c345918b6a141a0acc1590a350d3651284ae82b30d2c0ac82c3069a164438c81fb096e2ae238cceb7047e0b8411145919d8e1c642f6434d896e0d342c891ad0802299a2c8c4b70696179c2c3c4010f990d367638159069601141b185911bca0b8c1708587003e0d34112823318890d361b1834b096e0c1427d87310f990bd64c7908882b3146c1a5804502b20d8c17f82e302960d320acc34b02b20b8417a823914da28f41114a6d82b20d2c17a8243096e179c71c84fb07e5056609081291d8e0d2c022836305fa453c55a81e90bda056251dc5b524f2052a512c4fb21e928762398deb0501093650e842704992876845842b1ecd0f961f28f2692bb1ecc24e8da689b3257426c80348ac300c4203434d8c8e393a022c045036a01142b086d3069a0d8c2898547024e0bfc3268de88ac301140da8518889312dc2248afc808b0d2c02244eb8af212ba1f2d017085e4052126c4231ed105664f08a590daa28f2053caa1146d01160ac85610a7e01140538eb6843f29b479d404582b201142b0853f06c613ec17f80a78c9a461a022c56102b214fc28780a703f613ac1b1815903d2158429f8a99025201147638a25014e13cc17a824d043e090416183e4843f1b541b18225043e0e8c1e844eb800a17bc8c34045814e05641b185610a7e2a642e7915b157607ec28783630a7e2a6409084eb0ad212bc50e8a3b000a03144c7909f21363ef47c08465091201143fb4a1d874a089413c8221000a03144c7814d166a427c7de905d20d6428480c8cbd0512098c50e4abb8af21582053c1590ac20d8c2e7853f1532456c29f83630daa197411980a707a11f361f98e388ac314643448159074a15843e64ab9842a38e24c7c98f1a0928966998a249543129c5064a99968e13f253fc9c91c7116de29f8f248b6716dc2d9904c939b1b4c7e689cc94db10ac8234a67895e38e226dc05309b52976029840694b740ac7d38267207905660ac8516929724047bc41599296056252bc483249129162779066947b02ec0dd43e58b1e174493183e494770d8c16f868514170cd416f868517b5279e6728c2f13ce33e2053c0a7078127ee01d80390001278612082ab07a112be2578aee939b1eb41e849b5814e0f424d6c42b213d1b6e37184230db5085618f821487e727848a18f5e875313ec1f983a88e330d8c38c81fb136a380a4afc3f9096d1b7e0e286df2611158628785610b9e32922b0c56112bd08567b1842b2101084e10a821292bf240443b86d3069a0d8c4af923f07a1257e2e78fcd069a27348af836312be32841e58a0b13f626b45288a3713da1c5c517456186c60d3436985608b2319442c78591144b295c17f49fb94160504800841513f5282e20a8c2893f7479c5a1494b8a2e252c4fd8a0315462fdc6748ce11d7204440a08d2493f727ec480887693f73f3448085fd082a36324c7c98f1a1527962538d268427353c6c585590425085689682150425278621584231eb5277e06383a293af0bf417f805121a526d62d28e951d6d1f366668da302b30d3436989b51492361c0ac90cb0de23b342858da5194230b46ae85531d4105663e6850b139a0d34369850b1aba29241b18ca102b230b23e6c34d0f99274e8708afc82b305047118158939b3b3433d82df258a1b4c1a6836305ba08a45ed49c9863e33b22b0c69f02b33e840ac8819114d05662b08158937705641008813995a0c123e6c9011ef20d8c16287cd03e6272440949b58a1a357468284151f9a366a4a5c34d06c64b1400482df0cf62c4c76680f122f924de33b834f1fa1214e350853d1b6d20266da8ceb0f691fae7e583f915e5013617c8fcb07f215148168e89009a005c9888099017a03748fa87f28eb71a0429b8e351662127c2288cab006205ca391c6811c691bde71982f71b7d160e2058c3b053a4a220e6c40b1db61d9c5e681cd1b8246c46f542ad855a1b12272c1610721133617c83f92622080c00b44c190ba2e9a246c57f09ca3cda209ce69030107b60f68412883b0fe45ba43a9899a0bfa1bfc5fd17f90c660f785ac82472d4c4bc83f7024508464a5875a83e3049408f8db481eb191447540c38ece35b45e640b381ea30b407a8ff10166084407a80c304b60c640f981f117e217fc4f18a81086e300455e8f190222301a059c0b301ea3fc2059c0f50422030c12d831902ae07cc0f88bf101662a044f18c29180e198c26040b38dee07cc12d8edd148a02cc1ff83f71a662f8c9818412863303d418c80591f050c6605c82110186096c07a8691102e44d418c8bf116c2278c5408c29021e198c78c431983ba07dc2fe8a7d16b63ecc4ef42118186084418c815701ea02e43f59189102a42c45f88bd9185230d41bc8e4a863303d4108868910d23e0a108c0f51fe203d41088b6113c62cb460342118422) (ReplayFast.packedGroup 6 0xc244a5424d823a03dc02281fb8cea1b2c2f141f38a1e101a0f6c4b521a904068888eb881ef026407b836b055a07ec080833701ee152432e869f0cfe07a40f9824d1cc2102c2c1801d006607b4179823709ae313c52e89b283f703dc1b5809903f60ab608e8309199626820fdc10101ee0dac19b865d0a29040604c833701ee04044bc81271386103c1b58d3f05c6346207bc0f7023a0c240f440f781ee07a419b8e1505c207cc18482ad06d22af44dd41e981322d2a091c9c720ed03de34f83370cba07ec33f878d01ee14ec26b8a731c1503de04c8123008a07a41b483371cc207cc1a080990dba0c0c08280f68f1b19740f48369066e285c0f98abd0a3507ee02283410243026409041e9813207a40fd89a083d307a404c89a083d31e3419b8abd0682026428d854111e63a4c1b881e88f1b25ec19b46c590de1882288c34d1c71136e24f86c2866f132404c890124a90ab62f6862a8557088c15582ac8603200c3dc859285630ac48af86c482af0e6c7234121992e293c6698c3314d2358207bcad7192e334c619878d1af902660228099061202ca053c0a7140502660ab8f7903f60114288834119960b7c18089550d66229c04c80f70b5a193c321858b00d221a410e839f066e2f2429740f79ef207ec28883410602229c55e805305be255409680f10132011407b859f247648344be824281ef3de40fd851106820c044538abd00a60b7c4aa812d01ee0f9c0828ccb0d4e008c32e86550cbe1a2c40b8247148902667bc81fb114e2af42888ccb0d661ab416f834112aa0c04022868110ca136c2d6904f0242391c11c89d90d1227c428b40699d12012c034809908f602f465344db9ef2144434488a703f60d04180805305be1a0455e8ccb0d4e255432e84db025a25b40fd897b957a145a4b6c64f0d0203c428348f992263f22472c60715510eb63dc83ac9147072403f486985be0cd4022898d047121963408399043a0cd2376c3df0b25177e4ba87230a6e0e646688b308b5702d40b7458f990e18145824511808a02ca27ac8e517a2287a224d2f71e250476224811d069e01140598cd31b5230cc1bd88b522e512066838cdd087633ca224d1ad008a02cc08e834f12090fbe3028b4c860b2c0c50342ff8166241217ec6830a2d0b8e0f989a083d3325c56b8c33149e35046268d7c829f27fc1f78a00827335b486a411d823a240409c411d808a04741b485aa827304741b48f7882533bb424041219ea60b340718482823b047448081211c2a3de2090c1390242047432691c2823b0474062804501660e74094411d829e048408e813903f207a417f414f85c60c140fd813903f204740a742e3823a04e40fc81e9024107e63688936829f01140598a5505c6053c1ce820b114507a60938516823b04e4090850d008a11244aa82ff03d207e408e82fd09ea177a17ec02d05f913d605989928893194c341850705c6052a191c0c7074104e6090804510ca00cc09088f9049a04e46b48f788273048447c8033049a04e44a58868852f350c4bd8d3c849b07cc27a4139852e04e419185190b1e1bb209cc045024223e405985e914aa46b471c86d7073a09341ed807f027109362f4858f16a609346ad8510849b1124126486990d217b247cc8f9008a20be05992548ddb17a44d84297824201144328121105e0a5c4b680c50bd219dc4d686ed15e224040188bbf01863de24d6c0c50a92493c23d85df093a163c81c496d808a0e7414b807f024220bc36b8138852f20bc090804500f6177c05980c512da17a433b829692db01141ce8a550dae058c09c482f905e23e648084c891cb320465f8373183d219681385de905f048441781f31b26146a417c0c5235a2c72229c453196d137e00f803300f6137c92447638cda1af43b1882e88a7114c1c28a231879204e87e8f7a8f9b3db421590908e634c4c13e47198bda001456d4647981247641bc837b17950a5e2c782968c57090c47c823e8b9b01844de45ab81662d2a090c0451e7216ac32e81211c2a19345744121929604821d4c6a11cf904860908045073a3de40fd88130e620314059812994aa22d483941218242385432685ab0a7e15ec0e541218b5614fc0908305153207ec1d484c8824313ec09481211ef207ec6da85ac8b5701140de44eb8cee2fca1b1c2291b5d0d2e0ca848085fb16ac3418f1c85bb349c3018d9682472b5c6a08d7d192e497452740618c0a28fa022c061036a048c030834b2596002496280450a363b3411986a306c606544da404582460114343806106964b2c32e80090a361b4c16e81990781048e03081b51d8e048c030834b06c6177c0f982c50066364c17e41239ef22404030834b1ef2048c28d42fd939a146a105c8e5200901861b1834b0416193417e81f306c60d2c105864d05fa07ec1b1834b00c21b54105864d05fe456c4da8bed04160d8c1a5864d05fa0114030850d0c92190434f82c30466498c2f785cd0009082e10592c904164b14022868706960b7c03084eb0672002432e82290a1218ac2bc8a7e89d70d8c02282df0a12275a105c20b03e60d2c0228363147613ac17f86530c8e141a275c06109d6399c105805106c60d2c36a8a3b008a14340fd81e90b561c642f689e08e331a0c28344eb89d601141a5836305fe191c32983631476141a275c20b046601840fd8051008a)) (q (ReplayFast.packedGroup 6 0x3afc1278fb88a2b41c48318f63210a3ee48068fe1051a12540d7883485bb1ce416e4497860e41c482c8fe1172e408a01bcf1f006e0ed428a86d50ae64c3c35a43c7892a41221c6c3071e763d6479483551e9109262428625092e422201bc0370a2e196c28a83450af2092434282211f0e2742124c5150daa0d146a580370b6e09241e385ed000a12148389085035e0e34199823f0fa605321c6cf632102035413c822520b240dc994803d056e0e322dbc5150daa0d146a581b5006e0e942f6800520e2418c1208243210a42047b1828d01a609e44e581af0916416475f807122c9145628c8037868a3b347e68a15036a143c0628f79058a1dec0db85730af2100433d8657136a04bc01b897d0b6e14bc1f98d050bfa220201bc0c5060e145404d83f3003600dc4c78173201e3d947f19065204a034c3db488199be22046778b85133a314250ac6d30a264acc50a49e7818a263c4f39086942b0d1433d86f31f9a03147bc83650ef628522f2c5e50d39285e36b89aa8d8b1b1459d4a15947a48fc12e8a08941f0d941de8a089417487401a820315a90c662c6831894132f7c7b74a078d4214ec72247779c021ddc42e49bb8d0e26ea4f8c65713e128060fb88f716062f1a4f8c69f0d96430221bc43715b127ae33d86d10d3927963688a8293b31b545418b4a85831b3c1604525822e373c2924813902642722f3c5e71f4507c67a681f093af167c0f845578aae33324e6c67b0a161bcc4be820725a23d12126c6850499271e88281869227057462b4129825212da000c001122609ac7e949c38bd24c6a3bdc365058a35cc0518e45231e023c3bd49bb85ce49324dac919220205324d9c2b91a7d11561f084549363151c0928b3f25f5268616289a0935b471482849939e96090a4bec67b0cae193c3298e5e92f74b6c1e549798c4e209a4b6cd8913ca34224aac1d90e61252e2a481a2927b0144103424d849a3c823f4c7e9160648ca156c68105590cd69128b03066924de00c802d080e493a47ec595111d14ce2a085331a52032203cc1e71b823aec132407580f201d2379c02f05ca0864379434f869e09f2049c549012623f248ec8690165240e0f381f51d220992480c9eb19e921a604c811981721a4440b85fd0f0a1b9c3c1854910d2196c5a2809706ce2eec48081a302ba04644838edb048a35c46484901820a025c5dd8c650ba921a634488690a3522966d981311d1120a6320882890d306d43734865841217423c1c595099114960b085248dcf02cc05c80990bfa1b9c3c1886510d2151432d90e510f716546d04869977616544368f0d1a7921963c686051e361d7457b866724ca26f23fdcb2506d2297a3c6c60515c91b9e2fe809917761e6c40b91350dcd1e0e2ca80991716180c39c81dd16f630023aec2d31895166e12d836e86070c0c14144ed822e0bc42cd84ec8e730dac26443eb941228541f48a00829f0fac0a746e794922b4c36ece8d185918b616582c31cca03221bec67106f900ae00e802a8bb7196c81945b7a2ce29ca2c1c11f0eb9111604c87fa805700ac222451584523cba26ec67f18d110ee21d8bba89834c5c1f0448d86ce1eea1b5cf8d00050686350884b09a236fa083cd6d09b9000e001830906d6068424688a709820db4813869f020e0ffc1fb8ceb0d02196427886550b1a0a0c04581c0834312341b583090d121b5c26088a706da26ac4299229034201fa260c6890a3612361b58309114e123491485430af6228c7ce448d86da15ec429436b914a198c04c8e05091a17fc1b5448d950e18b49338a0c8607012c1814437978629449338c98883b132c94943978f0638141b48a8683e3193c0f892fa86133fcc184439380fe26aa1a7cb0304710c2600188a706ca09f458191ec85830e5476c86148007000c39c8c2c80070d3c05c8659114e02cc001854721ca23dc12286670d1a205c3c2862d25fe21ea001c0030cce026405c868d102e091c70286e7013238143c1839707ce12342d64003914e02cc00183cb02ba02e4333868d102e1e1404c88f7048a0c243164003914e0d3c62080b306da214c70f83930b5a14f483e82c10006024426e40a3858a028a20bc09915b90ea630c8416872f1e0c2388f8e872716346da809105810c7618e8b9886d3045c7408bb30d150d7e59292a514bd0d3e344834f0a360d3c05988a706ca026405c865905e60ad421b868b102e44d4123835f222a0bbc5af8c0686bf13045cc434f8166229c48e809901720d3c1af8369231a2a9c39c85ff05a22aa49328a0c86d72b4c648926714910da647b8397058a0d9412e80d916110d7e5c78bad170e1a442538392869f0b1402c83650cb216dc179925f2452031449e434388a6176c20a8aec868341bc2158f58866f345c3038b32861335c41af82d916c10c0e398855b01760972179c6d507510b8e34f85c514cd0b863dc81f883ab13840ea42ad896a0e6447542a7946210ec50741f9a1b2293200ac3d9002a36b20f4c69f03b20a9a0a1c105009b107402641218a7e40b208ec85d20cd03de82c8fe1201a412c7b1814320e1026607b80450242026449b81f90d461ab4365811d0686409c4814099813203dc0f480591209048607b8121069e24dc33b86ad0d96047416f82211415093607886f2824303dc04c824d008a0482126d1ad0612268207bc0f7049a) (q (ReplayFast.packedGroup 6 0x342f581c906ca12ca0e4c0330392193c2c5859f095a07dc2f5800d0cb242ec04682f90a82383c2bc8b35190912b62f584ad04b61462256c5eb001a12b2259c947095b206428d401580e60052225c6b508f20a121facceb0f3107260fb8de10bd6003432c851b2176023612d8516801b1a7c32486a10d4e01640fb88b9018a16b4046807f001a0566142823702bd023605181c8806702340ac80330062007c2bc80c282b30264046809706da19640ac84b30aea46548fd415983ee05640178097011a19641b68bd70af642fa0acc0971d3e023446385491e7e0564225876707f20db486d88a51752068a0acc1b306da317c8d881ef2495023669185491cb6248c47c815913e202348fa84ad0a35023604b8549006600c400f83f50186023409441599a46248c04b8659127a1b5c8608fab23c2056249ecd23124623e42f58d69127923e65e680e111f124f62a48e5b127a348c49191b123e924f62f58a0a91f312f45e648f783ba30e2454c10f138e3a3241ac46d096e143c200481ba10e140480746b194aa247457c45cb8b4a1002299c5410d9a18f435886370a5e38d436382af0a66023c43980df0501118604c8bba87af0f5c23085cb22a2020a3e9c4fb0261101e27884068003000447c429580e20a5208ccc330232308a3d3c05911ee0b140fb89a888d30d9c32c869f0d9e42fa11dc1dd04750c26184846901723422184c4691a1202645c38c5305a62a5c2348309193a38e43d38aa31a120dac652869118722082136c26d075d0c2640d8d0b1c7219642348099170e1a7c3d38aa31a121b3c1b390bf061207743e9881b1e3e342a40dce39103632740228b8708d234243cd8817226a22a40ee88349153206c64e8045170e11a4684866106d6314c5f7810505f233845cd8a02903711a4684879b102e44d471c8099170e206c41ac38918a5206e1d284691a121e6c410874f0d6e1e9c55181dd06d6314c5298989048a098461d8b1a8f4f1e9c2348d0910361ce466d86030c0e33fc0fb8b1a90374bbc67f817b08d2342405c881b009a041474b8c52903711a468480b906d233823e9ce3117ed11a62348a028bcb19dc2f244698f4e11a462947b78cda0c3c8e6911e88d31edc169865719ee206c64e86d30fa6338408a8f2b1d0a05d46788779091a1cac64d8aa31636281c0c3846919b51f4e16988351a161f4c2858bf719d20e14673481b906a342c1698379221a045440d8ce0906b20d46294881822a1cdc36ad135048e1b5241ac099170e0b4c33a86cb1c722a0c2f58bf71dbe280c64e8a6906e633a4886850b022a33823e9c7d31a16189c71c47d38fa61edc67b881b193a1ec47bc47d38f6e33dc3e98e391102342c54186d31069220634f8b62906b327440dc91f0a1633a23e9caa3021e49c40ba8cf10ef21cac268853908262a8a3dbc50d19d21edc2878ce08f6f02645c38e7f14051e9e04c8b8689db091c89a84ec8dab0bbc3198f408c4f1b2c5414625815a3b6a2f3c71b151e0322101cd0d193e0de462a41ef840607bc01a456193f6018a2aecdf513dd145606c8f0a899b3d747b085211e5112b604b88a909a213349888ed4892b108c25644378e4a46142808495155e25fa1d9c4e121b10d8e31381c0867305cc96a41638d3e0e741a18162865b006c2b042a18176206a149c6cb0cea055a13bcf2908564082124cef308563eda10cc6cb0c2d028610c80a10a32144c1d986cb0006151c12489ab139909263e28238843b0a8411c42198142146410c89c30bd2000c4c682408433000c05085190a260ecc10c8713043a09244bd8fab066509262a389ab0d2e090411f82c704ee04a44e489e68433151c33d86f312fa195c97d821906da267c19992950672310c803898d218a338c6e082388433151c4e68218843b19ec379893d043308e44c689ac8143087400185191ef20284378822d0452248c0de836d18f60a12050c221065a144c05084b7043a086400183b304921c4c4e489e712f6031412e898f073e3d9482d900f210641cc83c803f01aa01c41498489035648e2124c5190a2619ec34e86ad0d5608644cf824916ea4b943e28993020d0cb600180a1045a08a40de832d06da1574142432d8a260db42a3899f04920a140c583ca8493092410990e88143088428c867b043a0864001832d0d3a0ecc28980a1024a047c8f080c28143025c28986ad0d56068c69f8363218a02821d9c00303790d8e28c867b0cae13441078e36865b000c1168229081606f2127c49d1675092625b80a7144241fa107c2e7220d02861cf820e800700dc3d88517068a028436a80371e3e09242f38003049e090429f8659120d000e29f8002849f113c011834503ba07f42d281b5192a04141b1868b06e2205c89a82f117763b9c21b40038cb20d1411c80031bc20ecc03242498c4a00da050c0370f62145c01b87b10a3206d41a2803704421b540118a0104f23c7c050821d065a0cc41128249049d0cc6001828987f216ba127d059074a418c8f181350512403481181a522b6093a196c3450f62088428c853f0cb208a400191e31bc20f0491d40a1806e1ec428b8221043200dc1a28625024214fc50086d500461dec0fe8225045227f400b8ceb0f4e3e24198832d036a028428a477b85f2000a36ac037068a189450089d88c4b1ec428c45b78a7a14ba127d063197a) (ReplayFast.packedGroup 6 0x49ac8fe8792807300e40ca8fa680733cec01c81332086014c0bd8007001206240da901b032e3ff42da91e30af2411c1ef821f01f2116471041978af23cec066806d208e06641eb819683333cec00486f9043e34020cbc1a500121c9405a87590e0e05a41438381060e0e6c8204133800e05ec0048f3b0f2a15e482340f99a02033441540819e7600243e1403f81b21164232855b1f4d001e0408009000e410c79d851309fe00fc823926b0df2027e8c28d6e807f03e4040851309fe001c8218f3b007e027c096c6f9230a0f1c408409f801239b404f40f99da6001e0408513000e002425b80a7208d001e27f8197010200247368f3b000e411c23b846d1f4e411407c842d2096146c02986970b7204c2003c00909fe20e486e80d5085612240cb80530102001c0968c17032a1c0c6808fa6800f11640cb80530102002406c92b9083241141e980071c0e35b452e80631f4e163437d8133243e406c04180eb02f6434c7fe419783320204196851b1cd639b433c8196833302042894197a37e167c2d1823e826703cc0c481bf008a04ca040c081208e065c040904709f6410c21184e300123cec01f926b0df61c3c97783f0832f13ec23190428103020425b416d8012288482440f98e82340204fcd0100c63e9c0698a19207d02062a284fb15fa126c1a590e08013036400490470af206ec0bd8009208e15e4736809f0312065c0cc901b01f2410c0408fa71e7600e40668009208e036425e904909360d5a07cc57909f6146c49891e081c302640018150813f3cec7e781531ffa0024823808101b247841b38579013e12dc07c894a813f15e48f084bd096e0d9c24d85490346452c67191f70a25020679d8009208e027c23790450102062c80d81951f9e03a40ce817b1cd639b48f080b10782241c8249041207e1244290828d01a61e5a04fc09f001212dc823409f8102066c00490471cd639b42ba40818012411c005c0d908790026004800b01b215cc0dd4009810215a400584890012128c79d821f01aa03848ad809f1e663f3c22c801b009e054c25590431ffa1f1c1ea814d23de13fc20c40e19cda39ac06c800b015d020600580d90375002e2448009094603640ca818b033a3f3c80d8f3b043e00ec00581c1010202c60d4904881033cec0378e6b1cda0f044839041207e0a3499a400b8012066c0ce800a804b012c0ca81e3008a43b2004c0e100123ff406c8e6b1cda3cec0a98fcf004a06e458087c4804b02c482180091ffa3cec0a98fcf09f600940da838a804b03841e780091ffa39ac06c8f3b02a63f3c7368e1d0375002e7358e6d0fd9002607080b120863e9c06884a301b239ac736800923c605440a692db1f9e0c1c017802901ca406c02083d702fa087c6748025034e14642bd9049001606a4822823303e60cbc820808102d907ce8de86c322d1069e0a680310036054434989ad18861f742cf81f2804b03840048f3b0946087c7d3814d00520f5c06c904b004a411411985b30ba2340a012c45d0abd00267d380090b6a3f3c0208be1203605f407083d709fe03442518025208a087c3d540258b6a3f3c0208be1203605f40a580e5005e009482081a7107640f4040c29d010100960a58029077a1e8c3ee83230cfe1b3426d4009804a3e9c070864f001205ec7e7804109fe412c42b80d908521eac8228f3b062a16cc119c2a3093e208a012cfa70162410c070864f001205ec7e7804109fe034403684a301b239ac7368f3b0a0a087c82483c70f56411403d83db004a08cc82083f5035e3bec02a875914b638fa119c7dd101614242cf855f08b21002012c17b1f4e3f3c020868701b239ac736829d004a076424f8233077a1f743d9839e846741040d7808080133f3c06c8e6b1cda48fc0dc850d0a1200244d78023209608cc3a1873887bf3cec01c805309fe128c73683dd07be0f6c61f9045043e4c34876464f8162410c04c80f10fa503860589043048208e42d280551e7612cc7d380d90912157c22c845d01c210122afc03922f21bec90f80d101061fdc0bd92228967128c10f40b188463e9c79d846501a20f5c71d80b0888305347fe43d7891641221c5c099025d0d5e1eb904484c7116439c416da07a3bec0b6408180da095c493825f209a020414d8b6a82db0d5c037838b06ae01bc0b687912346157a070c3db2089036606c80bb017a412463d8fa701c241143cc80bb017a31ec7d380df207e098c05d80bd18f63e9c79d84b312021bf2070c0e1208e037c81f80bb017a31ec7d38f3b091612cc1ec845d0c9e2b1c384870523de1d4c95c854b0881193e05d826281b3412406c8fa7104a193c82248259e7600e40709047091612cc3fb879981c2411c05e845908ca3fdc821464f9e7600e40709047091612cc519426384be09ac131902b1abe40f2259c0e1043d12b632c90be87a3463c1e840a39f9a35cc06280a2848b068c1228dd888f30b4c3488a9511ee2082225c1f706d50bf62058adf1db50a4e33b82fc839320944ff8a9f021e2e0a081ce0f0e022ab44118102828b383c15e408d801a00cc32c809900b207dc0e4921d117216bc1448643089611e412d812f011a2a0c149839d06120ad40a28fe9085a3c220a2caed082a0512149c29305560afc11e408d8512023223cc659001a07dc0e485af243a1ad423c828288970d94162844a8393))))) (q (q (q (ReplayFast.packedGroup 6 0x191496a805b08a200c432c86cd02e606343dd405b8132003c4d3818d06dd003e74c86cd0a6e1a8478f80e7036a36043fe81b7121a003c59880c91c3223ac364805b0552191431b92d5166a05cc0188451036a145c02690bb000a17b41e280f681cf1b3429b86a1036a2cc424f84db0d9218dc1e040e59bc20daa070c4d10a5e2dd47a58e3c81b307243098415134503561538a4a81a738a42d440d1873a33a4229807c819b19a47f640b1849209dc0be8f7e814b16cc2dd409f8cb21f2204dc111021e2d5203ec7cd085210b47b440539776121c0408a7116da014c5d38063107d019e019844a80a72114029806706d5014e5b6805316c20b6405980b9177601f45e1879b070a205c3b490b680fb2eec29d88450cb24394467405381722eec29d88450cb2233c03e8bc300a61a0487286bb16f901f603e8bad00c602e43488817010229c440f873b0e8e14ec6f68ba11c16057415a818080fb2eec5b680b90d22233c410874f0a76211435086591e4a2df403e8493178501f66ba897480cf07dc56e40639c0a2114040804d020a0fe405c8a710a8a26cc34888170e8e06040c3815d00fa0f2c744405388b2231435b86ab0d9a1b3c5d68b7d00ce018c18380230d22205c40f88210e8e1cec3a7805314e215b422f856f075e06bc146848b01ae166421c917507061c4490f83910136152c5d384d10826050c422409b8ace44fc0b089d5021a060c137808480a7014c033c06701032eec4228033119d019e3668b990d9e2df45d68459118a019c5d08665215e187c2f98ab1103e20842a885550e761d3c2b783ab01ae0a342118b2e80cf1adc35586cf0d9a2eb40338a7109ae02e434888170e8e0ad4209406796fa29c44628ba701660c1c011869108be205c40f88210e8e091c39d874f063a15bc2b683af07ce128c24580d70a9e0a34241859900fa0e0c272818280c71b3c05940538d962f040298ea3105a2ec2029c6cb17821b345d686cf16fa1a4440f873b0ade128c410874f075e0acc5dd81cd119d01263c68bb0807f15241b68097048a30ea013d2911ec900460b09204801f2f843f7852e801732ec004ce35055e23aa003c053001605ec02480071f9e03647358e6d1e7600ec0048ed30af2478421f90f3074a413400780111f4e009c22c84750106068c1e0870520922f84820878f060e0e3a013c94500a500462bc8010801f03340134009800e3f3c01d803f001e4114004806680a700fc0079045000e3f3c0048052801700fc0079045000e3f3c004800b00a7411c79d821f00760354095403f807e13fc024800701b239b40a6802901fa03ec0708102807f13fc024800f208a001c7e7800902f63cec01d814d007e4b6c07e81512036014c2bc9049208e087c0d4852101aa48da029c0d903823c7c2db816c80933ff40079045000e3f3c0048f3b0076018c02480532571012603180071f9e3cec01d80491ffa039c007904507b2123c0398009043e10fc8269049035a25fc37287270e5e070c9288c1708861084768860d2436034c066903f1f4e09cc80140639ffa140482440538f5e305c86e8703014a489a024cffd0092411c22c894480931164007904508ba116c7d39043009e306c2de817b203606940038fcf01ce003c82280490e4e464c0b58521209101260038fcf01ce002404040279f4e004623b84b6801f03640088fa7001e126c237920a801f411c004800f20863cec93587030e2a0adc06a802700223e9c0248ffd029a4b6c00d901b00de02c4244800f208601ec06c91f9050e032424f904d052a0a3c81e8495207e11647264049804e00fc004800f20863cec93586f90e4a020201fc0071f9e03940738440804f003c8218009004e1be49358f3a804f13fc007809f20850046008807d1e76033479d84ff001e410c00380091da604b42b04011801e3b4c003800f1f9e004480d817d1e76410c024800901f21164029401180da001c7e7800925b63ff40739049035a00446bc8287078e140490d80cd1e75004696d8ffd2092001c7e780e7001e410c0049047084612244bf85010e5e305c408400f800e3f3c004800f1f4e00440139047007e03440be901b1e76087c2b086f925b63ff421b9048801f013c06c84730136076c1ed8e6d080626ac0079047093615dc25c400f81b211cc0ed804f01360f6c20183bf0b2a138c0038fcf1e7600ec0bd825f00f6002421580d500c61bec594870d0236039400781ef03ca40aa095c74100c5010606687c0807f3cec82380071f9e0104004821f08ce03e2008c011208e009e236803e80233cec06884b3000e3f3c02084ff001220e403191a30df6487c8248011203606a40be89090106147422c8fae802313fc25980d10012001c7e7804100c6122437c9185083200440958ffd20921414036807b01b22f84099849f0192004c1438027208104ce24484ff0012001c7e7804101a2018c37c9185083e01b482685b3209604cc820829b004d04ce7358e6d1016167c71c412b801220e486e808192fe4122029c0071f9e406c0be8f3b00120364821879525ea411a01fc49b01b212ea01cc0990255001e0038f3b0ad2014c823821f0912035401f904309f600e422c84ab01021f1a01cc03f2086035401c80070ad2002406c8c7324f63e9c1ed8d01208a1c0c22e934880a715e4003403f8072001c2b48009007e) (ReplayFast.packedGroup 6 0x8bc1a28237067a1b5c10283992511012e003800d0f6a163412d84cf03ee05141ff816b09fa012c141416b8a161aac2a280f524a9051600384cf001a027c3da858b04b607dc73988090a1205244dd850b028a08b42d78331051213ec4b684b704a6293a0a2c1f7069d048e2c981f9003b00744aa4103800a048a003c2e5000e040c12d84cf012a103c02882828207001c32888db0991001e326825b0cb6001c7088102820f00142f682f48207040c3268007135606f2081c64d04b6001c40c8345135628f431f8a0f1a95001e284825b000e33ac73c83cf204d001e35582df0c9a096c32d8103120e001c4d98a3d0c7e2822003c64d0d56196c08183c1120e142c1d2814504b6133c0bd816b09fa34fc816800706662c0c10282810b7a27441148005092d001e25b83a50d560b9c172825b09fe04dc1948007020e37dc862819f04820e342ec81a112da029c19f85ed007616c418a41a1860e415c810835520dd067e13a8bc682d7196c355864d0206241c172802d05ce1944343825b099e065459a82812512031c57e80c31c1649242c1410384b606f40b58195020505ae35581bd04b634fc80385bd020707043e280bb0205051618d81218d0e393a055c4cf09fa142412d8097204e02ac8f087c5143a11fa081c63f050103de482925500662d2a079c0bb18f9026e4cc809b14f2045453140cb8c0a3632058c6031a6d02be6ab8c6b06f232ba043cc89083a2ed203ec7a30d8d002e35686a713560d9470781bd04b601f42bc850f010e02bc268800906720f2c67180f325b603dc005823504520ccc71c86b10681002e35686a713560d940de80af09a20ce403e83cb01e6383c67180f70012212c043850f0af21c049318ab9044e002c2e8816b116a00142e78202815f1ab435389ab00fa07dc1b281bd0af21f8c0a284c8810f0d9435686a7135606f403e85790fc61c0470786b30396196c1b8839f033e1b04057839b0012457405b814518be021c13282b909a6048499f8e390f720c5c065831f0162117c44f40878cb61354173906905ce4b94171820e80fb1ab435389ab06ca1c04707807d07961ab435389ab06ca06f42bc808681bf177418440d59e0a09fa043c3650d5a1a9c4d580871c1e1c0403e81bd18be051428786ad0d4e1ce435981cb04b6266c90c8c9711ea058406f810301aa043c21d8b9082073cb4215902881bf05840c092710e8a2e445d18bbb0fb639c2065c6ad0d4e26ac1b281450a1e266c065850f09f602c44cd40cb890231544878cf2810f1ab435389ab06ca201a03ecaad257a037c777400b84b6069c69f86ad0d4e26ac1e28e0f0d12065c0118701034214fc0e5856903ce07d43f18235044e09944fe8ceb0206478406590d5057a1ef428e8009073e4b6c3119307089e002c2fe883d1ee621b49338c90801738e403e85cf102606bc24c829b0d72002c4b78086834f13240d0c6ad01e901a64d98068833b02645d6419b80aa1112067cc5b01ae033c77b4199879a06f20cbc09906a5060e1a480990a1602820bec3dd080d00be29d9260805700bc015416d80a62f020b5c0c50e31041e44281068267196c0d0412d821e0602095cce70c6645b2086c0230d2103ee1c4817501f3077408289110ef503d60fb808d06d5039e1b48d3481c30e5479140c987ca054c7fa842f1fdd00c60a98f6280371a6c7ee400f9b520de466940098d421b3474c800f001219f4645871b0bf2186c1b88031013203840738b4f01ea006c32d84d10796338c5ba80f70b8a3d5471c815d08da11cc85d80c906de037c2f187e703ba03e42248023120903e604c80f90046095207cc09906de03e44cd8849021e157207cc45f09cd006e0738099056a00c429b801b1c16145a00dc01b001e002405980230d22205c89a87f90132039c74c80f50e36322c30d8c7b0bce037c6dd853716620ab45a780e10cfa1a842958bc910e638bc7bc8533050209fc23e86550b8a166c0ee83e70afe31e4178859d173d006e07a80e701c200c404c80091916186c36685f90e36003c74c86a101f24b540ae80c901be31ec4d780fb06720dbc8af802f0036251c1038a6100022c1c573830b164d03ee07a853701f214b422686cd0012322c30d8e99096a1c6c63d847d01ce003c5a7867d0d420ce42f18533003638bc40640f98062135c28b40f581ce00c4007875b105d039e3c0800881c302640048781166a0f2c0974031806208640044031801219f4007831280272b442ee8aca80171594208856280133a643668537002600240c492d50a62191426d800a801314dc004867f0c86004c2ef803101324bf4007857906a604bc3e980e107e614440728ce917f22e2450284b11549002600780091c6a383c31040318a1e0e2a009c0130e461b343408e990a6e00c4005849f0a6214b40c6863d0f7500c62ef80138062004c70c800f05fd004e018801301ce02ec05e86c5001e02641a985ed14b1039e0079275001e38d432292d5037206343668e350c6e1eea009ce4901be1b3429b88eb0d921914151852d093e004a018c00f0d9a14dc018852d0c8a178a018c0310d9a003c07a80e701ef3fec5ba40f5818e29aa073c031167614dc5e24031893e00c4310405b84222992009ce99155a004c07a92d48063127c36685370d42002432292d500b63e740b98031011a114202dc49f0012)) (q (ReplayFast.packedGroup 6 0x3b417c89570bfa254a076c54700e601b449084a708d60f9c959864b09f902ae73f88ec80d7012c4b1895100d62504265806f00e602642948bad0fca1d3434a8c7e80d701142858bad1a6a219c08a8dd28097012c0358990811722a446940899f9a25da035c6d30cae1a84035899512c223ec04488dd0132022c499850b0005022e037806d118a1a54246878b1b2a2242044c06f00e20b641c283610f0e1d34881883305b62524022850b118a24cc8a38870809701bc03680990096232447f86950f161cac04488951af6061449c810516ea022c32d853921ca22aa045c60512d6181c1fc8928811302244b585fd130902261b386cf10a5012e04c88c50096319c04580891e3e2332044c04b18ce0224045867500de1a543c5872b0c0a04b4435884d11be0b02045c0890cea01b44548605212e21aa044c6750c0a425c446404b8cae1b3c24688910d4201bc02585391c8a211c44d8ef90259012e037806d0112061402587488113045c499404b8f9e440c88a82ef0c6613a478f88d0804b001c285804b000e00943d380ab0a8e096c07681a3012e1322012c0250156151c12d80ed0346022c26792fb000e18441e68059077e0e4a012c0ab0a8e096c07681a30116025c26792fb000e0f2c7d78089004a18441e68392804b022400387a70a8e03b4055825b0346025c284850b004a12dc1a681068097065c0af804a81db0094003810301da0e72081c12101db040c055825b099e26c4093811f01da04a416281248253399417b40ed8a12151c27d80ab0362048c25b825b099e26c408f850b1cca03b40948db514cd04a673284fb025238e4284854709f606c409184b70a1603b425741298206049c08f850b099e096c05589b1000e196c18c90fb006a0ba48a980ec824b001c12d84cf0cb61a0c6f282e9039e3b92091c09702521d9a090c4fb024e04142858025000e065c0598a5520da3d642138c9f1a1a2fe45208b888207001c26786410b2103b625085ec8157062426792fb01560fdc69f80890a1614240038be1004a03b45f084eb1c9d03b625b85ed000a38e422480ed10d2462440f873b1b06479468f40ed896e25b47be901702a6293a055c089099e4bec05582c501da10140fb818b152103b605584cf1c2e4bea055c089058a02242678dc5012e01dc012800704b63b6c00e8c93006a05c40558deb00fd02ae12d8097003a3b6c0d8865b04ba37ac06383b71799022600380b30a16065c012839d14aa3a9c025c50b0a12285c012c50b000e1a7c12d802501661b3c40c873903ee001c01280b30d3e096c7df402581ee1a7c12d8ec50d9e2064284867f099e196c0f4825b247e282200ecc470509001e00e804b0a16001c34384cf0cb6009404480ab05c20d1478f85ed01d9022600e8103046a009400e804b0a16001c34384cf0cb6048404482e08243040c01c8547003a012c0038687099e196c28492fb204e45ac4918195120608c409083e107c6189426f4121a3720482081c039004a007402580070d0e133c32d815f0f6a43641708f010a1246e4081892302431e942578c028207012c012850b0bd903b6081810680733b140128045007202ae1a2815e8073007402580070d0e133c32d87b505c21d5400e825b099e13f407686ab0071009600e81f50442133c003865b004a1a1c00e90d902421514091814913760cf41d880ab0cb61a1c0038149067a15144dd83b11d8902ae0a48545000e047c40080aa824700940908545000e2ad42848e5a8243012c2644039868a0b1428a83d0804b007426786490d0e057c01283210a0d009611a85d2803b0074012850b01da1ce492a402589ee096c01c8ab704b639cc025865b02420efc01281790d690096012804f000e1a1c267865b0d460cec0a480070d46465c3da4121807200945f2829d0fd100e600e804b04b6133c01c86a509fa056409083bf114504861628285077e057c1dc807e8073009412d801d0096142c739803904fa0b7400387b50b861a1c267865b01da103c19d8237137500e612d8e73004a001c3da85c3099e196c61b804b0a16007401c8ab5081e0b7201cc6870292489419e40258096142c2f6804b1c72009400e80ed099e196c34380391a7e012c00387b50b2607645f284771876096c40c85090332085201cc04b0a160222012c25b000e0074284804b0d0e133c32d803925f613f43528e390f6a048c012801f05424a2439840398096142c0038039011300142f740398d0e196c18087b4804b012c00386870cb61ed418084ae803b048427d804b0a16009400e864902be17bc19092330009007604481490d0e096c267865b003a151457d816b0071007600e830281130094284804b011204948dc84b714cd0496284804b000e1a1c32d8125012e0a4422a86db1c710496343825b099e196c5f28285053a4a240af83c90f89022609285470292012c0038687099e196c3508cc119ae14b41e58f01031e07645f24025811204940a2823704b6009414241458292096c739804b0a16001c267865b02be1bdc2f640898096142c044814505ba05ae2a28b1e828b052401c40898a722bea025c007001a1ed40fb825b1ce6012c0a4858b101214240f8858d050602240dd404b800e133c006809f03ee012c3bd8df30a164952025c007001a142412d81f70096142c34384cf0cb613e491a8db70b5e) (q (ReplayFast.packedGroup 6 0x44d47a182f080db07340368738839b00bc04c81a300463e541cb825b134e072c0dd81d28397150449b41bb8e361b3448b80090bce12d40478c5f03d901b60ee806c834f1b3404641a3805e02ca0d0c09900a5066634f81d50555054e08c802f24a904760a984ae823319d484b84c8817b3b342e3861480e73aac0398a9b1f6100be08c86cf01ea3c7c017404d8d123ed40b6402f8332229c08c802f0d9e1a7c4a383b511e500be4538119009a00bc32c811d0332137405e87f3136d02f624f81ba809b0664026876d09b9013608e8119114e11a434480bd009a146a05ec11d0d9e046405e80bb0b122dca0ccc119114e11a40178f1f033207740d34199813201a40cc404d8cb2026434f80e5009a07ac8df84f323b5066605c809903463d1c0d34069942203942a2877b07f201a208ec099005e1a0405c865f0d16205c12386430232067c5c6819903ba0414072811c8333205c12386810c86046404c819f114e077423482f90b5a0f9c0d041199ef23c7c0e58199013202e4434802f0d121b3c363867f0d2220543eb8d83023228fc6b590a51aa906660cc8f1f039639240e692a709ba0bf426441cd83320d9c7e141cb836a066604c8f1f10d20664344800502322b2c04c80530d22205c89a8e8d147d0726434868900a60464565885f147d06664b487fd1ef202643678f1f10d21a7c1b289b7103206620e1c6890bd906ee04c869f098247d20ccc73903ba06620d4c0090a3106665c58b7b037500be0d4802f033213220dfc0b90e72077471881bb86fe3082017c6cf0a764394442863d0c6e00bc29786c718d236c41648e2d05fa21ca0d4c1991ef1069e04c819e83471a2457a868b102e205489a81a307ce067c833816d1f2e06a40ee8523034d06a6300835f1fe1069e64881971ab9068e3458817048e0686344906702da068494b860115a50686344906702da4a5c52f419f8d120eec0b6419983321a24004851a83331b3c32c848d0d1200247288518832f19bc261419586ea05c20c9cf151e121ae478841918d3e0d2428780a0831f0cc44eb80e48317088496d93068313180464841858a8200342d3404b80961b820bcc04b223905c6025916282d7012c8b241598a32001c28d41278d6e049a0a9c69b07e5052694484e104b9050e184850d024e050c6a28fcd028b10546b34129825230646bf8099145e2e9c0938d6b0d9619d434f81451972220439b8d2f226a3a3488a8893158a04140ee89ab05f20cda0a2c1271ad6050e30e8d7e825335fc09386271ad5049e04c8ba70612049c69783ed145e435c1698c76824f16546bf869f12b2143c0c1850b1a9228bc60c8d7f01322e9c2588ac50d961a7c4d58b8c824b2b14090cf0d1a5d047e59986051ad504462fe8d76820f1a3440b913502220bc40a1810682231a3440b913507122a247868c60820f02e43468817226a0e2463a85ff18b1040e05d80bd197504061b583fd0fd60392045c1150da9022628287ee80e73aac3858267206101c67668ecf0da60d941628a5913c2085c120406d96f62b8a01fc105007d012e036804b0d2202e4025406f813205b2036c8fb0132205c3c2869500a6012e025890b00e201b40378099113101be044804b037a01b403889910112143c286808b113901b64388099118a01cc037806d021e05fc3a4872b22061e8413682f080e70224448407180e626544c886cb0cea0404038804b11c2351c3a38736820301c4044887c80e30224039810100e2225c04c88790d2a1e144c886cb0cea1cda038c073132201bc0388d470e8a386c34a835d06e2386404c88ca82030224025806f10fe026445686950f161cac096885480e72604025807300de01c447d8dfb121501ce03980710f121ca42fe892d12ee0404462810311f504064c8810112cd040e4b3899100de01c496e81dd03ad040610092dc81132644025808881db045452040ab822a34d2044c90b011223ec1bc806f00e20d743c2879d242902264ca80890cea1b2c055903b01da21bc1588c7b197903b6365867501120ac4076806d00e23864437839b06923ea2055c0890d9619d4037807300e202ac158901c8157022405580ed8d961a7c32b819103261ad2055c6cb0cea01cc036807105623eb2044c089130200cc77a4089924a17fc4c0404b809602244c8408b80de01b443a8847114204046bd4089808a143c04488b710b606d4441810f01da239a044c0450a1a022404581b510f1022e28680450112022c0da8840811714340228089022a03b40da887c811302243a491030f9e022c08b884e8117275475c88ba811301bc0368d7b030a01ae08889d4809701ac0258991013202ac081808b10b6142c4308309082a0222045c103118a01cc03781070a5218bc851852700da047c289894f1bfa3c7c0458886823f01cc038850b1276137447386090d2a1e2439485fb125d041e3f2874d0d2a3f344bb810711d2142c4734107882a238a081c06f00e601c4667894d1ba61f841f3872902062754088887906ce041c459854912622eec34f85fd119622fc49682fb12ed041e039806f129a0fa4457410380e601bc66787e50e9a1f7c3e78bff0d2a2142055c8bd10c602ac49f850b1256045447680ed9bbe1a52055c863117a1b4c0378071015624ac48a88ed0d2a075c3c387890f160774881871f0e5605d409681051112) (ReplayFast.packedGroup 6 0x15240d8812280870fb41844003945e0c2400180c91af9000e56280e7021e014c2b482bb010a000c774835b15621a3c42f926724ca077440b881f05aa0b5c13187470e6a056c0aa804300ba06ac0bf816f0e7a471c025840d028d000e0018cb8810b014c2b482bb158a039c08786e70bc2043489c8817103e1d1c89a86050baa1cd408481dd03c2098c0ad815500be061c0c08085034a16ac38240c981ce014c28780f9013204bc2868003020e1a6c08f8d2b01161ccc0aa815b026e0d2460582d11e560f9c21883870191047e001809900a6143c09780e701f2041c092805d0692047c3998155028204ec09f8c0514f639fc4e78f170faa0b5439f818102de1cf4206804a824b000c04c80530a1e04bc07380f9020e1a6c368815b0e66347408fc0f9226a445412389cf1809041e1c38f7e80d30dcc5de4053800602646b28cb9174e2b1463b80531afa3c34697806903ba1ce406d811f1ad6097c373810d000e207c4108d490e761d3c18485f30ade0eac1d785550aa212a40ca40db81724c1417c406985a60e24176874b06e620840868c1880a702645d38c77000632e4562812906f231245174003971a04440348053000635f40178d7f01b6008c0924053800635f402981850e7207740178d7f0cc2036c0118106824b31c45608d3117dd014e6b280530ad2000c6be802f0426036c0018d7d004600bc6bf8661097d01a600181a11af9014e0018d7d0132014c06d8125000e047c0018d7d005e35fc33080db0046026408381dd00d21ce2092c003024a35f2001c0db0da6039c0018a83061231dc5628d2f138235aa090c08b0fe1000e06d850b00060d1c3698a831e3e25641098eb10305000e04c8ba701b6143c18481430d6e1b4c54181210c2e031404c812f0a1a0d1c07c8e0d1fc6000c21a8d2f1116270447741218132275451689ed142627044d240f9821e045455540db81b603e46be86e71ad503e606d8d7d01ce306456280b901ae0482073c099174d036e04c8ba701b614346a48a2f01ce2d9460c40e781b6143c69740db81b6142c33c8099145e2e9c07390971ad5039e1848c191a5e0b441f690d681b7352406d8d7f024e19d41848fcd212e051206dc09901ce036c5ac89d5028229d45b440db81ce036c517810f14f62c3c54440db81b6277488a8773216239044f640db861203e420a80da81f312c46f687f1226a05d45e740e781322eb455f8c1514560b4474687730efa039c63f40db9f9a2b0a05fc15b01161cca01ec30903be036c05f803d0cb2195c32d81d51baa36f40eb8dcd03ca08f46dc85ed038a16c498486df0ebe36ac60b84091ba212241ec80f883cb075405f8dd508524a120ebc0bf03aa108c6ea41d5817e10ac0ea84271d85075605f842b085a3b5c0ea82351d59075632c8657017e3b5c2f685b101b639d40ef865b1cba4c2c36f875f1bf2305c2048ecb07b2123c07cc51709fe108206dc0bf01b6075c07c81d483c717f40f240f9845e03e418440db83ae036a0efc0bf007a3a746e181d988560c220ebc0a9017e37540d7c4290611036e6ee822f1b8d02fe32b865b1e6102a6216830880db109c184403da61e036c05482cb045608b4759885700da0b0c6e382251ca600f405f85b109fe18ec5d7831523aa3ab206dc06d0c7618dc18481af0182036c0ec41af8c5a02a205fc6370d520ea2054c06d017e25cc054822d01b602a40d78308815302fc03680a903ae0c243fa8eb31d5a10cc6e340a992e618ec31b80e30152485c16640bf83ae01b435481df017e0afc71586190741077e0ef81d70fe9077e03686a90bf2075c7528657016629520ebc06d0c7618dc110830903ae07662e981af846e06ba0ebc6af0cb2196c07180db018224dc25d40db8c7618dc05485d680db01b432b86590bd901b632c865700da268403680db03b2195c06281d683b3195c32c800483af22d477040db8cae196c03686370d5219746a0816d19a62204527406d8cb601b432c865d0172031477081d704e20a7473181d903b624741838eb30c0617f45dd81df04560d1473d8ddd053246ac3ab921f0dfa37fc13980da83b736443058d9883b319646c685fd1b35075e32d806d01720314770829701723a3c2f8865d17762cb452441d593b60c220d7cdc701f310ac75640e78cd60e1488940d79c6203e446a406d83460434410874f103e1cec073806d005e04c46548d35017234f469c86010cc60eac4a1828d061245042b781af0916035c0b84131826202640ea898700a5075605c809906d2014a0e9c10d102e44d402983890b1d073e04c88d881cf1a2404c816d061201b401781a302060434410874f103e1cec05c8131039e039c7868ca90ada0eac1d7856f035e0a3425484a51a7a18040b841cf81722b4c30080590ff5024e0498206839b2c943028d3683130624582413181320134033810381321a240b68f73165a2162036c06d039a068c34f85430d9a3e7471c806d0132073434f85430d9a3e74004810306da0cb42008131012e37da081c69f00da150c36681cd1f3a1a2404c836d039e040c2f385ed1f2a257425741cf8a8645fa0e6c09900da3ed40408adc80db073c366802f039a026434f806d06de251a0e7c1a3021a205c04c81cd00a6073c78d860509da2c920e7c6891ced01b603681cd082d01b604c81cd0e720774036810d102e)))) (q (q (ReplayFast.packedGroup 6 0x15ec0238011003e008c00b82350015005e01f802f070e005c02bc2150611005e00b801f03ee070a00bc0470022007c0fa8099007e26cc2a280631e7e33ac01c81f72556079c02b801700f208a43428f21237a06ec96d83710171018e023801f03ce07d401f8011007207dc114815f255602644d986890bda25a45f382ad01ea019202bc229002200fc34486eb049a17b200fc0470022018c00f806700461a242f6800b8bde002c40c401f808e018c008803f013225a400f8057136633aa02bc0470022007c32980630046103c0828074803f004403189690d12021c04a8159008e15141fd801f007e3a2402b84d1026a4b52043c04700221a240ac8099007e26cc031802f00fe0884342810d102a00e407d82f70266000c0bb81bb010e02e431480af0a06040a07dc04700221a240ac8099007e018c017807f04421a1401c81bb01ea062c05c80af0cca03ec081c80f159903ee02380110d12056401f84d5037600e4017806300fe1a1411080f5031602e4057810d102a140c96a8002817301fc08688150046011c05c83cb0006140c07d40f5807e00bc90681b8817300bc03f8cc4810f01fc07d810d102a026403f86650a06021a033c57b008e004401f80392555018e0238011007e00e434480f50af6146201fc1030c0202e40338011021a205c3c29135005e026403f810900c62ddc01f8b0c80c702e40848f7900ce011c0088023013211e40314109817201fc6434103817201fc6c840fb90ee354a06ec1db1b19035e26880028173019c02380110046026406b83f903ba07ac0fe8017020a3b24031407580fe011c04c8c871d2e018a033c4c900ce229a01bc04701321a2407d402f8022043440b9135005e011c04c8689031203747bc402f802202e40238007004600bc04c807f00ea077401b88f1118246cc4b84037868a011c003809902be00da03ac34506ca0b1404c8075006e1904326827d0de60cd205cc3451401011e09880b90342011c74b8c62808f011c08180670203026415a40fb8312037607d816c81af04041b58a111096063a063cb75000501fe3c181a1123a043440b8785226a2d142fe807f007e324203fc07f0b2a21b203fc5fd034224740868817168a01fc00384ed1a7901fe2fe8d5d123a031c086807f0bfa207c39d8821168a32443b788fd06ca049c6f68d86818f13fc03f8689035221ea03fc1a1123a043440b9135102a000c2238389018e165c03f40c7818e24745a2800706ed031e48e810d102e000c1238309221e183a00bc545249e005a056c129000502462968002811f0f2c001407f8cca1072029c3e90611007600e8367058a09f458182850122102c12f845702be18e414586a1074a0ee42de807f02ce49245a09273011d00760af86a103ee0ee403f8309003a0a441df86da803b0b141b3807f0d4206d400e8281015a37ac0638dc100a64922047c48502d5013632689f31d0500f608b8bea805b150406b4009801219d484b804d0da249da004c04d0cea23ac286850f005a002404c869f0da2023c1a88fcd007a03740848f3d043903762b9886f167615e40db8009229a11ec08c408f8da219d493b804d86922cec02686f10b82143433a857906121b4454186f30dda0472026c50d0cea23ac368850f005a002404c869f009a0d2454186f3065a4b440928325043901362bc811d061100b62bc802d0d3e002428686750a1e04dc18486d10ae6013408e81f7011b100402a832d027100b604782c7011e15cc01686750da21b1c06e83b506da383a016c3090a1e1b4409f8019005a023420184bb0239023604681ca827f19d4368807c8027004c184408f811e19d413f850d0a1e21bc004869f027d037634f8d20811f0c2404785710a1a150429f8155028d023e047850f0a1a055406e814882ab002433a86d10bd6279402c803d04790526184814788020472047c40b011e012c0dc41458a1e236206ec0dd049e12ea01fc38902ea077401f41438012000a01ec03d033104fe01e8148827700f40cd4137807a0eca094c03d0919049e01e82f2824b00f41d64123807a136208fc03d1231044601e8dc8821700f42e44109807a4b8a083c03d25f103e601e90c081cb00f453740db807a46fa06bc03d1e49013601e827a809700f48724033807a1ad200ac03d0ca9004600a8099002207740fb819e802b00441b58015006603941448fcb13ad00ce008836b002a00cc023c09900990056008836b002a02e4344809902da036c06b8bd8802b026400a868902da2acc603885f1435005604c801101720dac22c89110346417c345881d0e42205c3ff868902da0da45698a8115a22b641688e3111aa16141be860b100a30c4023810b1d16071426384c5009600543b28601131617ea073c53b0005004605980111ef100960b08bea8023004402281c880230044344851b004a1462008c1b501ce21a401780b90022309456682d10cce1dd40878a42802300f405c836501ce03e41798003020e1e6c46a8817021e1e1400889ec820f00f407380f906ca041c17980030a823c944348bd302c24bca083c869037d03e605c886914fa2b24168879b102e2054858803d0f0a19841b282f31516000c7458e25070a4bfc2fb851e81cf21a40228bb081930fcc18440038222000a042c2d106f60bb2001cd6b0006021459980331f1d021612f8b8c80a7) (q (ReplayFast.packedGroup 6 0x2acc1698043056a3caa026c04d003a21b2026cfbb000500f60258118803b000c1b3801d023227c4369869f095a3de2010c6690cd6356200ec02d00420194028806d18c60194010803d00a200b4036801d1a2202c43d88002803b000c33d802d06ce1b4c00e8d3d164a1814125804d1a6d01460018021007a19ec0da83670da627b4028801d149226f4302824b147e013602684ac80a328340168a1b014e014c2b787f1048e0142032ca51193200b46a1800300ca0182010c1b518fe06d401081b5146d00860018061005a34d4369801f00ce0082036c00300c21b4c08a801f0eee0082032c6d3022a007c4ce80218042022201ec06514a20194016803d1a8601840368071822a010c795406d85a60b445ee403d8006019401e85eb000600b403086d3184a34dc87880ac80cb00f40da802d00da01bc0388d3700c2022c3f88d830ada1534032407180da00b40da80610c0a01943ae807100ce3a140578c0680e32c14301801d18b901be2f5800280db000c01e85eb1ee500f6001803d06ce01c44988549114d019e0308099005a00fc4ce8d3480571b64015406580061b4c056401d80061b4c00e80f880c73f34001406180c200b400d851280c3000c04c8679212e2112028c003013200b436984ef08e202b415a40478a9a03d2022c0030cf2141a01fc0ab175900f600186411dbd00b60018351000600f427b84fb005a143c369803f06ca011402388191b6e4b9487086ef001a439c04340478146000a022c045000500fe001803f008b00b428789d2807f00b4022803f00c626f4572810f14bd00fe001802d008a00fc3d8806300a2011c0304063807a13ec0858fdc80a33c6c565403f800600f427d802d008a00fc02885eb07f201e456e810f11c90146001803f008a001c7e6802d00a22edc0868ba080a318146118acb09623552023c10f0c0a2ec201fc03d007e0fe4030403f800600b47e6803d09e2143c51e80a70dc600fc34985eb0276200c111923f047100fe001802d0a1e28f47e6923f14b100f6001802d0a1e274c001803d0d36032201ec003005a143c91f8003005a143c51e8fcd06a23b3452c4039835e07640948f74806b01b47be402d8006151c1b38931005a1a6c0af402d8006151c1b386d310523b7a011c0e71c89007e08a80be802f000c01a82fa8027000c3788d9f1992356448f8c8c801f17a4001c09900061adc0b6800f00a1000e00180070a32005c0118047034e007a008c66b0d7e1564047400f8036000c0038518801b035c009400b81ce0422001c01f002e01bc00880650072000c549803e8007019c001801101ce00fc07a80650072027c00781330079000e011809902da027c023800d005a018c04c816d0022019401c8067007e49fc292877901ce03d4395800302ba04b40054067807e00440338039013205b403f8e86813f146c0058039007e04544ce8142812b04c448986c681130d9c07d80328097039c0254087811201d60ec84cc80a3004404340078a16001c00b402f9e1e02a47fa40078a16001c6f9801e800f001c028802f1f960fe403a8f8b21f603c409f4075800e04dc375802f07f2142c26785a10bb608d40af809f012a031403a82290256009a017c50b005e07dc003c0070272378409fc6431c9d04e6285801e826f142c00840078b6a142c0038022812341d40368f5e810f0bac0434089812241ea01bc0890005006e00d8023003600da095c06d20f103fe77e81d91f8902ce05983ea80f303fc7f0401b836a143c04c812f06a201e407f8fe10af2006c085c1d91e0d03fe0548f0680f306d404c82b5008a143c0da8078813b3edc830826b2069024683f8521204100d601a8fcd037900d602c85470cee0fe41fb83ff10ae17644f48e9b15e2336401a84fb012203fc04e86ad12b5024608586a312b5001604880051f9a478207bc0a91ed5024600b83f9000a0164017401381ee0242002c013026e257c00240df8aa60dec0954013826e12dc2a2895f106a04e418384a30bb2037c3698edf06a213c4285882902a219d409f8367018a38240488013099615640a387170ad627b20a3c9831035037e09b895f01be051c0a48139026e257c704866d096e151441a84a309e2142c09f8091099615643d4916d146d052609c830703f5051e09b895f01be04e41b8837b1c32382206fccc901be330a09fcd5901be355209cc137027e257c61180df027104fe09b88570bb2142c04c8d1d069212dc35183f9014104e661485d91d9a478209bc50f000a0fe400f41358a2e1b4428b82930d3904ce0ae8002826303d4001412988460c22093c4a906110496217830880bf017c184405d80ba0c2208ec4250611043620a8308800714bc00141098a62000a081c535000503ee29e800281ef14e400140f589ae000a067c6a1000502060408e0481730acc06740a38d3e028a059c595029d02be2a68b7e8017002c527400f8016003a04ac00b1b39021e0058a7680ff002c4d740798016095203ac00b1169019e0058d6080cb002c56b406380163622023c00b1b5100fe0058c968073002c6a040378016007c0c28904805f002c591402380162d2a00fc00b24a9005e0058904802303dc005c02f016600440868817226a002c01b4011805e01fc08688210e9e002c04c876b03a609b459e400b80160a9439c400b808e00fc00880392556) (ReplayFast.packedGroup 6 0x1cc02e8099008203840388713019101c600a86b703b204dc874820b0d723d92030c4b70b0d009601280bd015e01cc02e813b02690096030810d1b32017404e8d63004a0fbc0038070813b362c25b91cf002901c6039805d0a92025c070813b09063a7c941832d1b82088c033c125047101860398a4700c201cc04c80671856363c5dc82d1013a356400380711a7502765348c8e80cf01840398067000e35646148a691919019e03080731a7202645db80bd015e2202030c05d00c2027405e869f0c0a180c033801d01f2028a049c2d106f644ac871823b0f6d01ce264800f00ba01cc049809580b60c140928eda8127038400780a70126025406b829f0ba1029e05d81190127003c04c82410486086c049409b81c2005203fc0e3012901ce02e801c808f01742894045808e0112035c4b7014e005202ec05d007a0264039809b00d6008c06c8099007a01cc097800300fe082a04dc06b013200f4039812f00063f6403fd155028501ae04c8003007a01cc004812f021615e400a4009874e026c1bd811f001201ac0554073807a008c00180b501320174099807f029a01bc941840101f24b442bc80e5002a3af40a9814f02aa08b4374807301f9055604c80b5000615e400a814d00de008c02e807f026600f4941840101f24b4475e8153029e06cc11c80d704b20764013415393be1e8c3d6414f83b23d620a6c57900ad01fe2bc80c880bb00f402e401380263612020d155008100ee01d8a8500fd02a62a585591b1500ae03781eb0055016e058800f15e100d602d811d0069016e7b880a92131006e59e80f91a3d004e00d80128013006c02d40038012000a0a2c145000505260c88002828f006c1a14143803606e209fc01b070d04ee00d916a82732a7400140d18036034209bc01b06c504d600d81568267006c0b141318432000a096c5e5000504ae00d89788253006c2ab412580361f12090c01b09e9047e00d82108237006c7074119803615f208bca830005043e00d888e8213006c38041078036178a080c617000503f600d8aea81f7006c32340f5a076000a078c01b204d03ae59d800281d3230c00140e79c32000a070c01b23c1036e378800281af006c41340bf8dea000a05ec6cb000502d63688002816719ec00140b18cee000a057c675000502b600d8cb48157006c65440a38036328a04fc01b0739027600d8cc2812b006c1664091803627e2044c01b13e9020e00d8b7c80ff006c5c0407980363332036c01b17e101a634d800280cf006c588406380362fa2030c01b19a9017e34b800280a31a64001404d9aae15346a6402f80060054017869b1fe900be2ec802e8083006c0e0403b80362d448d7403780060d245f08036802b006c0018015013201347ee8051007606f4286805d01b100ee001803b008217ac01d801500a241d405987670b99010683a811d210100ee028804d1fba3d7c01d80031ebe05ec757801500ae1a5c2f5840108b203940208fb680bb000c28685e902690146064800300360144287800709c601347ee801509ee015c34b86931ebe00ec0de817b00c2043451a89f700ba4084074811b0e3a059439280b50dfe017c804870700d205a202fc01b037a409c8b589231d5e005404c805e80c3006c0de902702f645ac4918fdd0076001c2718099002a3abc02e902101d2046c38e81650e4a1bfc075900900bf4ccc4cf811f20c20db40e890cd206901767578033831a00ca028c00f00ad013604c8eaf00ae0324025c7d300961c4a00ac0991d5e005412980910fa61c4c02b804b80061a4c2cf80da802b000c00d80150a1a45ac4918c7b1f6e1f148308007003a05ec33c8f5f00ba017c75785050122015c34b80290802116407c80830276041c3848705206a027482b87511be2071c0f182508053000c2f58056802b006c0018eaf029a054401480fd05ce19ec00a804b0a1e06f402b89d70305012e001867b1d5e0b9c00a851313d602442cf832c807b143c001402d803632a404c802d17320ad44588c62805b000c01680091a8500b601684ff0a2500b6696802580363e1400140238a1a000a00fc349000500760de801b80060d44001803d005a006c0318025003a018404c86d3025e432c2f582b5003e2acc5658ad115022b6430280430cd216041688a5f1c1a3f6c31a8401098a008a00fc0030da6006c01690cb0bd600f4030804d147e34dc6c18c2300960b4400f81251f3d0136016860f008617f4524802d0132007415a84ef0faa1d2c030803d0db9012e03081210add00f600187b1007a111c643403d8006026400e802d025e00f40268fdd0f620144706806102ea1de439a872d00ce01b47ed84ef0c0a10040258023164901b60168043024a056c50d406780c200b469b8a3f03fe0196092801e809b000c3d8802d003a073a01ec579003a274a012c0030de217ac0a9803d005a00940e6404b80c200b446b8a1a807b000c030804d0de2176408b8e81007a18c431982cf05a61d74274861501c21f443048209017a1c842df8c8c807b000c030804d022e1bc47cf82ef00861dcc3bc8e1b0e5a217489880e70bd6000c33a80610da6321c04a8d54804b000c012845902310096001803d000619d47378371004a018478f875d00ca210a012c065009a00b40308c631a2200940254065805a0074080405180c202640168a8d1596))) (q (ReplayFast.packedGroup 6 0xb443df8cfb0cda447c0078499001a0c447e3830f027a34b414c80850046071401f8179024e2ef2006c005000e000408a89350155002e0028001000e045400180fa8003002c00180011786020c5db866d001e45dc5b6400b802a2d82003c007002a02645b080050132001c5cc800b0046026400a800700062eec01d8bc316ae00340a091310f9642c43be86bd061a18244328964801b002c0118099000e2e82005c0070132020400e40078016001c00a806c8017002c4588007002a2f62005c0070006005461a4007800a001c05582d11e560f9c09480e9021d001e52080050006350c88a87790e5a1cec16889cf1e56000c0038023001603b46c5400b80ca15ba003c00301da358a002c005000702bc0018015020d001600a8007013e00142b480110276004c004800b0aa61534047800d1af20342009c0050ad200742a38011013e000c009800b0a96033c019808e801700240054013800a02640038011000202b46ac8a29182631bc5d283ab05b219c43b087710fb21e743d082ed02ba083408987850e76023c1ac856d04d2147a008c001000e051a005c0f721250016002803d0241001601e80071a9e004c01e8c7f013e02646c58bad001200140058105018e02a4846811d2125002e5f5817502ba1dcc8588010800b13dc0029093015214040059010802700f40ce803d236a31fc04f80091b16004c00b80a9212606bc847401798fe023c0ae85f48027018c0448bfb0ce6023c4e2877e801f003c00a860b1859003e007860b08c1003e007860b00f1003e30585b10d6e003c0098a4901be451c4c1803d052d003e881800e802729246ae9147000e0a5a007c37b0f3e0eaa005c03700150026034800a800701440054001801e002c00f80190212007400183a3027e02c401e80170026100475e832d0236008c02d8151001240e4000804f05ed000604680008013002c0588019003a046c0018109106100060058003003e026431180d5025e095c00d8009000200bc07f89bf03b2064a00dc12f106e265c7f58fe71faa3f0424c828f035a02e40b84013803204fc0094019803600642bc80128033002c00d8579007a005c02880192506100407c8097011a2f5a00dc019012a005c26440199ef2005e09c800a802b007c0054013801601a401c80348017004c06d806f002a006c0098017001608e419580e6802b004c00b80b3003600c400c832d2506005434f8111064e039a005c013017a005c059800b002a01f200dc01301d6005c009801b02620e6400586208037004c00b800b017e28e4199400b802603d400d803100321004005801301d6127407a8086803700c400c832d0802004c05e869f02e603e47bc4019802a004c00b8099000e052200ac0310026000c03b801900f602dc06084bd005205f401540138042005c00980b5022e2c7404c8013002e00f405a8117002a2364012401582be004c05a80170202008400a81170132012422c8023016a0264013801b137a2cac5a18581022a2c1497481970ee5009e06580230c0a04346aa4021802e004c05a8117013200840a28025802600f404c812f0216026a010c015002e004c05a8117004a010c0138ea90041009e01e80b50802057c07c4025802602d400b8101018a005408b803d0046037475a80f9080241e40298d1b021a344a00ac013007a00540168013016a005c080803d022e031414b8eb5004303e42644015802602d400b803d022e0732009c01700260884007891b22d2005c05993188027007400a8013000e038406480570042169419640218132032402b85cb0b4a015494180c3040d0056012815f013200540258030802b0054783805f1e6a057c0098007013201bc00e806101f20084033822d04f23d447a4826115c234e408a89b88043005401082390256009a010c0151e6a004c0038099045a3d4413c8f4904c226f4592811515c900560ec809a802700840af80150026165400b80990142010403b807b00e9008628980130b2a005c04c84b702be151472d80a080270084022810d00de004a010cd631ab202b40108d5d0c1645dc6364045802e026402080f101423ac4054804c8083144c00b8099019e023c03b80a08057021c0814017802e0544015803181c20322015c017000e00a4196814a805301bc012c0e100ad005e00b84ff004a01bc02e802b0b1243ec014895f0a2500a601480248057009401581f700de017402b80f3006100ae012806f12223d3c3154017804a005c056802b122201c2018c07f14b100ae01281f70252005e012806f0056162487d805d00822eac00b84fb00d640340188fe080830094015891103d601bc096858901a61a8c058805d008e03c409186530a0d00ae04c802b1ab2001c0208a471a7230a40768bb68083009403780db1b3d00ae012806f01b601046b1802500de0174003802b008a01c4039813b01dd01ce06d824102560292038c02500de001c015862a808b009403781f70c550106334807101320094003805d0082278c6038b61183a022c0228e56808301bc1bd807301260102039c09900e62eb2049c06f01b6024c022898280e30094037809918222e84020860b1ab90106168837b1fbe106c11d8762804b01040488041004a017403889e3146e01141e14073808a44da038c05d0a26009402e80070082278c0488a371642289a020c0250d6e) (q (ReplayFast.packedGroup 1 0x1640fb82d106f6291c8eb80cd0ec60acc104823c800f000404840059ee6000604c8015000a001c00081150006350c0028001000e0454055800b180e) (ReplayFast.packedGroup 0 0x9000600047d240038002000c528809913aa001c002801513c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37260 : (runProg 6 (evenMask 217) (s37260,get4 s37260 0) p37260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h35 h46 h54 h56 h64 h68 h76 h79 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s37260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z7228 u28 28),(R u1 Z4 1)⟩,⟨Z908,(R (R Z4843 u76 76) u100 100),Z908,Z908⟩,⟨(R Z1759 u100 100),(R (R Z5461 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6100,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z268,Z4082,(R Z7761 u28 28),Z268⟩,⟨(R Z1126 u118 118),(R (R Z4963 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),(R Z5571 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3057 121),Z6452,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4418 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R Z5230 u93 93),Z1338,Z1338⟩,⟨(R u35 Z2207 35),(R Z5696 u100 100),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3357,(R Z6735 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1564,Z5351,Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z5837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z6883 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7357 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z4868 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R Z5495 u117 117),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6192,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z298,Z4219,(R Z7852 u111 111),Z298⟩,⟨(R u71 Z1163 71),(R (R Z4998 u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2024 u99 99) u111 111),(R Z5597 u100 100),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6524 u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z476,Z4523,Z476,Z476⟩,⟨Z1375,(R (R Z5265 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2310,(R (R Z5744 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3417,(R Z6756 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z696,(R Z4741 u76 76),Z696,Z696⟩,⟨(R Z1604 u79 79),(R (R Z5387 u56 56) u120 120),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2590,Z5868,Z2590,Z2590⟩,⟨Z3618,Z6920,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3975 u76 76),(R Z7588 u28 28),(R u1 Z40 1)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4892 u76 76),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1893,(R Z5514 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6264,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4292,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,Z5030,Z1210,Z1210⟩,⟨Z2083,(R Z5639 u117 117),Z2083,Z2083⟩,⟨Z3255,Z6600,Z3255,Z3255⟩⟩,⟨⟨Z503,Z4595,Z503,Z503⟩,⟨(R u84 Z1422 84),(R Z5303 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),(R (R Z5786 u56 56) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R Z6813 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4784 u76 76),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5415 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2640,(R Z5984 u68 68),Z2640,Z2640⟩,⟨Z3670,Z7044,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z4015 u76 76),(R Z7692 u28 28),(R (R Z162 u3 3) u20 20)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨Z1931,(R Z5543 u93 93),Z1931,Z1931⟩,⟨(R u57 Z3019 57),(R Z6392 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4371 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),Z5203,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2131,Z2131⟩,⟨Z3321,Z6710,Z3321,Z3321⟩⟩,⟨⟨Z609,(R (R Z4663 u56 56) u120 120),Z609,Z609⟩,⟨(R Z1473 u61 61),(R (R Z5324 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2423,(R (R Z5814 u56 56) u120 120),Z2423,Z2423⟩,⟨Z3517,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3517,Z3517⟩⟩,⟨⟨Z884,(R Z4808 u76 76),Z884,Z884⟩,⟨(R u65 Z1703 65),Z5432,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z6028 u68 68),Z2680,Z2680⟩,⟨Z3738,(R Z7135 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R Z7252 u28 28),(R u1 Z12 1)⟩,⟨Z917,(R Z4853 u76 76),Z917,Z917⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2825,Z6124,Z2825,Z2825⟩⟩,⟨⟨Z285,Z4091,(R Z7768 u28 28),Z285⟩,⟨(R u7 Z1132 7),(R Z4971 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5576 u93 93),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨Z3071,Z6472,Z3071,Z3071⟩⟩,⟨⟨Z446,(R (R Z4458 u56 56) u120 120),Z446,Z446⟩,⟨Z1358,(R Z5234 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3375,(R Z6739 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z679 80),(R Z4718 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1569,(R Z5361 u100 100),Z1569,Z1569⟩,⟨(R u121 Z2535 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,Z6888,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7383,(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),(R Z4875 u76 76),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u35 Z1824 35),(R (R Z5500 u56 56) u120 120),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u57 Z2939 57),Z6204,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4246,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5009 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2048,(R (R Z5614 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 Z3200 126),(R Z6540 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z486,Z4547,Z486,Z486⟩,⟨Z1381,(R Z5281 u117 117),Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5751 u56 56) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,(R (R Z6769 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4746 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5395,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),(R (R Z5872 u56 56) u120 120),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3642,(R Z6972 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3986 u76 76),(R (R Z7594 u28 28) u111 111),(R u1 Z44 1)⟩,⟨Z1027,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z1027,Z1027⟩,⟨Z1898,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6288,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4307,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,(R Z5043 u117 117),Z1222,Z1222⟩,⟨(R u57 Z2093 57),(R (R Z5644 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3261 u111 111),Z6628,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z535,(R (R Z4611 u56 56) u120 120),Z535,Z535⟩,⟨(R u84 Z1429 84),(R Z5309 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),(R (R Z5793 u56 56) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R (R Z6819 u28 28) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4788 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1649 80),(R Z5420 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2652,(R (R Z5992 u28 28) u68 68),Z2652,Z2652⟩,⟨Z3696,Z7083,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R Z4026 u76 76),(R Z7724 u111 111),(R (R Z166 u3 3) u20 20)⟩,⟨(R u54 Z1083 54),Z4944,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1943 54),(R Z5551 u93 93),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u57 Z3029 57),Z6408,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4387 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),Z5207,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z5677 u56 56) u100 100) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z6715 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z620,(R (R Z4684 u56 56) u120 120),Z620,Z620⟩,⟨(R u126 Z1544 126),(R Z5332 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2454,(R Z5824 u117 117),Z2454,Z2454⟩,⟨Z3545,(R Z6851 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4818 u76 76) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨(R u84 Z2701 84),Z6048,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3754,Z7143,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7263,(R u1 Z16 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z4859 u76 76),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u35 Z1770 35),(R (R Z5478 u56 56) u120 120),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2842,Z6148,Z2842,Z2842⟩⟩,⟨⟨Z290,(R (R Z4111 u56 56) u120 120),Z7789,Z290⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6488,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R Z4478 u100 100),Z453,Z453⟩,⟨(R Z1364 u28 28),(R (R Z5244 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5714 u56 56) u120 120),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3382,(R (R Z6745 u68 68) u111 111),Z3382,Z3382⟩⟩,⟨⟨Z686,(R (R Z4723 u56 56) u120 120),Z686,Z686⟩,⟨Z1579,Z5371,Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z6892,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7512 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z4881 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,(R Z5505 u117 117),Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6228,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4268 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5017 u117 117),Z1177,Z1177⟩,⟨(R Z2055 u56 56),Z5620,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z6560 u28 28) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4578 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1387,(R Z5288 u117 117),Z1387,Z1387⟩,⟨(R Z2345 u111 111),Z5766,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3432,(R (R Z6776 u68 68) u111 111),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z798 80),(R Z4750 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1633,(R (R Z5405 u56 56) u120 120),Z1633,Z1633⟩,⟨Z2613,(R Z5960 u68 68),Z2613,Z2613⟩,⟨Z3649,(R Z6982 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3995 u76 76) u93 93),(R Z7624 u111 111),(R u65 Z69 65)⟩,⟨Z1046,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1046,Z1046⟩,⟨(R Z1920 u117 117),(R (R Z5526 u93 93) u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6360,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4331,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R (R Z5048 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R Z5649 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),Z6668,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4623,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1438 84),(R Z5313 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2406,Z5802,Z2406,Z2406⟩,⟨Z3491,(R (R Z6829 u28 28) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),(R Z4794 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1654,(R Z5424 u93 93),Z1654,Z1654⟩,⟨(R Z2662 u99 99),(R Z6006 u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3712,Z7102,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7739 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4949 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1955,(R Z5560 u93 93),Z1955,Z1955⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4400 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5211,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2164 108),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3331,(R Z6720 u68 68),Z3331,Z3331⟩⟩,⟨⟨Z632,Z4692,Z632,Z632⟩,⟨Z1553,(R Z5339 u93 93),Z1553,Z1553⟩,⟨(R u108 Z2491 108),(R Z5828 u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3551,(R Z6858 u68 68),Z3551,Z3551⟩⟩,⟨⟨Z899,(R Z4828 u76 76),Z899,Z899⟩,⟨Z1738,(R (R Z5440 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u54 Z2723 54),(R Z6064 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3759,Z7158,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7292,(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R (R Z4864 u76 76) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R (R Z5485 u56 56) u120 120),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2868,Z6172,Z2868,Z2868⟩⟩,⟨⟨Z294,Z4191,Z7810,Z294⟩,⟨(R u7 Z1148 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3116 108),Z6504,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z461,(R (R (R Z4502 u56 56) u100 100) u120 120),Z461,Z461⟩,⟨Z1369,(R (R Z5254 u100 100) u117 117),Z1369,Z1369⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5730,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3388,(R Z6751 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z691 80),(R Z4736 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1597,(R (R Z5379 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u54 Z2573 54),(R (R Z5861 u56 56) u120 120),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3613,(R Z6898 u111 111),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3931,Z7541,(R u1 Z36 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4888 u76 76),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1876,(R (R Z5509 u93 93) u100 100),Z1876,Z1876⟩,⟨(R u121 Z2950 121),Z6248,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4276,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5024,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2078 u100 100),(R (R Z5629 u56 56) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3231,Z6580,Z3231,Z3231⟩⟩,⟨⟨Z496,Z4583,Z496,Z496⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R (R Z5780 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R Z6806 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4779 u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u80 Z1638 80),Z5411,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u35 Z2629 35),(R Z5974 u68 68),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3663,(R Z6999 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),(R Z7650 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4927,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,(R Z5534 u93 93),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6372,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4355 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1248 57),(R (R Z5055 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5659 u100 100) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6684,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4640 u56 56) u120 120),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5319,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R (R Z5808 u56 56) u120 120),Z2413,Z2413⟩,⟨Z3501,(R (R Z6839 u28 28) u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z854 65),(R Z4798 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2666,(R (R Z6018 u68 68) u111 111),Z2666,Z2666⟩,⟨Z3722,(R Z7128 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4059,(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z4956,Z1116,Z1116⟩,⟨Z1968,(R Z5564 u93 93),Z1968,Z1968⟩,⟨(R u121 Z3047 121),(R Z6440 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,Z5221,Z1326,Z1326⟩,⟨(R u108 Z2175 108),(R Z5692 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3351,(R (R Z6728 u68 68) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4700 u56 56) u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1557,Z5347,Z1557,Z1557⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z5833 u117 117),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3569,(R Z6872 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R Z5452 u100 100),Z1755,Z1755⟩,⟨Z2735,Z6082,Z2735,Z2735⟩,⟨Z3776,(R Z7170 u111 111),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,Z7243,(R u1 Z5 1)⟩,⟨Z909,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z909,Z909⟩,⟨(R Z1760 u100 100),Z5463,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6104,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z269,Z4083,(R Z7762 u28 28),Z269⟩,⟨(R Z1127 u118 118),Z4965,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5572 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3058 121),(R Z6456 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,(R Z4420 u93 93),Z436,Z436⟩,⟨Z1339,(R (R Z5231 u93 93) u117 117),Z1339,Z1339⟩,⟨(R Z2212 u44 44),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3359,(R Z6736 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1565,(R Z5353 u100 100),Z1565,Z1565⟩,⟨(R u57 Z2512 57),(R (R Z5840 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6884,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7360 u28 28),(R u65 Z25 65)⟩,⟨Z969,(R Z4869 u76 76),Z969,Z969⟩,⟨(R u35 Z1819 35),(R (R Z5496 u56 56) u120 120),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6196 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4240 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,(R (R Z5605 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6532,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z483,(R (R Z4542 u56 56) u120 120),Z483,Z483⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3418,(R Z6759 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z703,(R Z4742 u76 76),Z703,Z703⟩,⟨(R (R Z1605 u79 79) u93 93),Z5388,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2596,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2596,Z2596⟩,⟨Z3619,(R Z6949 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3976 u76 76),(R Z7589 u28 28),(R u1 Z41 1)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4893 u76 76),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1894,(R Z5515 u93 93),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4294,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),Z5031,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2086 57),(R (R Z5640 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3258 u111 111),Z6610,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z514 u3 3),Z4602,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1424,(R (R Z5304 u56 56) u120 120),Z1424,Z1424⟩,⟨(R u126 Z2390 126),(R (R Z5787 u56 56) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3449,(R (R Z6815 u68 68) u111 111),Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4785 u76 76) u93 93),Z811,Z811⟩,⟨Z1643,(R (R Z5416 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2643,(R Z5986 u68 68),Z2643,Z2643⟩,⟨Z3675,Z7045,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4019 u76 76),(R Z7695 u28 28),(R Z163 u3 3)⟩,⟨Z1079,Z4937,Z1079,Z1079⟩,⟨(R u54 Z1936 54),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3020 57),Z6394,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4375 u93 93) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R Z5204 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,(R Z5672 u100 100),Z2136,Z2136⟩,⟨Z3322,Z6712,Z3322,Z3322⟩⟩,⟨⟨Z612,Z4667,Z612,Z612⟩,⟨(R u126 Z1539 126),Z5326,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2424,(R (R Z5815 u56 56) u120 120),Z2424,Z2424⟩,⟨Z3519,(R (R Z6846 u28 28) u68 68),Z3519,Z3519⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1704 65),Z5433,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6030,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3739,(R Z7136 u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R (R Z7254 u28 28) u111 111),(R u1 Z13 1)⟩,⟨Z932,(R (R Z4855 u76 76) u117 117),Z932,Z932⟩,⟨(R Z1764 u100 100),Z5473,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2836,Z6128,Z2836,Z2836⟩⟩,⟨⟨Z287,Z4092,Z7771,Z287⟩,⟨(R u7 Z1135 7),(R Z4973 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6476,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4459 u56 56) u120 120),Z450,Z450⟩,⟨Z1360,Z5238,Z1360,Z1360⟩,⟨(R u108 Z2271 108),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3376,(R Z6740 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z680 80),(R Z4719 u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1574,Z5367,Z1574,Z1574⟩,⟨(R u121 Z2541 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z1001 84),(R Z4876 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u35 Z1825 35),Z5502,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u57 Z2940 57),Z6212,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4247,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5013,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z5615,Z2052,Z2052⟩,⟨(R u126 Z3202 126),(R Z6548 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4559,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1384,(R (R Z5282 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2339,Z5753,Z2339,Z2339⟩,⟨Z3427,(R Z6771 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4747 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5396,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2610,(R Z5954 u68 68),Z2610,Z2610⟩,⟨Z3644,Z6973,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u76 76),(R Z7595 u28 28),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z4899 u76 76) u117 117),Z1032,Z1032⟩,⟨Z1899,(R Z5519 u93 93),Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z6292,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,Z4311,Z334,Z334⟩,⟨(R u84 Z1225 84),(R (R Z5044 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2095 57),Z5646,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3291 126),Z6654,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4612 u56 56) u120 120),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1431 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,Z5795,Z2402,Z2402⟩,⟨Z3456,(R Z6823 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z4790 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1650,(R Z5421 u93 93),Z1650,Z1650⟩,⟨Z2657,(R Z5996 u68 68),Z2657,Z2657⟩,⟨Z3707,Z7084,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,(R Z4027 u76 76),Z7732,Z194⟩,⟨Z1088,Z4946,Z1088,Z1088⟩,⟨(R Z1946 u46 46),(R Z5553 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3030 57),(R Z6410 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4390 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5208 u93 93),Z1288,Z1288⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5679 u100 100),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3326,(R Z6717 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z621,Z4687,Z621,Z621⟩,⟨(R u126 Z1545 126),(R (R Z5336 u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5825 u56 56) u120 120),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3546,(R (R Z6853 u68 68) u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1724,Z5437,Z1724,Z1724⟩,⟨(R u84 Z2707 84),Z6052,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3756,Z7144,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7267,(R u1 Z17 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4860 u76 76),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u35 Z1771 35),Z5480,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R Z2848 u56 56),Z6152,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z291,(R (R Z4112 u56 56) u120 120),(R Z7794 u111 111),Z291⟩,⟨(R u7 Z1143 7),Z4983,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3105 108),Z6492,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z454,(R Z4480 u100 100),Z454,Z454⟩,⟨(R Z1365 u28 28),Z5246,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5719,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3384,(R Z6746 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z687,(R (R Z4724 u56 56) u120 120),Z687,Z687⟩,⟨Z1584,Z5376,Z1584,Z1584⟩,⟨(R Z2556 u117 117),(R Z5858 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,Z6893,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7513,(R u65 Z33 65)⟩,⟨(R u84 Z1009 84),(R Z4882 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1837,(R (R Z5506 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u57 Z2947 57),Z6232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4271,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5018 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2058,(R Z5621 u117 117),Z2058,Z2058⟩,⟨(R u126 Z3209 126),(R Z6562 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z491,(R (R Z4579 u56 56) u120 120),Z491,Z491⟩,⟨Z1388,(R (R Z5289 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2346,Z5767,Z2346,Z2346⟩,⟨Z3433,(R Z6794 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z799 80),(R Z4768 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1634,Z5406,Z1634,Z1634⟩,⟨(R u35 Z2619 35),(R Z5962 u68 68),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3651,Z6983,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨Z1047,(R Z4903 u76 76),Z1047,Z1047⟩,⟨(R Z1921 u117 117),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6362 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4335,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z5650 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),Z6672,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z548,Z4627,Z548,Z548⟩,⟨(R Z1443 u76 76),Z5314,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2407,(R Z5803 u117 117),Z2407,Z2407⟩,⟨Z3495,(R Z6831 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4795 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5425 u93 93),Z1659,Z1659⟩,⟨(R Z2663 u99 99),(R Z6008 u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3713,Z7107,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R Z7740 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨Z1957,(R Z5561 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6428,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4406 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5216,Z1317,Z1317⟩,⟨(R u108 Z2166 108),(R Z5685 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3333,(R (R Z6721 u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4696 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1554,Z5342,Z1554,Z1554⟩,⟨(R u108 (R u80 Z2493 80) 108),(R (R Z5829 u56 56) u120 120),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3563,(R (R Z6860 u68 68) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z901 84),(R Z4830 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z5441,Z1743,Z1743⟩,⟨(R u54 Z2726 54),Z6068,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3760,(R Z7164 u111 111),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z5487,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2869,Z6180,Z2869,Z2869⟩⟩,⟨⟨Z295,(R Z4199 u93 93),Z7817,Z295⟩,⟨(R u7 Z1149 7),Z4989,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5586 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3117 108),Z6512,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z462,(R (R (R Z4504 u56 56) u100 100) u120 120),Z462,Z462⟩,⟨Z1370,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1370,Z1370⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5738,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3390,(R Z6753 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4737 u76 76) u93 93),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5380,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u54 Z2579 54),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3614,Z6899,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3939,(R Z7558 u111 111),(R u1 Z37 1)⟩,⟨(R u84 Z1018 84),(R Z4889 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1879,(R Z5511 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6252,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4279,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5025 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5630,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6584,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z497,Z4587,Z497,Z497⟩,⟨Z1392,(R Z5299 u117 117),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z5782,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R (R Z6808 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4780 u76 76) u117 117),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1639,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1639,Z1639⟩,⟨(R u35 Z2632 35),(R Z5976 u68 68),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3665,Z7011,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4011 u76 76),(R Z7651 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4931,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R (R Z5538 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4358 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R Z5196 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z6688,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4646,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5321,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2415,Z5810,Z2415,Z2415⟩,⟨Z3503,(R (R Z6840 u28 28) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z856 65),(R Z4803 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5429 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R (R Z6020 u68 68) u111 111),Z2668,Z2668⟩,⟨Z3733,(R Z7129 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4060,(R Z7754 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z4958,Z1119,Z1119⟩,⟨(R Z1971 u118 118),(R Z5565 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3048 121),Z6442,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5222 u93 93),Z1328,Z1328⟩,⟨(R u108 Z2177 108),(R Z5693 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3352,(R Z6729 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z652,Z4706,Z652,Z652⟩,⟨Z1560,(R Z5348 u117 117),Z1560,Z1560⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z5834 u117 117),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3570,(R (R Z6875 u68 68) u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z905 84),(R Z4836 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,(R Z5453 u100 100),Z1756,Z1756⟩,⟨(R Z2745 u61 61),Z6084,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3789,Z7210,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R Z7248 u28 28),(R u1 Z6 1)⟩,⟨Z910,(R (R Z4847 u76 76) u100 100),Z910,Z910⟩,⟨(R Z1761 u100 100),Z5465,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6108,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z270,Z4084,(R (R Z7766 u28 28) u111 111),Z270⟩,⟨(R Z1128 u118 118),(R Z4966 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,(R (R Z5573 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6460,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4434,Z440,Z440⟩,⟨Z1340,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1340,Z1340⟩,⟨(R u108 Z2219 108),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3372,(R Z6737 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4715 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z5357 u100 100),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3591,Z6885,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7361 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R Z4872 u76 76) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u35 Z1821 35),Z5498,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2876 u120 120),Z6200,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4242 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5000 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z5609,Z2035,Z2035⟩,⟨(R u126 Z3198 126),(R Z6534 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z484,(R (R Z4543 u56 56) u120 120),Z484,Z484⟩,⟨Z1378,(R (R Z5274 u56 56) u120 120),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5748 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,(R (R Z6761 u68 68) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4743 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5389,Z1606,Z1606⟩,⟨Z2602,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2602,Z2602⟩,⟨Z3620,Z6950,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3982 u76 76),(R Z7591 u28 28),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4894 u76 76) u117 117),Z1023,Z1023⟩,⟨Z1895,(R Z5516 u93 93),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6276,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4303 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R (R Z5033 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),Z5642,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3259,Z6612,Z3259,Z3259⟩⟩,⟨⟨(R Z515 u3 3),Z4603,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u84 Z1425 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z5790,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,(R Z6816 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R Z4786 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1644 80),(R Z5418 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2644,(R Z5988 u68 68),Z2644,Z2644⟩,⟨Z3689,Z7048,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z4022 u76 76),(R Z7696 u28 28),(R (R Z164 u3 3) u20 20)⟩,⟨(R u54 Z1080 54),Z4939,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R Z5549 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6400,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R (R Z4376 u93 93) u100 100),Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5205 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,(R Z5673 u100 100),Z2145,Z2145⟩,⟨Z3323,(R Z6713 u68 68),Z3323,Z3323⟩⟩,⟨⟨Z615,(R (R Z4682 u56 56) u120 120),Z615,Z615⟩,⟨(R u126 Z1541 126),(R Z5327 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R (R Z5820 u56 56) u120 120),Z2425,Z2425⟩,⟨Z3521,(R (R Z6847 u28 28) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4813 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1706 u99 99),Z5434,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2694,Z6032,Z2694,Z2694⟩,⟨Z3741,Z7140,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7255 u28 28),(R u1 Z14 1)⟩,⟨Z935,(R (R (R Z4856 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨(R u35 Z1767 35),Z5476,(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨Z2838,(R Z6132 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z288,Z4099,(R Z7773 u111 111),Z288⟩,⟨(R u7 Z1137 7),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6484 u111 111),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z451,(R (R Z4460 u56 56) u120 120),Z451,Z451⟩,⟨(R Z1362 u28 28),Z5241,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2274 108),(R Z5707 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3378,(R Z6742 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z681 80),(R Z4720 u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1577,(R Z5369 u117 117),Z1577,Z1577⟩,⟨(R u121 Z2542 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,Z6890,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7502 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1003 84),(R Z4877 u76 76),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u35 Z1828 35),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u57 Z2941 57),Z6216,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4263,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5015,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z5616,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R Z6550 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4570,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1385,Z5284,Z1385,Z1385⟩,⟨(R Z2342 u111 111),(R (R Z5758 u56 56) u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3428,(R Z6773 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5400 u56 56) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2611 u118 118),(R Z5956 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u76 76),(R Z7596 u28 28),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z4900 u76 76) u117 117),Z1038,Z1038⟩,⟨Z1902,(R Z5520 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6352,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4315 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),Z5046,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2097 57),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3293 126),Z6656,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4614,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1433,(R (R Z5311 u56 56) u120 120),Z1433,Z1433⟩,⟨Z2404,Z5796,Z2404,Z2404⟩,⟨Z3458,(R (R Z6826 u68 68) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R Z4791 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1651 80),(R Z5422 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2660 u99 99),(R Z5998 u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3708,Z7090,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4030 u76 76),(R Z7733 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1089 54),Z4947,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1951,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3031 57),(R Z6412 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4391 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5680 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,(R Z6718 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z623,Z4688,Z623,Z623⟩,⟨(R u126 Z1546 126),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5826,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3547,(R Z6854 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z895,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z895,Z895⟩,⟨Z1726,Z5438,Z1726,Z1726⟩,⟨(R (R Z2713 u100 100) u120 120),Z6056,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3757,Z7147,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3858,Z7270,(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R Z4862 u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 Z1773 35),Z5481,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R Z2849 u56 56),(R Z6160 u111 111),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z292,Z4115,Z7796,Z292⟩,⟨(R u7 Z1145 7),Z4985,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R (R Z5583 u93 93) u117 117),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u108 Z3107 108),(R Z6496 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z456,(R Z4483 u100 100),Z456,Z456⟩,⟨(R Z1366 u28 28),(R Z5247 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5722 u56 56) u120 120),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3385,(R Z6747 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4727 u56 56) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1586,Z5377,Z1586,Z1586⟩,⟨Z2560,(R Z5859 u117 117),Z2560,Z2560⟩,⟨Z3610,Z6895,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R Z7526 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z1011 84),(R Z4884 u76 76),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1844 u44 44),(R (R Z5507 u56 56) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6240,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4274,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1203 u20 20),Z5019,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2071,(R (R Z5622 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6568 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4580 u56 56) u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R (R Z5771 u56 56) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3437,(R (R Z6796 u28 28) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4772 u76 76) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1635 80),Z5407,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2620,(R Z5964 u68 68),Z2620,Z2620⟩,⟨Z3656,Z6987,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u76 76),Z7634,(R u65 Z71 65)⟩,⟨Z1049,Z4921,Z1049,Z1049⟩,⟨(R Z1922 u117 117),(R (R Z5530 u93 93) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6364 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4342,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z5052 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z5651 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3306 126),(R Z6680 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4631,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1458,Z5317,Z1458,Z1458⟩,⟨Z2408,(R (R Z5804 u56 56) u120 120),Z2408,Z2408⟩,⟨Z3498,(R Z6834 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5426 u93 93),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2664 u99 99),(R Z6010 u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3715,Z7119,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4055,(R Z7743 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z4951,Z1108,Z1108⟩,⟨Z1961,(R (R Z5562 u93 93) u117 117),Z1961,Z1961⟩,⟨(R u121 Z3045 121),Z6430,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4407 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5218 u117 117),Z1322,Z1322⟩,⟨Z2171,(R Z5686 u100 100),Z2171,Z2171⟩,⟨Z3337,(R Z6723 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4698 u56 56) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1555,Z5344,Z1555,Z1555⟩,⟨(R u80 Z2495 80),Z5831,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3564,(R Z6861 u68 68),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z902 84),(R Z4831 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1744,(R (R Z5450 u100 100) u117 117),Z1744,Z1744⟩,⟨(R u54 Z2729 54),Z6072,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3762,Z7165,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7337,(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z4866 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R (R Z5491 u56 56) u120 120),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R (R Z2872 u117 117) u120 120),Z6184,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨Z296,Z4215,(R Z7846 u111 111),Z296⟩,⟨(R u71 Z1158 71),Z4990,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,Z6514,Z3119,Z3119⟩⟩,⟨⟨Z472,(R Z4510 u100 100),Z472,Z472⟩,⟨Z1372,Z5262,Z1372,Z1372⟩,⟨Z2295,(R Z5739 u117 117),Z2295,Z2295⟩,⟨Z3412,(R (R Z6754 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z693 80),(R Z4738 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1602 u79 79) u93 93),Z5381,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R Z2584 u58 58),(R (R Z5866 u56 56) u120 120),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3615,Z6900,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R Z7568 u28 28),(R u1 Z38 1)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z4890 u76 76) u117 117),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1885,(R Z5512 u93 93),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6256 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4283,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5026 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2081 u100 100) u120 120),Z5631,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6592 u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z499,Z4590,Z499,Z499⟩,⟨Z1393,(R (R Z5300 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u126 Z2384 126),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z6810 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u80 Z1640 80),(R Z5413 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u35 Z2633 35),(R Z5978 u68 68),(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3666,Z7036,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z156,(R Z4012 u76 76),Z7687,Z156⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4933 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1928,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6382,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4359 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),Z5197,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),(R Z5661 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6704 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4648,Z599,Z599⟩,⟨(R (R Z1471 u30 30) u61 61),Z5322,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2417,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2417,Z2417⟩,⟨Z3505,(R (R Z6842 u28 28) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z864,(R Z4805 u76 76),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5430 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6022 u68 68),Z2669,Z2669⟩,⟨Z3735,(R Z7132 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,(R Z4067 u93 93),(R Z7757 u28 28),Z247⟩,⟨(R Z1124 u118 118),Z4960,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1973 u118 118),(R (R Z5568 u93 93) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3055 121),Z6444,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5227 u93 93),Z1336,Z1336⟩,⟨Z2187,(R (R Z5694 u100 100) u117 117),Z2187,Z2187⟩,⟨Z3353,(R Z6731 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z657,Z4707,Z657,Z657⟩,⟨Z1562,(R (R Z5349 u56 56) u120 120),Z1562,Z1562⟩,⟨(R u80 Z2500 80),(R (R Z5835 u56 56) u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3572,(R Z6876 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4838 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z5458,Z1757,Z1757⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6092 u111 111),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3795,(R Z7217 u28 28),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7249 u28 28),(R u1 Z7 1)⟩,⟨Z915,(R Z4849 u76 76),Z915,Z915⟩,⟨(R Z1762 u100 100),(R (R Z5470 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6120,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z271,Z4087,(R (R Z7767 u28 28) u111 111),Z271⟩,⟨Z1129,(R Z4969 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6464,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z443,(R Z4456 u117 117),Z443,Z443⟩,⟨Z1341,(R Z5233 u93 93),Z1341,Z1341⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R Z5703 u100 100) u117 117),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3373,(R (R Z6738 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4716 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1568,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1568,Z1568⟩,⟨(R u57 Z2524 57),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,Z6887,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7372,(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u35 Z1822 35),(R Z5499 u117 117),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2877 u117 117),Z6202,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4244 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5008 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z5611,Z2041,Z2041⟩,⟨(R u126 Z3199 126),(R Z6536 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z485,(R (R Z4544 u56 56) u120 120),Z485,Z485⟩,⟨Z1379,Z5275,Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5750 u56 56) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z6762 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5394 u56 56) u120 120),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2607 u118 118),(R Z5871 u117 117),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3633,(R Z6961 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3983 u76 76),(R Z7592 u28 28),(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1025,Z1025⟩,⟨Z1897,(R (R Z5517 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6284 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),Z5034,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2091 57),(R Z5643 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3260 u111 111),(R Z6620 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4610 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1427,(R Z5308 u117 117),Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R Z5792 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,(R Z6817 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4787 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1646 80),(R (R Z5419 u93 93) u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2646,(R (R Z5990 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3691,Z7051,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4023 u76 76),Z7707,(R (R Z165 u3 3) u20 20)⟩,⟨Z1082,(R Z4940 u100 100),Z1082,Z1082⟩,⟨(R u54 Z1940 54),(R Z5550 u93 93),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3022 57),Z6404,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4383 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5206,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5676 u100 100) u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3324,(R Z6714 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z618,(R (R Z4683 u56 56) u120 120),Z618,Z618⟩,⟨(R u126 Z1542 126),(R Z5330 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,Z5823,Z2427,Z2427⟩,⟨Z3522,(R Z6848 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4816 u76 76) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R u84 Z2696 84),Z6040,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3752,(R Z7142 u111 111),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7256 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z4857 u76 76),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u35 Z1768 35),(R Z5477 u117 117),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨Z289,Z4102,(R Z7788 u111 111),Z289⟩,⟨(R u7 Z1139 7),(R Z4977 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z5580 u93 93),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6486,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R Z4476 u100 100),Z452,Z452⟩,⟨(R Z1363 u28 28),(R Z5243 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2280 108),Z5711,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3380,(R Z6743 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z683,(R (R Z4722 u56 56) u120 120),Z683,Z683⟩,⟨Z1578,(R (R Z5370 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z5856,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3606,(R Z6891 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,Z7503,(R u65 Z31 65)⟩,⟨(R u84 Z1005 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1831,(R Z5504 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R Z6224 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4267 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5016,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),Z5619,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3205 126),(R Z6552 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4575 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1386,Z5287,Z1386,Z1386⟩,⟨(R Z2344 u111 111),(R (R Z5765 u56 56) u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3430,(R Z6774 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R Z4749 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5404 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),(R Z5958 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3647,Z6977,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3994 u76 76) u93 93),Z7607,(R u65 Z68 65)⟩,⟨Z1044,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1044,Z1044⟩,⟨Z1919,(R (R Z5524 u93 93) u100 100),Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6356,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4322 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5047 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R Z5648 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3294 126),(R Z6664 u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4619,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1435 84),Z5312,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2405,(R (R Z5799 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3489,(R Z6827 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),(R Z4793 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1652 80),(R Z5423 u93 93),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2661,(R Z6000 u68 68),Z2661,Z2661⟩,⟨Z3710,(R Z7097 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7736 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1092 54),(R Z4948 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1954,(R Z5558 u93 93),Z1954,Z1954⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4392 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5210 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5681 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3328,(R Z6719 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z625,Z4691,Z625,Z625⟩,⟨(R Z1547 u93 93),(R Z5338 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5827,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z6857 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z897,(R (R Z4824 u76 76) u93 93),Z897,Z897⟩,⟨Z1729,(R Z5439 u117 117),Z1729,Z1729⟩,⟨(R u54 Z2722 54),Z6060,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3758,Z7150,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7285,(R u65 Z19 65)⟩,⟨(R u84 Z944 84),(R Z4863 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u35 Z1779 35),(R Z5484 u117 117),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R Z2850 u56 56),Z6168,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z293,Z4119,(R Z7809 u111 111),Z293⟩,⟨(R u7 Z1146 7),(R Z4987 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u108 Z3114 108),Z6500,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z459,(R Z4486 u100 100),Z459,Z459⟩,⟨Z1368,(R Z5249 u100 100),Z1368,Z1368⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5729 u56 56) u120 120),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3386,(R Z6750 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z690 80),(R Z4734 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1588,(R Z5378 u117 117),Z1588,Z1588⟩,⟨(R u54 Z2567 54),(R (R Z5860 u56 56) u120 120),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3611,Z6896,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3907,(R Z7529 u28 28),Z35⟩,⟨(R u84 Z1014 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6244,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4275,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5020,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5624,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3211,Z6572,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1390,Z5291,Z1390,Z1390⟩,⟨(R u126 Z2377 126),(R (R Z5776 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R (R Z6803 u68 68) u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z804 80),(R Z4774 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1637,(R (R Z5409 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u35 Z2623 35),(R Z5968 u68 68),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3661,(R Z6996 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4004 u76 76) u100 100),(R Z7647 u28 28),(R Z87 u68 68)⟩,⟨(R Z1072 u117 117),(R Z4925 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R (R Z5531 u93 93) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6368,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4354 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R (R Z5054 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),Z5652,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3315 u120 120),Z6682,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4635 u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨Z2412,Z5806,Z2412,Z2412⟩,⟨Z3500,(R (R Z6836 u68 68) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z853 65),(R Z4797 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2665 u99 99),(R Z6012 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,Z7123,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4058,(R Z7746 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨Z1963,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6432,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4408 u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z5219 u56 56) u120 120),Z1325,Z1325⟩,⟨(R u108 Z2173 108),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3341,(R Z6726 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4699 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1556,Z5346,Z1556,Z1556⟩,⟨(R u108 Z2497 108),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3566,(R Z6869 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z903 84),(R Z4833 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1746,Z1746⟩,⟨Z2732,Z6080,Z2732,Z2732⟩,⟨Z3763,Z7166,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R Z7356 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z4867 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z5493,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6188,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4218,Z7848,Z297⟩,⟨(R u71 Z1161 71),(R Z4992 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z5596 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6516,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z473,Z4518,Z473,Z473⟩,⟨Z1373,(R Z5264 u117 117),Z1373,Z1373⟩,⟨Z2308,(R (R Z5740 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3413,(R Z6755 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z695,(R (R Z4739 u76 76) u100 100),Z695,Z695⟩,⟨(R (R Z1603 u79 79) u93 93),Z5384,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨Z2589,(R (R Z5867 u56 56) u120 120),Z2589,Z2589⟩,⟨Z3616,Z6912,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3974 u76 76),(R Z7578 u28 28),(R u1 Z39 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1888,(R Z5513 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4291,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),Z5029,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2082 u100 100) u120 120),Z5637,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6596,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4591,Z500,Z500⟩,⟨Z1421,Z5301,Z1421,Z1421⟩,⟨(R u126 Z2386 126),(R Z5785 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z6812 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4783 u76 76),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1641,(R Z5414 u117 117),Z1641,Z1641⟩,⟨Z2635,(R Z5980 u68 68),Z2635,Z2635⟩,⟨Z3668,(R Z7043 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z159,(R Z4014 u76 76),(R Z7689 u28 28),Z159⟩,⟨Z1076,(R (R Z4934 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u54 Z1930 54),(R Z5541 u93 93),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3018,Z6384,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4360 u56 56) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),Z5198,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z5666 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R Z6708 u111 111),Z3320,Z3320⟩⟩,⟨⟨Z606,(R (R Z4662 u56 56) u120 120),Z606,Z606⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5323 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,(R Z5813 u117 117),Z2418,Z2418⟩,⟨Z3506,(R (R Z6843 u28 28) u68 68),Z3506,Z3506⟩⟩,⟨⟨Z882,(R Z4807 u76 76),Z882,Z882⟩,⟨(R u65 Z1695 65),(R Z5431 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z6024 u68 68),Z2674,Z2674⟩,⟨Z3737,(R (R Z7134 u28 28) u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z267,Z4071,(R (R Z7760 u28 28) u111 111),Z267⟩,⟨(R Z1125 u118 118),Z4961,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1974 u118 118),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3056 121),Z6448,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R Z5229 u93 93),Z1337,Z1337⟩,⟨Z2189,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2189,Z2189⟩,⟨Z3355,(R Z6732 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1563,Z5350,Z1563,Z1563⟩,⟨Z2507,(R (R Z5836 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3574,(R (R Z6881 u68 68) u111 111),Z3574,Z3574⟩⟩,⟨⟨Z907,(R (R Z4839 u76 76) u100 100),Z907,Z907⟩,⟨Z1758,(R Z5460 u117 117),Z1758,Z1758⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6094,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3803,Z7222,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37260 ok37260)
